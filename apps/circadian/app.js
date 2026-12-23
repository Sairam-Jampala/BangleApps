/*
 Circadian Recorder - Bangle.js 2

 Five-minute movement recording
 Provisional sleep/wake classification
 Circadian oscillator
 Previous oscillator minimum display
 Model-state checkpoints
 Experimental short-gap recovery
 24-hour illustrative reference and model graph
 Small top-right digital clock

 NOTE:
 Resume is permitted only when the last checkpoint is no more than 60 seconds old.
 Missing movement data is not reconstructed.

 The graph shows model x(t), NOT measured
 core body temperature.
*/

var Storage = require("Storage");

var WINDOW_MS = 300000;
var STEP = 5 / 60;
var TAU = 24.2;
var THRESHOLD = 0.03;
var SUBSTEPS = 10;
var MAX_RESUME_GAP_MS = 60000;

var CHECKPOINT = "crstate.json";
var MIN_FILE = "crmin.json";

var recording = false;
var timer;
var confirmUntil = 0;
var file;
var filename = "";

var samples = 0;
var mean = 0;
var M2 = 0;
var windowStart = 0;

var windows = 0;
var skipped = 0;
var lastMovement = 0;

var state = [-1, 0, 0];

var prevX = null;
var prevTime = null;
var falling = false;

var lastMinMs = null;
var segmentId = 0;
var checkpointStatus = "New segment";
var savedCheckpoint = null;

var graphView = false;
var graphPoints = [];

var GRAPH_SPAN_MS = 24 * 60 * 60 * 1000;

// -------- CIRCADIAN MODEL --------

function interpolate(t, values, step) {
  var pos = t / step;
  var last = values.length - 1;

  if (pos <= 0) return values[0];
  if (pos >= last) return values[last];

  var i = Math.floor(pos);
  var w = pos - i;

  return values[i] * (1 - w) +
         values[i + 1] * w;
}

function tanh(z) {
  if (z > 20) return 1;
  if (z < -20) return -1;

  var e = Math.exp(2 * z);
  return (e - 1) / (e + 1);
}

function vanDerPol(t, y, movement, wake, tau, sampleStep) {
  var x = y[0];
  var xc = y[1];
  var n = y[2];

  var I = interpolate(t, movement, sampleStep);

  var alpha = 0.1 *
    Math.pow(I / 9500, 0.5) *
    (I / (I + 100));

  var Bh = 37 * alpha * (1 - n);

  var B = Bh *
    (1 - 0.4 * x) *
    (1 - 0.4 * xc);

  var dn = 60 * (
    alpha * (1 - n) -
    0.007 * n
  );

  var sigma = interpolate(t, wake, sampleStep);

  var Nsh = 0.032 * (1 / 3 - sigma);
  var Ns = Nsh * (1 - tanh(10 * x));

  var dx = (Math.PI / 12) * (
    xc + 0.13 * (
      x / 3 +
      4 * Math.pow(x, 3) / 3 -
      256 * Math.pow(x, 7) / 105
    ) + B + Ns
  );

  var dxc = (Math.PI / 12) * (
    B * xc / 3 -
    x * (
      Math.pow(24 / (0.99729 * tau), 2) +
      0.55 * B
    )
  );

  return [dx, dxc, dn];
}

function rk4Step(t, y, h, movement, wake, tau, sampleStep) {
  var k1 = vanDerPol(
    t, y, movement, wake, tau, sampleStep
  );

  var y2 = y.map(function(v, i) {
    return v + h * k1[i] / 2;
  });

  var k2 = vanDerPol(
    t + h / 2, y2, movement, wake, tau, sampleStep
  );

  var y3 = y.map(function(v, i) {
    return v + h * k2[i] / 2;
  });

  var k3 = vanDerPol(
    t + h / 2, y3, movement, wake, tau, sampleStep
  );

  var y4 = y.map(function(v, i) {
    return v + h * k3[i];
  });

  var k4 = vanDerPol(
    t + h, y4, movement, wake, tau, sampleStep
  );

  return y.map(function(v, i) {
    return v + h * (
      k1[i] +
      2 * k2[i] +
      2 * k3[i] +
      k4[i]
    ) / 6;
  });
}

function updateModel(movement, wake) {
  var m = [movement, movement];
  var w = [wake, wake];

  var h = STEP / SUBSTEPS;
  var next = state.slice();

  for (var j = 0; j < SUBSTEPS; j++) {
    next = rk4Step(
      j * h, next, h,
      m, w, TAU, STEP
    );
  }

  if (!isFinite(next[0]) ||
      !isFinite(next[1]) ||
      !isFinite(next[2])) {
    throw new Error("Invalid model state");
  }

  state = next;
}

// -------- MODEL CHECKPOINTS --------

function loadCheckpoint() {
  var saved = Storage.readJSON(CHECKPOINT, true);

  if (
    saved &&
    saved.version === 5 &&
    saved.state &&
    saved.state.length === 3 &&
    saved.state.every(function(v) {
      return typeof v === "number" && isFinite(v);
    }) &&
    typeof saved.end_ms === "number" &&
    isFinite(saved.end_ms)
  ) {
    segmentId = saved.segment || 0;
    savedCheckpoint = saved;
    checkpointStatus = "Saved state found";

    print(
      "Checkpoint found at",
      new Date(saved.end_ms),
      "state",
      saved.state
    );
  }
}

function saveCheckpoint(end) {
  Storage.writeJSON(CHECKPOINT, {
    version: 5,
    segment: segmentId,
    end_ms: end,
    state: state,
    previous_x: prevX,
    previous_time_ms: prevTime,
    falling: falling,
    last_min_ms: lastMinMs
  });
}

// -------- OSCILLATOR MINIMUM --------

function loadMinimum() {
  var p = Storage.readJSON(MIN_FILE, true);

  if (p && typeof p.time === "number" &&
      isFinite(p.time) && p.time > 0) {
    lastMinMs = p.time;
  }
}

function trackMinimum(x, end) {
  if (prevX !== null) {
    if (x < prevX) {
      falling = true;
    } else if (x > prevX && falling) {
      lastMinMs = prevTime;

      Storage.writeJSON(MIN_FILE, {
        time: lastMinMs,
        segment: segmentId,
        experimental: true
      });

      print(
        "Oscillator minimum:",
        new Date(lastMinMs)
      );

      falling = false;
    }
  }

  prevX = x;
  prevTime = end;
}

function two(n) {
  return (n < 10 ? "0" : "") + n;
}

function minimumText() {
  if (lastMinMs === null) {
    return "No minimum yet";
  }

  var d = new Date(lastMinMs);

  return two(d.getDate()) + "/" +
         two(d.getMonth() + 1) + " " +
         two(d.getHours()) + ":" +
         two(d.getMinutes());
}

// -------- FILE STORAGE --------

function newFilename() {
  var names = Storage.list();

  for (var i = 1; i < 100; i++) {
    var n = "cr" + i + ".csv";

    if (
      names.indexOf(n) < 0 &&
      names.indexOf(n + "\x01") < 0
    ) {
      return n;
    }
  }

  throw new Error("No free filename");
}

function resetStats() {
  samples = 0;
  mean = 0;
  M2 = 0;
}

function onAccel(a) {
  if (!recording) return;

  var mag = Math.sqrt(
    a.x * a.x +
    a.y * a.y +
    a.z * a.z
  );

  if (!isFinite(mag)) return;

  samples++;

  var delta = mag - mean;
  mean += delta / samples;
  M2 += delta * (mag - mean);
}

function appendRow(
  start, end, movement, wake, count, quality
) {
  file.write([
    start,
    end,
    movement,
    wake,
    state[0].toFixed(9),
    state[1].toFixed(9),
    state[2].toFixed(9),
    count,
    quality
  ].join(",") + "\n");
}

// -------- GRAPH DATA --------

function addGraphPoint(time, x) {
  graphPoints.push([time, x]);

  var cutoff = time - GRAPH_SPAN_MS;

  while (
    graphPoints.length &&
    graphPoints[0][0] < cutoff
  ) {
    graphPoints.shift();
  }
}

// -------- FIVE-MINUTE WINDOW --------

function finishWindow() {
  if (!recording) return;

  Bangle.removeListener("accel", onAccel);

  var end = Date.now();
  var duration = end - windowStart;
  var count = samples;

  var movement = count ?
    Math.sqrt(Math.max(0, M2 / count)) : 0;

  var wake = movement > THRESHOLD ? 1 : 0;
  var quality = "OK";

  if (
    duration < 270000 ||
    duration > 330000
  ) {
    quality = "TIMING_GAP";
  } else if (count < 240) {
    quality = "LOW_SAMPLES";
  }

  try {
    if (quality === "OK") {

      // Experimental input scaling.
      updateModel(movement * 100, wake);

      trackMinimum(state[0], end);

      // Add current oscillator output to graph.
      addGraphPoint(end, state[0]);

      windows++;
      lastMovement = movement;

    } else {
      skipped++;
    }

    appendRow(
      windowStart,
      end,
      movement.toFixed(6),
      wake,
      count,
      quality
    );

    if (quality === "OK") {
      saveCheckpoint(end);

      savedCheckpoint = Storage.readJSON(
        CHECKPOINT, true
      );
    }

  } catch (e) {
    print("Recorder error:", e);
    stopRecording();
    return;
  }

  if (quality !== "OK") {
    print("Stopped:", quality);
    stopRecording();
    return;
  }

  windowStart = end;
  resetStats();

  Bangle.on("accel", onAccel);
  drawScreen();
}

// -------- DISPLAY (176 x 176) --------
// Fixed palette: clock and full redraw share the same background.
function textAt(text, x, y, scale, color, align) {
  g.setColor(color);
  g.setFont("6x8", scale);
  g.setFontAlign(align, -1);
  g.drawString(text, x, y);
}

function drawClock() {
  var d = new Date();
  g.setColor("#000000");
  g.fillRect(112, 0, 175, 21);
  textAt(two(d.getHours()) + ":" + two(d.getMinutes()),
    173, 3, 2, "#ffffff", 1);
}

function header(title) {
  g.setColor("#000000");
  g.fillRect(0, 0, 175, 175);
  textAt(title, 5, 7, 1, "#00ffff", -1);
  g.setColor("#00ffff");
  g.drawLine(5, 23, 170, 23);
}

function footer(label) {
  g.setColor("#0000ff");
  g.fillRect(5, 156, 170, 173);
  textAt(label, 88, 161, 1, "#ffffff", 0);
}

function drawGraph() {
  header("24h model x(t)");
  var left = 25, right = 169, top = 34, bottom = 124;
  var now = Date.now(), start = now - GRAPH_SPAN_MS;
  var limit = 1.6;
  graphPoints.forEach(function(p) {
    if (p[0] >= start && p[0] <= now && isFinite(p[1]))
      limit = Math.max(limit, Math.ceil(Math.abs(p[1])*10)/10);
  });
  function px(t) { return Math.round(left + (t-start)*(right-left)/GRAPH_SPAN_MS); }
  function py(x) { return Math.round(bottom-(x+limit)*(bottom-top)/(2*limit)); }
  g.setColor("#ffffff");
  g.drawRect(left, top, right, bottom);
  g.drawLine(left, py(0), right, py(0));
  textAt(limit.toFixed(1), 22, top-3, 1, "#ffffff", 1);
  textAt("0", 22, py(0)-3, 1, "#ffffff", 1);
  textAt((-limit).toFixed(1), 24, bottom-7, 1, "#ffffff", 1);
  textAt("-24h", left, 128, 1, "#ffffff", -1);
  textAt("-12h", 97, 128, 1, "#ffffff", 0);
  textAt("Now", right, 128, 1, "#ffffff", 1);
  // Arbitrary-phase illustrative cosine, not a measured CBT average.
  g.setColor("#ffff00");
  for (var i=1; i<=96; i++) {
    var t0=start+(i-1)*GRAPH_SPAN_MS/96;
    var t1=start+i*GRAPH_SPAN_MS/96;
    var x0=Math.cos(2*Math.PI*((t0/3600000)%24)/24);
    var x1=Math.cos(2*Math.PI*((t1/3600000)%24)/24);
    g.drawLine(px(t0),py(x0),px(t1),py(x1));
  }
  g.setColor("#00ffff");
  var visible=0;
  for (var j=0; j<graphPoints.length; j++) {
    var b=graphPoints[j];
    if (b[0]<start || b[0]>now || !isFinite(b[1])) continue;
    visible++;
    g.setPixel(px(b[0]),py(b[1]));
    if (j>0) {
      var a=graphPoints[j-1];
      if (a[0]>=start && a[0]<=b[0] && b[0]-a[0]<=420000 && isFinite(a[1]))
        g.drawLine(px(a[0]),py(a[1]),px(b[0]),py(b[1]));
    }
  }
  // Mark only a recorded point matching the detected minimum timestamp.
  g.setColor("#ff0000");
  for (var k=0; k<graphPoints.length; k++) {
    var p=graphPoints[k];
    if (p[0]===lastMinMs && p[0]>=start && p[0]<=now && isFinite(p[1])) {
      g.fillCircle(px(p[0]),py(p[1]),2);
      break;
    }
  }
  if (!visible) {
    g.setColor("#000000");
    g.fillRect(37,70,157,88);
    textAt("No model data yet",97,75,1,"#ffffff",0);
  }
  textAt("Model",5,143,1,"#00ffff",-1);
  textAt("Example",60,143,1,"#ffff00",-1);
  textAt("Min",145,143,1,"#ff0000",-1);
  footer("BTN / Touch: Back");
}

function drawScreen() {
  if (Bangle.isLCDOn && !Bangle.isLCDOn()) return;
  if (graphView) {
    drawGraph();
  } else {
    header("Circadian");
    var statusColor=recording ? "#00ff00" : "#ffff00";
    g.setColor(statusColor);
    g.drawRect(5,28,170,54);
    textAt(recording ? "RECORDING" : "STOPPED",88,34,2,statusColor,0);
    g.setColor("#00ffff");
    g.drawRect(5,60,170,150);
    textAt("Good",11,66,1,"#ffffff",-1);
    textAt(String(windows),164,64,2,"#00ffff",1);
    textAt("Skipped",11,85,1,"#ffffff",-1);
    textAt(String(skipped),164,83,2,"#00ffff",1);
    textAt("Move (g)",11,105,1,"#ffffff",-1);
    textAt(windows ? lastMovement.toFixed(4) : "--",164,103,1,"#00ffff",1);
    textAt("Last model min",11,123,1,"#ffffff",-1);
    textAt(minimumText(),88,136,1,"#ffffff",0);
    footer(recording ? "Tap twice: STOP" : "Tap: START");
  }
  drawClock();
  g.flip();
}

// -------- START RECORDING --------

function startRecording() {
  if (recording) return;

  filename = newFilename();

  file = Storage.open(
    filename, "w"
  );

  file.write(
    "start_ms,end_ms,Movement_g,Wake_provisional," +
    "x,xc,n,samples,quality\n"
  );

  var now = Date.now();

  var canResume =
    savedCheckpoint &&
    savedCheckpoint.version === 5 &&
    savedCheckpoint.state &&
    savedCheckpoint.state.length === 3 &&
    savedCheckpoint.state.every(function(v) {
      return typeof v === "number" &&
             isFinite(v);
    }) &&
    typeof savedCheckpoint.end_ms === "number" &&
    isFinite(savedCheckpoint.end_ms) &&
    now >= savedCheckpoint.end_ms &&
    now - savedCheckpoint.end_ms <=
      MAX_RESUME_GAP_MS &&
    typeof savedCheckpoint.previous_x === "number" &&
    isFinite(savedCheckpoint.previous_x) &&
    typeof savedCheckpoint.previous_time_ms === "number" &&
    isFinite(savedCheckpoint.previous_time_ms) &&
    savedCheckpoint.previous_time_ms <=
      savedCheckpoint.end_ms &&
    typeof savedCheckpoint.falling === "boolean";

  if (canResume) {
    state = savedCheckpoint.state.slice();

    prevX = savedCheckpoint.previous_x;
    prevTime =
      savedCheckpoint.previous_time_ms;

    falling = savedCheckpoint.falling;

    segmentId =
      savedCheckpoint.segment || segmentId;

    checkpointStatus = "Short-gap resume";

    print(
      "Resumed oscillator after",
      now - savedCheckpoint.end_ms,
      "ms gap"
    );

  } else {
    segmentId++;

    state = [-1, 0, 0];

    prevX = state[0];
    prevTime = now;
    falling = false;

    checkpointStatus = "New segment";

    print(
      "New oscillator segment"
    );
  }

  savedCheckpoint = null;

  windows = 0;
  skipped = 0;
  lastMovement = 0;

  resetStats();

  windowStart = Date.now();

  // New recording session graph.
  graphPoints = [];

  recording = true;
  confirmUntil = 0;

  Bangle.setPollInterval(1000);
  Bangle.on("accel", onAccel);

  timer = setInterval(
    finishWindow,
    WINDOW_MS
  );

  drawScreen();

  print(
    "Started:",
    filename,
    "segment",
    segmentId
  );
}

// -------- STOP RECORDING --------

function stopRecording() {
  if (!recording) return;

  recording = false;

  clearInterval(timer);

  Bangle.removeListener(
    "accel",
    onAccel
  );

  file = undefined;
  confirmUntil = 0;

  drawScreen();

  print(
    "Stopped:",
    filename,
    "Good:",
    windows,
    "Skipped:",
    skipped
  );
}

// -------- TOUCH CONTROLS --------

Bangle.on("touch", function() {

  // On graph screen, touch returns to status.
  if (graphView) {
    graphView = false;
    drawScreen();
    return;
  }

  if (!recording) {
    startRecording();
    return;
  }

  var now = Date.now();

  if (now < confirmUntil) {
    stopRecording();
  } else {
    confirmUntil = now + 3000;

    print(
      "Tap again within 3 seconds to stop"
    );
  }
});

// Side button switches graph/status.

setWatch(function() {
  graphView = !graphView;
  drawScreen();
}, BTN1, {
  repeat: true,
  edge: "rising",
  debounce: 50
});

// -------- DISPLAY WAKE --------

Bangle.on("lcdPower", function(on) {
  if (on) drawScreen();
});

Bangle.setLCDTimeout(15);

// -------- AUTOMATIC CLOCK REFRESH --------

// Check for a minute change.
// Refresh only the clock, not the entire screen.
// Do not wake the LCD unnecessarily.

var clockMinute = -1;

setInterval(function() {
  if (!Bangle.isLCDOn()) return;

  var minute = Math.floor(Date.now() / 60000);

  if (minute !== clockMinute) {
    clockMinute = minute;
    drawClock();
    g.flip();
  }
}, 1000);

// -------- INITIALISATION --------

loadCheckpoint();
loadMinimum();
drawScreen();

print(
  "Circadian Recorder ready -",
  checkpointStatus
);