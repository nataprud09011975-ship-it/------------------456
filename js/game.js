(function () {
  "use strict";

  if (typeof THREE === "undefined") {
    document.body.innerHTML = "<p style='padding:24px;font-family:sans-serif'>Не удалось загрузить Three.js.</p>";
    return;
  }

  const BRICK_L = 0.9;
  const BRICK_T = 0.44;
  const BRICK_H = 0.4;
  const JOINT = 0.02;
  const STEP = BRICK_L + JOINT;
  const FRONT_N = 5;
  const SIDE_N = 4;
  const LAYERS = 4;
  const OUTER_W = FRONT_N * STEP;
  const INNER_D = SIDE_N * STEP;
  const OUTER_D = INNER_D + 2 * BRICK_T;
  const OX = -OUTER_W / 2;
  const OZ = -OUTER_D / 2;
  const FOUNDATION_TOP = 0.18;
  const SPARE_BRICKS = 8;
  const CRANE = { x: 8.2, z: 8.4, minReach: 3.2, maxReach: 20.5 };
  const MAGNET_XZ = 1.55;
  const MAGNET_Y = 6.5;
  const grabBox = new THREE.Box3();

  let NEED_BRICKS = 16;
  let masonrySlots = [];
  let slotById = {};
  let ghosts = [];

  const canvas = document.getElementById("scene");
  const hintEl = document.getElementById("hint");
  const toastEl = document.getElementById("toast");
  const grabBtn = document.getElementById("grab-btn");
  const heightSlider = document.getElementById("height-slider");
  const hud = document.getElementById("hud");
  const heightPanel = document.getElementById("height-panel");
  const startOverlay = document.getElementById("start-overlay");
  const winOverlay = document.getElementById("win-overlay");

  const isMobile = window.matchMedia("(pointer: coarse)").matches;
  const clock = new THREE.Clock();
  const pointer = new THREE.Vector2(0, 0.2);
  const raycaster = new THREE.Raycaster();
  const hookPlane = new THREE.Plane();
  const movePoint = new THREE.Vector3();
  const tmp = new THREE.Vector3();
  const tmp2 = new THREE.Vector3();
  const up = new THREE.Vector3(0, 1, 0);
  const grabFrom = new THREE.Vector2();

  let renderer, scene, camera, sun;
  let playing = false;
  let won = false;
  let pieces = [];
  let occupancy = [];
  let carrying = null;
  let nearest = null;
  let hook = null;
  let magnet = null;
  let cable = null;
  let trolley = null;
  let slewing = null;
  let reticle = null;
  let hookTarget = new THREE.Vector3(0, 5.4, 0);
  let hookPos = new THREE.Vector3(0, 5.4, 0);
  let hookPrev = new THREE.Vector3();
  let heightHold = 0;
  let toastTimer = 0;
  let pointerOnCanvas = false;
  let dragStart = null;
  let pickupLock = 0;
  let canAutoPlace = false;
  let stickyWall = null;
  let sway = 0;
  let winTime = 0;
  let winCamFrom = new THREE.Vector3(16.8, 11.4, 6.4);
  let confetti = [];
  let trees = [];
  let clouds = [];
  let audioCtx = null;

  const mats = {};

  function overlap1D(a0, a1, b0, b1) {
    return Math.max(0, Math.min(a1, b1) - Math.max(a0, b0));
  }

  function wallPose(wall, along, layer, len, height) {
    const h = height || BRICK_H;
    const y = FOUNDATION_TOP + layer * BRICK_H + h / 2;
    const t = BRICK_T / 2;
    const mid = along + len / 2;
    if (wall === "near") return { x: OX + mid, y, z: OZ + OUTER_D - t, rot: 0 };
    if (wall === "far") return { x: OX + mid, y, z: OZ + t, rot: 0 };
    if (wall === "left") return { x: OX + t, y, z: OZ + BRICK_T + mid, rot: Math.PI / 2 };
    return { x: OX + OUTER_W - t, y, z: OZ + BRICK_T + mid, rot: Math.PI / 2 };
  }

  function bondSegments(length, layer) {
    const segs = [];
    const offset = layer % 2 === 0 ? 0 : STEP * 0.5;
    for (let a = offset; a + STEP <= length + 0.001; a += STEP) {
      segs.push({ a, b: a + STEP });
    }
    return segs;
  }

  function withMid(seg) {
    return { a: seg.a, b: seg.b, along: (seg.a + seg.b) * 0.5, len: seg.b - seg.a };
  }

  function overlapsOpening(wall, layer, a, b) {
    return masonrySlots.some((s) => (
      s.kind !== "brick" && s.wall === wall && s.cutLayers.indexOf(layer) !== -1 &&
      overlap1D(s.a, s.b, a, b) > 0.12
    ));
  }

  function brickCells(wall, layer) {
    const length = wallLength(wall);
    const half = STEP * 0.5;
    const odd = layer % 2 === 1;
    const cells = [];
    function addCell(a, b) {
      if (a < -0.03 || b > length + 0.03) return;
      if (b - a < half - 0.03) return;
      if (overlapsOpening(wall, layer, a, b)) return;
      if (cells.some((c) => overlap1D(c.a, c.b, a, b) > 0.14)) return;
      cells.push(withMid({ a, b }));
    }
    if (!odd) {
      for (let a = 0; a + STEP <= length + 0.001; a += STEP) addCell(a, a + STEP);
    } else {
      for (let a = half; a + STEP <= length - half + 0.001; a += STEP) addCell(a, a + STEP);
      masonrySlots.forEach((s) => {
        if (s.kind !== "door" || s.wall !== wall || s.cutLayers.indexOf(layer) === -1) return;
        addCell(s.a - half, s.a);
        addCell(s.b, s.b + half);
      });
    }
    return cells;
  }

  function cornerDefs() {
    const h = STEP * 0.5;
    return [
      { id: "fl", parts: [{ wall: "near", a: 0, b: h }, { wall: "left", a: INNER_D - h, b: INNER_D }] },
      { id: "fr", parts: [{ wall: "near", a: OUTER_W - h, b: OUTER_W }, { wall: "right", a: INNER_D - h, b: INNER_D }] },
      { id: "bl", parts: [{ wall: "far", a: 0, b: h }, { wall: "left", a: 0, b: h }] },
      { id: "br", parts: [{ wall: "far", a: OUTER_W - h, b: OUTER_W }, { wall: "right", a: 0, b: h }] }
    ];
  }

  function cornerCells(layer) {
    return layer % 2 === 1 ? cornerDefs() : [];
  }

  function countLayerBricks(layer) {
    return ["near", "far", "left", "right"].reduce((n, wall) => n + brickCells(wall, layer).length, 0) +
      cornerCells(layer).length;
  }

  function cutOpenings(segs, wall, layer) {
    let result = segs.slice();
    masonrySlots.filter((s) => s.kind !== "brick" && s.wall === wall && s.cutLayers.indexOf(layer) !== -1).forEach((o) => {
      const next = [];
      result.forEach((s) => {
        if (s.b <= o.a + 0.012 || s.a >= o.b - 0.012) {
          next.push(s);
          return;
        }
        if (s.a < o.a - 0.012) next.push({ a: s.a, b: o.a });
        if (s.b > o.b + 0.012) next.push({ a: o.b, b: s.b });
      });
      result = next;
    });
    return result.filter((s) => s.b - s.a >= 0.2);
  }

  function addSlot(slot) {
    masonrySlots.push(slot);
    slotById[slot.id] = slot;
  }

  function buildMasonry() {
    masonrySlots = [];
    slotById = {};
    const doorA = STEP * Math.floor(FRONT_N / 2);
    const doorB = doorA + STEP;
    const winA = STEP * (SIDE_N / 2 - 0.5);
    const winB = winA + STEP;

    const doorPose = wallPose("near", doorA, 0, doorB - doorA, BRICK_H * 2);
    addSlot({
      id: "door",
      kind: "door",
      wall: "near",
      a: doorA,
      b: doorB,
      len: doorB - doorA,
      layer: 0,
      cutLayers: [0, 1],
      filled: null,
      pos: new THREE.Vector3(doorPose.x, doorPose.y, doorPose.z),
      rot: doorPose.rot
    });

    [["left", "window-l"], ["right", "window-r"]].forEach(([wall, id]) => {
      const pose = wallPose(wall, winA, 1, winB - winA, BRICK_H);
      addSlot({
        id,
        kind: "window",
        wall,
        a: winA,
        b: winB,
        len: winB - winA,
        layer: 1,
        cutLayers: [1],
        filled: null,
        pos: new THREE.Vector3(pose.x, pose.y, pose.z),
        rot: pose.rot
      });
    });
    NEED_BRICKS = 0;
    for (let layer = 0; layer < LAYERS; layer++) NEED_BRICKS += countLayerBricks(layer);
  }

  function slotSupport(slot) {
    if (slot.layer === 0) return true;
    const below = masonrySlots.some((s) => (
      s.kind === "brick" && s.filled && s.wall === slot.wall && s.layer === slot.layer - 1 &&
      overlap1D(s.a, s.b, slot.a, slot.b) > 0.12
    ));
    if (below) return true;
    return masonrySlots.some((o) => (
      o.kind !== "brick" && o.wall === slot.wall && o.cutLayers.indexOf(slot.layer - 1) !== -1 &&
      overlap1D(o.a, o.b, slot.a, slot.b) > 0.18 && slot.layer >= 2
    ));
  }

  function hasSideNeighbor(slot) {
    return masonrySlots.some((s) => (
      s.kind === "brick" && s.filled && s.wall === slot.wall && s.layer === slot.layer &&
      (Math.abs(s.b - slot.a) < 0.06 || Math.abs(s.a - slot.b) < 0.06)
    ));
  }

  function nearHouse(x, z) {
    return x > OX - 1.6 && x < OX + OUTER_W + 1.6 && z > OZ - 1.6 && z < OZ + OUTER_D + 1.6;
  }

  function wallLength(wall) {
    return (wall === "near" || wall === "far") ? OUTER_W : INNER_D;
  }

  function wallCandidates(x, z) {
    const yNear = OZ + OUTER_D - BRICK_T / 2;
    const yFar = OZ + BRICK_T / 2;
    const xLeft = OX + BRICK_T / 2;
    const xRight = OX + OUTER_W - BRICK_T / 2;
    const minAlong = BRICK_L * 0.5;
    const list = [
      {
        wall: "near",
        dist: Math.abs(z - yNear),
        rot: 0,
        px: THREE.MathUtils.clamp(x, OX + minAlong, OX + OUTER_W - minAlong),
        pz: yNear,
        maxAlong: OUTER_W
      },
      {
        wall: "far",
        dist: Math.abs(z - yFar),
        rot: 0,
        px: THREE.MathUtils.clamp(x, OX + minAlong, OX + OUTER_W - minAlong),
        pz: yFar,
        maxAlong: OUTER_W
      },
      {
        wall: "left",
        dist: Math.abs(x - xLeft),
        rot: Math.PI / 2,
        px: xLeft,
        pz: THREE.MathUtils.clamp(z, OZ + BRICK_T + minAlong, OZ + OUTER_D - BRICK_T - minAlong),
        maxAlong: INNER_D
      },
      {
        wall: "right",
        dist: Math.abs(x - xRight),
        rot: Math.PI / 2,
        px: xRight,
        pz: THREE.MathUtils.clamp(z, OZ + BRICK_T + minAlong, OZ + OUTER_D - BRICK_T - minAlong),
        maxAlong: INNER_D
      }
    ];
    list.forEach((item) => {
      item.along = (item.wall === "near" || item.wall === "far") ? item.px - OX : item.pz - (OZ + BRICK_T);
    });
    return list;
  }

  function pickWall(x, z, maxDist) {
    const list = wallCandidates(x, z);
    list.sort((a, b) => a.dist - b.dist);
    const nearest = list[0];
    if (!nearest || nearest.dist > maxDist) return null;
    return nearest;
  }

  function contourInfo(x, z) {
    return pickWall(x, z, 8) || wallCandidates(x, z).sort((a, b) => a.dist - b.dist)[0];
  }

  function occupiedCell(wall, layer, a, b, except) {
    return pieces.some((p) => {
      if (p === except || !p.userData.onHouse || p.userData.type !== "brick") return false;
      if ((p.userData.layer || 0) !== layer) return false;
      if (p.userData.parts && p.userData.parts.length) {
        return p.userData.parts.some((part) => (
          part.wall === wall && overlap1D(part.a, part.b, a, b) > 0.14
        ));
      }
      if (p.userData.wall !== wall) return false;
      const pa = p.userData.a;
      const pb = p.userData.b;
      if (pa == null || pb == null) {
        const half = (p.userData.brickLen || BRICK_L) * 0.5;
        return overlap1D(p.userData.along - half, p.userData.along + half, a, b) > 0.18;
      }
      return overlap1D(pa, pb, a, b) > 0.18;
    });
  }

  function occupiedCorner(def, layer, except) {
    if (pieces.some((p) => (
      p !== except && p.userData.onHouse && p.userData.type === "brick" &&
      p.userData.cornerId === def.id && (p.userData.layer || 0) === layer
    ))) return true;
    return def.parts.some((part) => occupiedCell(part.wall, layer, part.a, part.b, except));
  }

  function cornerSupported(def, layer, except) {
    if (layer <= 0) return true;
    return def.parts.every((part) => cellSupported(part.wall, layer, part.a, part.b, except));
  }

  function cellSupported(wall, layer, a, b, except) {
    if (layer <= 0) return true;
    if (occupiedCell(wall, layer - 1, a, b, except)) return true;
    return masonrySlots.some((s) => (
      s.kind !== "brick" && s.wall === wall && s.cutLayers.indexOf(layer - 1) !== -1 &&
      overlap1D(s.a, s.b, a, b) > 0.16
    ));
  }

  function poseFromAlong(wall, along, y) {
    if (wall === "near") return { x: OX + along, y, z: OZ + OUTER_D - BRICK_T / 2, rot: 0 };
    if (wall === "far") return { x: OX + along, y, z: OZ + BRICK_T / 2, rot: 0 };
    if (wall === "left") return { x: OX + BRICK_T / 2, y, z: OZ + BRICK_T + along, rot: Math.PI / 2 };
    return { x: OX + OUTER_W - BRICK_T / 2, y, z: OZ + BRICK_T + along, rot: Math.PI / 2 };
  }

  function brickFootprints(source) {
    if (source.arms && source.arms.length) return source.arms;
    if (source.userData && source.userData.arms && source.userData.arms.length) return source.userData.arms;
    if (source.position) return [{ x: source.position.x, z: source.position.z, wall: source.userData && source.userData.wall }];
    return [{ x: source.x, z: source.z, wall: source.wall }];
  }

  function poseHitsBrick(pose, except) {
    const posePts = brickFootprints(pose);
    return pieces.some((p) => {
      if (p === except || !p.userData.onHouse || p.userData.type !== "brick") return false;
      if ((p.userData.layer || 0) !== pose.layer) return false;
      const pts = brickFootprints(p);
      return posePts.some((a) => pts.some((b) => {
        if (a.wall && b.wall && a.wall !== b.wall) return false;
        const dx = a.x - b.x;
        const dz = a.z - b.z;
        return dx * dx + dz * dz < 0.18 * 0.18;
      }));
    });
  }

  function makeBrickPose(wall, cell, layer) {
    const y = FOUNDATION_TOP + layer * BRICK_H + BRICK_H * 0.5;
    const pose = poseFromAlong(wall, cell.along, y);
    pose.wall = wall;
    pose.along = cell.along;
    pose.layer = layer;
    pose.len = cell.len * BRICK_L / STEP;
    pose.a = cell.a;
    pose.b = cell.b;
    pose.y = y;
    pose.corner = false;
    return pose;
  }

  function makeCornerPose(def, layer) {
    const y = FOUNDATION_TOP + layer * BRICK_H + BRICK_H * 0.5;
    const arms = def.parts.map((part) => {
      const cell = withMid({ a: part.a, b: part.b });
      const wp = poseFromAlong(part.wall, cell.along, y);
      return {
        wall: part.wall,
        a: part.a,
        b: part.b,
        along: cell.along,
        len: cell.len * BRICK_L / STEP,
        x: wp.x,
        z: wp.z,
        rot: wp.rot
      };
    });
    return {
      corner: true,
      cornerId: def.id,
      parts: def.parts.map((p) => ({ wall: p.wall, a: p.a, b: p.b })),
      arms,
      layer,
      y,
      x: (arms[0].x + arms[1].x) * 0.5,
      z: (arms[0].z + arms[1].z) * 0.5,
      rot: 0,
      wall: arms[0].wall,
      along: arms[0].along,
      a: arms[0].a,
      b: arms[0].b,
      len: BRICK_L
    };
  }

  function wallHasPlace(wall, except) {
    for (let layer = 0; layer < LAYERS; layer++) {
      const cells = brickCells(wall, layer);
      for (let i = 0; i < cells.length; i++) {
        const col = cells[i];
        if (occupiedCell(wall, layer, col.a, col.b, except)) continue;
        if (!cellSupported(wall, layer, col.a, col.b, except)) continue;
        const pose = makeBrickPose(wall, col, layer);
        if (poseHitsBrick(pose, except)) continue;
        return true;
      }
      const corners = cornerCells(layer);
      for (let i = 0; i < corners.length; i++) {
        const def = corners[i];
        if (!def.parts.some((p) => p.wall === wall)) continue;
        if (occupiedCorner(def, layer, except)) continue;
        if (!cornerSupported(def, layer, except)) continue;
        const pose = makeCornerPose(def, layer);
        if (poseHitsBrick(pose, except)) continue;
        return true;
      }
    }
    return false;
  }

  function cornerWallsAt(x, z) {
    const spots = [
      { x: OX, z: OZ, walls: ["far", "left"] },
      { x: OX + OUTER_W, z: OZ, walls: ["far", "right"] },
      { x: OX, z: OZ + OUTER_D, walls: ["near", "left"] },
      { x: OX + OUTER_W, z: OZ + OUTER_D, walls: ["near", "right"] }
    ];
    let best = null;
    let bestD = 1.9;
    spots.forEach((c) => {
      const d = Math.hypot(x - c.x, z - c.z);
      if (d < bestD) {
        bestD = d;
        best = c.walls;
      }
    });
    return best;
  }

  function wallsToConsider(x, z, maxDist) {
    const ranked = wallCandidates(x, z).slice().sort((a, b) => a.dist - b.dist);
    if (!ranked[0] || ranked[0].dist > maxDist) return [];
    const consider = [ranked[0]];
    const atCorner = cornerWallsAt(x, z);
    if (atCorner) {
      ranked.forEach((w) => {
        if (atCorner.indexOf(w.wall) === -1) return;
        if (consider.some((c) => c.wall === w.wall)) return;
        if (w.dist <= maxDist + 0.55) consider.push(w);
      });
    } else if (ranked[1] && ranked[1].dist < 0.9 && ranked[1].dist - ranked[0].dist < 0.55) {
      consider.push(ranked[1]);
    }
    return consider;
  }

  function computeBrickPlacement(piece, maxWallDist) {
    const limit = maxWallDist == null ? 2.8 : maxWallDist;
    const consider = wallsToConsider(piece.position.x, piece.position.z, limit);
    if (!consider.length) return null;
    const wallSet = {};
    consider.forEach((w) => { wallSet[w.wall] = w; });
    let best = null;
    let bestScore = 1e9;

    function considerPose(pose, extra) {
      if (poseHitsBrick(pose, piece)) return;
      const xz = Math.hypot(piece.position.x - pose.x, piece.position.z - pose.z);
      const score = xz + pose.layer * 0.1 + extra;
      if (score < bestScore) {
        bestScore = score;
        best = pose;
      }
    }

    consider.forEach((info) => {
      for (let layer = 0; layer < LAYERS; layer++) {
        const cells = brickCells(info.wall, layer);
        for (let i = 0; i < cells.length; i++) {
          const cell = cells[i];
          if (occupiedCell(info.wall, layer, cell.a, cell.b, piece)) continue;
          if (!cellSupported(info.wall, layer, cell.a, cell.b, piece)) continue;
          const pose = makeBrickPose(info.wall, cell, layer);
          const atEnd = cell.a < 0.05 || cell.b > wallLength(info.wall) - 0.05;
          const turnBonus = atEnd && consider.length > 1 ? -0.18 : 0;
          considerPose(pose, info.dist * 0.28 + turnBonus);
        }
      }
    });

    for (let layer = 0; layer < LAYERS; layer++) {
      const corners = cornerCells(layer);
      for (let i = 0; i < corners.length; i++) {
        const def = corners[i];
        if (!def.parts.some((p) => wallSet[p.wall])) continue;
        if (occupiedCorner(def, layer, piece)) continue;
        if (!cornerSupported(def, layer, piece)) continue;
        const pose = makeCornerPose(def, layer);
        const dist = Math.min.apply(null, def.parts.map((p) => (wallSet[p.wall] ? wallSet[p.wall].dist : 9)));
        const bonus = consider.length > 1 ? -0.38 : 0;
        considerPose(pose, dist * 0.28 + bonus);
      }
    }
    return best;
  }

  function commitBrickPlacement(piece, pose) {
    if (pose.corner) {
      setBrickCorner(piece, pose);
      piece.position.set(pose.x, pose.y, pose.z);
      piece.rotation.set(0, 0, 0);
      piece.userData.cornerId = pose.cornerId;
      piece.userData.parts = pose.parts;
      piece.userData.arms = pose.arms;
    } else {
      restoreBrickShape(piece);
      setBrickLength(piece, pose.len || BRICK_L);
      piece.position.set(pose.x, pose.y, pose.z);
      piece.rotation.set(0, pose.rot, 0);
      piece.userData.cornerId = null;
      piece.userData.parts = null;
      piece.userData.arms = null;
    }
    piece.userData.onHouse = true;
    piece.userData.wall = pose.wall;
    piece.userData.along = pose.along;
    piece.userData.layer = pose.layer;
    piece.userData.a = pose.a;
    piece.userData.b = pose.b;
    piece.userData.slotIds = [];
    piece.userData.falling = false;
  }

  function slotDist(piece, slot) {
    const xz = Math.hypot(piece.position.x - slot.pos.x, piece.position.z - slot.pos.z);
    const dy = Math.abs(piece.position.y - slot.pos.y);
    let d = xz + dy * 0.04;
    if (slot.layer > 0 && hasSideNeighbor(slot)) d -= 0.12;
    return d;
  }

  function makeCanvasTexture(size, draw, repeatX, repeatY) {
    const c = document.createElement("canvas");
    c.width = c.height = size;
    draw(c.getContext("2d"), size);
    const tex = new THREE.CanvasTexture(c);
    tex.wrapS = tex.wrapT = THREE.RepeatWrapping;
    tex.repeat.set(repeatX || 1, repeatY || 1);
    tex.colorSpace = THREE.SRGBColorSpace;
    tex.anisotropy = 8;
    return tex;
  }

  function initMaterials() {
    mats.grass = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(256, (ctx, s) => {
        ctx.fillStyle = "#3f8a38";
        ctx.fillRect(0, 0, s, s);
        for (let i = 0; i < 1400; i++) {
          ctx.fillStyle = i % 3 === 0 ? "#4f9d42" : i % 3 === 1 ? "#2f6f2c" : "#5aad48";
          ctx.fillRect(Math.random() * s, Math.random() * s, 1 + Math.random() * 3, 1 + Math.random() * 4);
        }
      }, 28, 28),
      roughness: 0.95
    });
    mats.dirt = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(256, (ctx, s) => {
        ctx.fillStyle = "#8a5a32";
        ctx.fillRect(0, 0, s, s);
        for (let i = 0; i < 900; i++) {
          ctx.fillStyle = Math.random() > 0.5 ? "#7a4b28" : "#a06a3c";
          ctx.beginPath();
          ctx.arc(Math.random() * s, Math.random() * s, 1 + Math.random() * 4, 0, Math.PI * 2);
          ctx.fill();
        }
      }, 6, 6),
      roughness: 1
    });
    mats.concrete = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(512, (ctx, s) => {
        ctx.fillStyle = "#c5c1b5";
        ctx.fillRect(0, 0, s, s);
        ctx.fillStyle = "#b9b4a8";
        for (let i = 0; i < 400; i++) ctx.fillRect(Math.random() * s, Math.random() * s, 2, 2);
        const pad = 40;
        const innerW = s - pad * 2;
        const innerH = s - pad * 2;
        const sx = innerW / OUTER_W;
        const sz = innerH / OUTER_D;
        function X(x) { return pad + (x - OX) * sx; }
        function Z(z) { return pad + (z - OZ) * sz; }
        ctx.strokeStyle = "#9a9588";
        ctx.lineWidth = 3;
        ctx.strokeRect(pad, pad, innerW, innerH);
        ctx.fillStyle = "rgba(232,228,216,0.45)";
        ctx.fillRect(X(OX), Z(OZ), OUTER_W * sx, BRICK_T * sz);
        ctx.fillRect(X(OX), Z(OZ + OUTER_D - BRICK_T), OUTER_W * sx, BRICK_T * sz);
        ctx.fillRect(X(OX), Z(OZ + BRICK_T), BRICK_T * sx, INNER_D * sz);
        ctx.fillRect(X(OX + OUTER_W - BRICK_T), Z(OZ + BRICK_T), BRICK_T * sx, INNER_D * sz);
      }),
      roughness: 0.86
    });
    mats.brick = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(128, (ctx, s) => {
        ctx.fillStyle = "#d9d4c8";
        ctx.fillRect(0, 0, s, s);
        ctx.fillStyle = "#f6f3ea";
        ctx.fillRect(4, 4, s - 8, s - 8);
        ctx.fillStyle = "#ece8de";
        ctx.fillRect(10, 10, s - 28, 18);
      }),
      roughness: 0.82
    });
    mats.orange = new THREE.MeshStandardMaterial({ color: 0xff6a00, metalness: 0.38, roughness: 0.42 });
    mats.orangeDark = new THREE.MeshStandardMaterial({ color: 0xd45500, metalness: 0.4, roughness: 0.4 });
    mats.steel = new THREE.MeshStandardMaterial({ color: 0x6d7380, metalness: 0.7, roughness: 0.32 });
    mats.cabin = new THREE.MeshStandardMaterial({ color: 0xffc107, metalness: 0.25, roughness: 0.5 });
    mats.glass = new THREE.MeshStandardMaterial({
      color: 0xc8ecff,
      transparent: true,
      opacity: 0.38,
      roughness: 0.08,
      metalness: 0.05
    });
    mats.frame = new THREE.MeshStandardMaterial({ color: 0xf7f7f7, roughness: 0.45 });
    mats.door = new THREE.MeshStandardMaterial({ color: 0x6b3a1f, roughness: 0.7 });
    mats.doorDark = new THREE.MeshStandardMaterial({ color: 0x4e2914, roughness: 0.72 });
    mats.roof = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(128, (ctx, s) => {
        ctx.fillStyle = "#c62828";
        ctx.fillRect(0, 0, s, s);
        ctx.strokeStyle = "#9b1b1b";
        ctx.lineWidth = 2;
        const rowH = 16;
        for (let row = 0; row < s / rowH; row++) {
          const y = row * rowH;
          ctx.beginPath();
          ctx.moveTo(0, y);
          ctx.lineTo(s, y);
          ctx.stroke();
          const off = (row % 2) * 20;
          for (let x = -20 + off; x < s + 20; x += 40) {
            ctx.beginPath();
            ctx.moveTo(x, y);
            ctx.lineTo(x, y + rowH);
            ctx.stroke();
          }
        }
      }, 5, 4),
      roughness: 0.58
    });
    mats.roofDark = new THREE.MeshStandardMaterial({ color: 0xb71c1c, roughness: 0.65 });
    mats.wood = new THREE.MeshStandardMaterial({ color: 0x8d6239, roughness: 0.85 });
    mats.bark = new THREE.MeshStandardMaterial({ color: 0x5b3a22, roughness: 0.95 });
    mats.leaf = new THREE.MeshStandardMaterial({ color: 0x2e8b3a, roughness: 0.9 });
    mats.leaf2 = new THREE.MeshStandardMaterial({ color: 0x1f6b2c, roughness: 0.9 });
    mats.stripe = new THREE.MeshStandardMaterial({
      map: makeCanvasTexture(64, (ctx, s) => {
        ctx.fillStyle = "#ff7a00";
        ctx.fillRect(0, 0, s, s);
        ctx.fillStyle = "#f4f4f4";
        ctx.fillRect(0, 0, s, s / 2);
      }, 1, 6),
      roughness: 0.55
    });
  }

  function box(w, h, d, mat, x, y, z, parent) {
    const m = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), mat);
    m.position.set(x || 0, y || 0, z || 0);
    m.castShadow = true;
    m.receiveShadow = true;
    (parent || scene).add(m);
    return m;
  }

  function cyl(rTop, rBot, h, mat, x, y, z, parent) {
    const m = new THREE.Mesh(new THREE.CylinderGeometry(rTop, rBot, h, 10), mat);
    m.position.set(x || 0, y || 0, z || 0);
    m.castShadow = true;
    m.receiveShadow = true;
    (parent || scene).add(m);
    return m;
  }

  function createRenderer() {
    renderer = new THREE.WebGLRenderer({ canvas, antialias: !isMobile, powerPreference: "high-performance" });
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, isMobile ? 1.5 : 2));
    renderer.setSize(window.innerWidth, window.innerHeight);
    renderer.outputColorSpace = THREE.SRGBColorSpace;
    renderer.shadowMap.enabled = true;
    renderer.shadowMap.type = THREE.PCFSoftShadowMap;
    renderer.toneMapping = THREE.ACESFilmicToneMapping;
    renderer.toneMappingExposure = 1.05;
  }

  function createScene() {
    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x8ecff0);
    scene.fog = new THREE.Fog(0x9fd6f0, 32, 78);

    camera = new THREE.PerspectiveCamera(46, window.innerWidth / window.innerHeight, 0.1, 120);
    camera.position.set(16.8, 11.4, 6.4);
    camera.lookAt(-0.4, 1.3, 0.1);

    scene.add(new THREE.HemisphereLight(0xc6e8ff, 0x5a7a3a, 0.72));
    scene.add(new THREE.AmbientLight(0xfff5e6, 0.22));
    sun = new THREE.DirectionalLight(0xfff3d2, 1.2);
    sun.position.set(16, 26, 10);
    sun.castShadow = true;
    const mapSize = isMobile ? 1024 : 2048;
    sun.shadow.mapSize.set(mapSize, mapSize);
    sun.shadow.camera.near = 2;
    sun.shadow.camera.far = 70;
    sun.shadow.camera.left = -22;
    sun.shadow.camera.right = 22;
    sun.shadow.camera.top = 22;
    sun.shadow.camera.bottom = -22;
    sun.shadow.bias = -0.0007;
    scene.add(sun);
    scene.add(sun.target);

    const sky = new THREE.Mesh(
      new THREE.SphereGeometry(80, 20, 12),
      new THREE.MeshBasicMaterial({ color: 0x8ecff0, side: THREE.BackSide })
    );
    scene.add(sky);

    const sunBall = new THREE.Mesh(
      new THREE.SphereGeometry(2.2, 16, 16),
      new THREE.MeshBasicMaterial({ color: 0xfff1a8 })
    );
    sunBall.position.set(28, 34, 12);
    scene.add(sunBall);
  }

  function createWorld() {
    const grass = new THREE.Mesh(new THREE.PlaneGeometry(90, 90), mats.grass);
    grass.rotation.x = -Math.PI / 2;
    grass.receiveShadow = true;
    scene.add(grass);

    const earthRing = new THREE.Mesh(new THREE.CircleGeometry(16, 28), mats.dirt);
    earthRing.rotation.x = -Math.PI / 2;
    earthRing.position.y = 0.01;
    earthRing.receiveShadow = true;
    scene.add(earthRing);

    const dirt = new THREE.Mesh(new THREE.BoxGeometry(18, 0.08, 16), mats.dirt);
    dirt.position.set(0, 0.05, 0.4);
    dirt.receiveShadow = true;
    scene.add(dirt);

    const foundation = new THREE.Mesh(new THREE.BoxGeometry(OUTER_W + 0.85, 0.16, OUTER_D + 0.85), mats.concrete);
    foundation.position.set(0, FOUNDATION_TOP - 0.08, 0);
    foundation.receiveShadow = true;
    foundation.castShadow = true;
    scene.add(foundation);

    for (let i = 0; i < 14; i++) {
      const t = i / 14;
      const x = -10.2 + t * 20.4;
      box(0.12, 1.05, 0.12, mats.orangeDark, x, 0.52, -8.2);
      box(0.12, 1.05, 0.12, mats.orangeDark, x, 0.52, 9.6);
      if (i % 2 === 0) {
        box(1.55, 0.32, 0.07, mats.stripe, x + 0.7, 0.7, -8.2);
        box(1.55, 0.32, 0.07, mats.stripe, x + 0.7, 0.7, 9.6);
      }
    }
    for (let i = 0; i < 12; i++) {
      const t = i / 12;
      const z = -8.2 + t * 17.8;
      box(0.12, 1.05, 0.12, mats.orangeDark, -10.2, 0.52, z);
      if (i % 2 === 0) {
        box(0.07, 0.32, 1.4, mats.stripe, -10.2, 0.7, z + 0.6);
      }
    }

    createTrees();
    createClouds();
    createSign();
    createPallets();
    createCrane();
    createReticle();
  }

  function createTree(x, z, scale) {
    const g = new THREE.Group();
    g.position.set(x, 0, z);
    g.scale.setScalar(scale);
    cyl(0.22, 0.3, 1.6, mats.bark, 0, 0.8, 0, g);
    const c1 = new THREE.Mesh(new THREE.ConeGeometry(1.25, 2.1, 8), mats.leaf);
    c1.position.y = 2.3;
    c1.castShadow = true;
    g.add(c1);
    const c2 = new THREE.Mesh(new THREE.ConeGeometry(0.95, 1.6, 8), mats.leaf2);
    c2.position.y = 3.15;
    c2.castShadow = true;
    g.add(c2);
    scene.add(g);
    trees.push(g);
  }

  function createTrees() {
    const spots = [
      [-16, -9, 1.1], [-14, 8, 0.9], [-18, 2, 1.25], [16, -11, 1], [18, 5, 1.15],
      [13, 14, 0.85], [-9, -16, 1.05], [5, -17, 0.8], [-17, -14, 0.7], [19, -4, 1.2],
      [10, -15, 0.95], [-12, 14, 1], [21, 9, 0.75]
    ];
    spots.forEach(([x, z, s]) => createTree(x, z, s));
    for (let i = 0; i < 10; i++) {
      const bush = new THREE.Mesh(new THREE.SphereGeometry(0.45 + Math.random() * 0.25, 8, 6), i % 2 ? mats.leaf : mats.leaf2);
      bush.position.set(-11 + Math.random() * 22, 0.35, -12 + Math.random() * 6);
      if (Math.abs(bush.position.x) < 6 && Math.abs(bush.position.z) < 5) bush.position.x += 10;
      bush.castShadow = true;
      scene.add(bush);
    }
  }

  function createClouds() {
    for (let i = 0; i < 7; i++) {
      const g = new THREE.Group();
      const n = 3 + (i % 3);
      for (let k = 0; k < n; k++) {
        const puff = new THREE.Mesh(
          new THREE.SphereGeometry(1.1 + k * 0.25, 10, 8),
          new THREE.MeshStandardMaterial({ color: 0xffffff, roughness: 1 })
        );
        puff.position.set(k * 1.3 - 1, (k % 2) * 0.35, (k - 1) * 0.4);
        g.add(puff);
      }
      g.position.set(-20 + i * 8, 16 + (i % 3), -18 + (i % 4) * 6);
      g.userData.speed = 0.12 + i * 0.02;
      scene.add(g);
      clouds.push(g);
    }
  }

  function createSign() {
    const posts = box(0.12, 2.2, 0.12, mats.wood, -5.6, 1.1, 4.8);
    box(0.12, 2.2, 0.12, mats.wood, -3.4, 1.1, 4.8);
    const board = box(2.5, 1.15, 0.1, mats.wood, -4.5, 2.05, 4.8);
    const c = document.createElement("canvas");
    c.width = 512;
    c.height = 256;
    const ctx = c.getContext("2d");
    ctx.fillStyle = "#6b3a1f";
    ctx.fillRect(0, 0, 512, 256);
    ctx.fillStyle = "#f0e2c4";
    ctx.fillRect(14, 14, 484, 228);
    ctx.fillStyle = "#e85d04";
    ctx.font = "bold 44px Nunito, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("ПОСТРОЙ СВОЙ ДОМ", 256, 120);
    ctx.fillStyle = "#5b4636";
    ctx.font = "bold 26px Nunito, sans-serif";
    ctx.fillText("строим аккуратно", 256, 170);
    const tex = new THREE.CanvasTexture(c);
    tex.colorSpace = THREE.SRGBColorSpace;
    const face = new THREE.Mesh(
      new THREE.PlaneGeometry(2.35, 1.05),
      new THREE.MeshStandardMaterial({ map: tex, roughness: 0.8 })
    );
    face.position.set(-4.5, 2.05, 4.86);
    scene.add(face);
    posts.castShadow = true;
    board.castShadow = true;
  }

  function pallet(x, z, w, d) {
    const g = new THREE.Group();
    g.position.set(x, 0, z);
    box(w, 0.08, d, mats.wood, 0, 0.12, 0, g);
    for (let i = -1; i <= 1; i++) box(0.12, 0.1, d, mats.doorDark, i * (w * 0.35), 0.05, 0, g);
    scene.add(g);
    return g;
  }

  function createPallets() {
    pallet(-8.4, -3.05, 7.4, 2.7);
    pallet(-7.3, 1.6, 2.2, 1.6);
    pallet(7.1, -2.8, 1.6, 1.4);
    pallet(7.4, 2.2, 4.6, 3.4);
  }

  function addBeam(parent, w, h, d, x, y, z, rotY, rotZ, mat) {
    const m = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), mat || mats.orange);
    m.position.set(x, y, z);
    if (rotY) m.rotation.y = rotY;
    if (rotZ) m.rotation.z = rotZ;
    m.castShadow = true;
    parent.add(m);
    return m;
  }

  function createCrane() {
    const root = new THREE.Group();
    root.position.set(CRANE.x, 0, CRANE.z);
    scene.add(root);

    box(2.6, 0.35, 2.6, mats.steel, 0, 0.18, 0, root);
    box(1.8, 0.5, 1.1, mats.steel, 0.9, 0.45, 0.9, root);

    const mastH = 11.2;
    const hw = 0.42;
    const leg = new THREE.BoxGeometry(0.13, mastH, 0.13);
    [[-hw, -hw], [hw, -hw], [hw, hw], [-hw, hw]].forEach(([x, z]) => {
      const m = new THREE.Mesh(leg, mats.orange);
      m.position.set(x, mastH / 2 + 0.35, z);
      m.castShadow = true;
      root.add(m);
    });
    for (let y = 0.9; y < mastH; y += 1.15) {
      addBeam(root, hw * 2 + 0.13, 0.08, 0.08, 0, y, -hw, 0, 0, mats.orangeDark);
      addBeam(root, hw * 2 + 0.13, 0.08, 0.08, 0, y, hw, 0, 0, mats.orangeDark);
      addBeam(root, 0.08, 0.08, hw * 2 + 0.13, -hw, y, 0, 0, 0, mats.orangeDark);
      addBeam(root, 0.08, 0.08, hw * 2 + 0.13, hw, y, 0, 0, 0, mats.orangeDark);
      addBeam(root, hw * 2.4, 0.07, 0.07, 0, y + 0.45, 0, 0, Math.PI / 4, mats.orange);
    }

    slewing = new THREE.Group();
    slewing.position.y = mastH + 0.35;
    root.add(slewing);

    box(1.35, 0.85, 1.15, mats.cabin, 0, 0.2, 0.15, slewing);
    const cabGlass = box(0.7, 0.42, 0.06, mats.glass, 0, 0.28, -0.42, slewing);
    cabGlass.castShadow = false;
    box(0.9, 0.55, 2.4, mats.orangeDark, 0, 0.05, 1.5, slewing);
    box(0.7, 0.7, 0.9, mats.concrete, 0, 0.15, 2.55, slewing);

    const jibLen = 21;
    addBeam(slewing, 0.18, 0.18, jibLen, 0, 0.55, -jibLen / 2 + 0.4, 0, 0, mats.orange);
    addBeam(slewing, 0.1, 0.1, jibLen, -0.28, 0.2, -jibLen / 2 + 0.4);
    addBeam(slewing, 0.1, 0.1, jibLen, 0.28, 0.2, -jibLen / 2 + 0.4);
    for (let i = 1; i < 12; i++) {
      const z = -i * 1.65;
      addBeam(slewing, 0.08, 0.7, 0.08, -0.28, 0.38, z, 0, 0.4);
      addBeam(slewing, 0.08, 0.7, 0.08, 0.28, 0.38, z, 0, -0.4);
    }

    trolley = new THREE.Group();
    trolley.position.set(0, 0.12, -8);
    slewing.add(trolley);
    box(0.7, 0.22, 0.55, mats.steel, 0, 0, 0, trolley);

    hook = new THREE.Group();
    scene.add(hook);
    magnet = box(0.5, 0.22, 0.5, mats.steel.clone(), 0, 0, 0, hook);
    box(0.58, 0.08, 0.58, mats.orange, 0, 0.15, 0, hook);
    const hookGeo = new THREE.TorusGeometry(0.2, 0.055, 8, 16, Math.PI);
    const hookMesh = new THREE.Mesh(hookGeo, mats.orangeDark);
    hookMesh.rotation.x = Math.PI;
    hookMesh.position.y = -0.26;
    hookMesh.castShadow = true;
    hook.add(hookMesh);

    cable = cyl(0.025, 0.025, 1, mats.steel, 0, 0, 0);
    cable.castShadow = false;
  }

  function createReticle() {
    const g = new THREE.RingGeometry(0.28, 0.38, 24);
    reticle = new THREE.Mesh(g, new THREE.MeshBasicMaterial({ color: 0xff7a00, transparent: true, opacity: 0.85, side: THREE.DoubleSide }));
    reticle.rotation.x = -Math.PI / 2;
    reticle.position.y = 0.03;
    scene.add(reticle);
  }

  function restoreBrickShape(piece) {
    if (!piece || piece.userData.type !== "brick") return;
    while (piece.children.length > 1) piece.remove(piece.children[piece.children.length - 1]);
    const mesh = piece.children[0];
    if (mesh) {
      mesh.position.set(0, 0, 0);
      mesh.rotation.set(0, 0, 0);
      mesh.scale.set(1, 1, 1);
    }
    piece.userData.brickLen = BRICK_L;
    piece.userData.parts = null;
    piece.userData.arms = null;
    piece.userData.cornerId = null;
  }

  function setBrickCorner(piece, pose) {
    restoreBrickShape(piece);
    const src = piece.children[0];
    if (!src || !pose.arms) return;
    pose.arms.forEach((arm, i) => {
      let mesh = piece.children[i];
      if (!mesh) {
        mesh = src.clone();
        piece.add(mesh);
      }
      mesh.scale.set((arm.len || BRICK_L * 0.5) / BRICK_L, 1, 1);
      mesh.position.set(arm.x - pose.x, 0, arm.z - pose.z);
      mesh.rotation.set(0, arm.rot, 0);
    });
    piece.userData.brickLen = BRICK_L;
    piece.userData.cornerId = pose.cornerId;
    piece.userData.parts = pose.parts;
    piece.userData.arms = pose.arms;
  }

  function setBrickLength(piece, len) {
    const mesh = piece.children[0];
    if (mesh && mesh.scale) mesh.scale.set((len || BRICK_L) / BRICK_L, 1, 1);
    piece.userData.brickLen = len || BRICK_L;
  }

  function makeBrick() {
    const g = new THREE.Group();
    const shade = new THREE.MeshStandardMaterial({
      color: new THREE.Color(0xf4f0e6).offsetHSL(0, 0, (Math.random() - 0.5) * 0.05),
      map: mats.brick.map,
      roughness: 0.82
    });
    const mesh = new THREE.Mesh(new THREE.BoxGeometry(BRICK_L, BRICK_H, BRICK_T), shade);
    mesh.castShadow = true;
    mesh.receiveShadow = true;
    g.add(mesh);
    g.userData.type = "brick";
    g.userData.height = BRICK_H;
    g.userData.brickLen = BRICK_L;
    g.userData.hang = 0.28 + BRICK_H / 2;
    return g;
  }

  function makeWindow() {
    const g = new THREE.Group();
    const w = STEP - 0.04;
    const h = BRICK_H - 0.02;
    const t = 0.08;
    const d = 0.12;
    const frame = mats.frame.clone();
    const glassMat = mats.glass.clone();
    box(w, t, d, frame, 0, h / 2 - t / 2, 0, g);
    box(w, t, d, frame, 0, -h / 2 + t / 2, 0, g);
    box(t, h, d, frame, -w / 2 + t / 2, 0, 0, g);
    box(t, h, d, frame, w / 2 - t / 2, 0, 0, g);
    box(t * 0.7, h, d * 0.7, frame, 0, 0, 0, g);
    const glass = new THREE.Mesh(new THREE.PlaneGeometry(w - t * 2, h - t * 2), glassMat);
    glass.position.z = 0.01;
    g.add(glass);
    const glass2 = glass.clone();
    glass2.position.z = -0.01;
    glass2.rotation.y = Math.PI;
    g.add(glass2);
    g.userData.type = "window";
    g.userData.height = h;
    g.userData.hang = 0.3 + h / 2;
    return g;
  }

  function makeDoor() {
    const g = new THREE.Group();
    const w = STEP - 0.04;
    const h = BRICK_H * 2 - 0.02;
    const d = 0.12;
    box(w, h, d, mats.door.clone(), 0, 0, 0, g);
    box(w * 0.72, h * 0.28, 0.04, mats.doorDark.clone(), 0, 0.16, 0.05, g);
    box(w * 0.72, h * 0.28, 0.04, mats.doorDark.clone(), 0, -0.14, 0.05, g);
    cyl(0.035, 0.035, 0.08, new THREE.MeshStandardMaterial({ color: 0xd4a017, metalness: 0.7, roughness: 0.3 }), w * 0.32, 0, 0.08, g);
    box(w + 0.06, 0.05, 0.14, mats.frame, 0, h / 2 + 0.02, 0, g);
    g.userData.type = "door";
    g.userData.height = h;
    g.userData.hang = 0.3 + h / 2;
    return g;
  }

  function makeRoof() {
    const g = new THREE.Group();
    const overX = 0.38;
    const overZ = 0.32;
    const rise = 1.72;
    const thick = 0.09;
    const wallHalf = OUTER_W / 2;
    const eaveX = wallHalf + overX;
    const drop = rise * overX / wallHalf;
    const eaveY = -drop;
    const hypot = Math.hypot(eaveX, rise - eaveY);
    const tilt = Math.atan2(rise - eaveY, eaveX);
    const roofD = OUTER_D + overZ * 2;

    function addSlope(sign) {
      const mesh = new THREE.Mesh(new THREE.BoxGeometry(hypot, thick, roofD), mats.roof);
      mesh.rotation.z = -sign * tilt;
      mesh.position.set(
        sign * eaveX * 0.5 + sign * Math.sin(tilt) * thick * 0.5,
        (rise + eaveY) * 0.5 + Math.cos(tilt) * thick * 0.5,
        0
      );
      mesh.castShadow = true;
      mesh.receiveShadow = true;
      g.add(mesh);
    }
    addSlope(-1);
    addSlope(1);

    box(0.16, 0.1, roofD + 0.08, mats.roofDark, 0, rise + 0.05, 0, g);

    const shape = new THREE.Shape();
    shape.moveTo(-wallHalf, 0);
    shape.lineTo(wallHalf, 0);
    shape.lineTo(0, rise);
    shape.closePath();
    const gableDepth = 0.14;
    const gableGeo = new THREE.ExtrudeGeometry(shape, { depth: gableDepth, bevelEnabled: false });
    const gableMat = new THREE.MeshStandardMaterial({ color: 0xf3efe6, roughness: 0.8 });
    const gFront = new THREE.Mesh(gableGeo, gableMat);
    gFront.position.set(0, 0, OUTER_D / 2 - gableDepth);
    gFront.castShadow = true;
    gFront.receiveShadow = true;
    g.add(gFront);
    const gBack = gFront.clone();
    gBack.position.z = -OUTER_D / 2;
    g.add(gBack);

    g.userData.type = "roof";
    g.userData.height = rise + drop + 0.2;
    g.userData.hang = rise * 0.55 + 0.4;
    return g;
  }

  function resetOccupancy() {
    masonrySlots.forEach((s) => { s.filled = null; });
  }

  function clearPieceCells(piece) {
    (piece.userData.slotIds || []).forEach((id) => {
      const s = slotById[id];
      if (s && s.filled === piece) s.filled = null;
    });
    piece.userData.slotIds = [];
    piece.userData.onHouse = false;
  }

  function makeGhostMesh() {
    const mat = new THREE.MeshStandardMaterial({
      color: 0x7dff7a,
      emissive: 0x3dff2a,
      emissiveIntensity: 0,
      transparent: true,
      opacity: 0,
      depthWrite: false,
      roughness: 0.35
    });
    const m = new THREE.Mesh(new THREE.BoxGeometry(1, 1, 1), mat);
    m.castShadow = false;
    m.receiveShadow = false;
    m.visible = false;
    scene.add(m);
    return m;
  }

  function spawnPieces() {
    pieces.forEach((p) => scene.remove(p));
    pieces = [];
    resetOccupancy();
    carrying = null;
    nearest = null;

    const brickCount = NEED_BRICKS + SPARE_BRICKS;
    const cols = 7;
    const rows = 2;
    const layerSize = cols * rows;
    for (let i = 0; i < brickCount; i++) {
      const p = makeBrick();
      const col = i % cols;
      const row = Math.floor(i / cols) % rows;
      const stack = Math.floor(i / layerSize);
      p.position.set(
        -10.15 + col * (BRICK_L + 0.06),
        FOUNDATION_TOP + BRICK_H / 2 + stack * (BRICK_H + 0.03),
        -3.55 + row * (BRICK_T + 0.12)
      );
      scene.add(p);
      pieces.push(p);
    }

    for (let i = 0; i < 2; i++) {
      const p = makeWindow();
      p.position.set(-7.7 + i * 1.1, FOUNDATION_TOP + 0.22, 1.6);
      scene.add(p);
      pieces.push(p);
    }

    const door = makeDoor();
    door.position.set(7.1, FOUNDATION_TOP + door.userData.height / 2, -2.8);
    scene.add(door);
    pieces.push(door);

    const roof = makeRoof();
    roof.position.set(7.4, FOUNDATION_TOP + 0.28, 2.3);
    roof.rotation.y = 0.18;
    scene.add(roof);
    pieces.push(roof);

    ghosts.forEach((g) => scene.remove(g));
    ghosts = [];
    for (let i = 0; i < 8; i++) ghosts.push(makeGhostMesh());
  }

  function counts() {
    const onHouse = pieces.filter((p) => p.userData.onHouse);
    return {
      brick: onHouse.filter((p) => p.userData.type === "brick").length,
      window: onHouse.filter((p) => p.userData.type === "window").length,
      door: onHouse.filter((p) => p.userData.type === "door").length,
      roof: onHouse.filter((p) => p.userData.type === "roof").length
    };
  }

  function layerFill(layer) {
    return pieces.filter((p) => p.userData.onHouse && p.userData.type === "brick" && p.userData.layer === layer).length;
  }

  function layerNeed(layer) {
    return countLayerBricks(layer);
  }

  function canPlaceRoof() {
    const c = counts();
    return c.door >= 1 && c.window >= 2 &&
      layerFill(LAYERS - 2) >= layerNeed(LAYERS - 2) &&
      layerFill(LAYERS - 1) >= layerNeed(LAYERS - 1);
  }

  function updateProgress() {
    const c = counts();
    const map = {
      brick: [Math.min(c.brick, NEED_BRICKS), NEED_BRICKS],
      window: [c.window, 2],
      door: [c.door, 1],
      roof: [c.roof, 1]
    };
    Object.keys(map).forEach((key) => {
      const el = document.getElementById("count-" + key);
      el.textContent = map[key][0] + "/" + map[key][1];
      el.parentElement.classList.toggle("done", map[key][0] >= map[key][1]);
    });

    if (won) {
      hintEl.textContent = "Дом построен! Камера покажет его с крышей.";
      return;
    }
    if (!c.brick) hintEl.textContent = "Двойной клик — взять кирпич. Поднесите к контуру: зелёная рамка покажет место. Ещё двойной клик — положить.";
    else if (c.brick < 10) hintEl.textContent = "По периметру — кирпич к кирпичу. На втором ряду угол замыкается одним кирпичом: полстены и пол соседней стены.";
    else if (c.door < 1) hintEl.textContent = "Вставьте дверь по центру. В первом ряду к ней целые кирпичи, во втором — половинки по бокам.";
    else if (c.window < 2) hintEl.textContent = "Вставьте окна. Рядом с ними кладите целый кирпич вплотную, как к другому кирпичу.";
    else if (layerFill(LAYERS - 2) < layerNeed(LAYERS - 2) || layerFill(LAYERS - 1) < layerNeed(LAYERS - 1)) {
      hintEl.textContent = "Над окнами выложите ещё два сплошных ряда.";
    }
    else hintEl.textContent = "Осталась красная крыша — поставьте её сверху, и дом будет готов!";
  }

  function showToast(text) {
    toastEl.hidden = false;
    toastEl.textContent = text;
    toastTimer = 2.4;
  }

  function ensureAudio() {
    if (!audioCtx) audioCtx = new (window.AudioContext || window.webkitAudioContext)();
    if (audioCtx.state === "suspended") audioCtx.resume();
  }

  function beep(freq, dur, type, vol) {
    if (!audioCtx) return;
    const o = audioCtx.createOscillator();
    const g = audioCtx.createGain();
    o.type = type || "square";
    o.frequency.value = freq;
    g.gain.value = vol || 0.05;
    g.gain.exponentialRampToValueAtTime(0.001, audioCtx.currentTime + dur);
    o.connect(g);
    g.connect(audioCtx.destination);
    o.start();
    o.stop(audioCtx.currentTime + dur);
  }

  function highlight(piece, on) {
    piece.traverse((ch) => {
      if (ch.isMesh && ch.material && ch.material.emissive) {
        if (!ch.material.emissive) return;
        ch.material.emissive.setHex(on ? 0x336611 : 0x000000);
        ch.material.emissiveIntensity = on ? 0.4 : 0;
      }
    });
  }

  function pickupRange(piece) {
    const t = piece.userData.type;
    if (t === "roof") return 2.6;
    if (t === "door") return 1.35;
    if (t === "window") return 1.2;
    return 1.45;
  }

  function hookTouchesPiece(p) {
    grabBox.setFromObject(p);
    const expand = pickupRange(p);
    const aboveOrBeside =
      hookPos.x > grabBox.min.x - expand &&
      hookPos.x < grabBox.max.x + expand &&
      hookPos.z > grabBox.min.z - expand &&
      hookPos.z < grabBox.max.z + expand &&
      hookPos.y > grabBox.min.y - 0.6 &&
      hookPos.y < grabBox.max.y + MAGNET_Y;
    if (aboveOrBeside) return true;
    tmp.copy(p.position);
    tmp.y += p.userData.height * 0.5;
    tmp.project(camera);
    return Math.hypot(tmp.x - pointer.x, tmp.y - pointer.y) < 0.16;
  }

  function findGrabTarget() {
    let best = null;
    let bestScore = 1e9;
    for (let i = 0; i < pieces.length; i++) {
      const p = pieces[i];
      if (p === carrying || p.userData.falling) continue;
      if (won && p.userData.type === "roof") continue;
      if (!hookTouchesPiece(p)) continue;
      const xz = Math.hypot(p.position.x - hookPos.x, p.position.z - hookPos.z);
      const score = xz - p.position.y * 0.2;
      if (score < bestScore) {
        best = p;
        bestScore = score;
      }
    }
    return best;
  }

  function nearestPiece() {
    return findGrabTarget();
  }

  function pieceTouchesSnap(piece, snap) {
    if (!piece || !snap || !snap.valid) return false;
    const xz = Math.hypot(piece.position.x - snap.pos.x, piece.position.z - snap.pos.z);
    const dy = piece.position.y - snap.pos.y;
    const maxXZ = piece.userData.type === "roof" ? 1.7 : 0.72;
    return xz < maxXZ && dy < 0.85 && dy > -0.45;
  }

  function findBestSlot(piece, onlyValid, maxDist) {
    const type = piece.userData.type;
    const limit = maxDist == null ? 2.35 : maxDist;
    let best = null;
    let bestD = 1e9;
    masonrySlots.forEach((slot) => {
      if (slot.kind !== type || slot.filled) return;
      if (onlyValid && type === "brick" && !slotSupport(slot)) return;
      const xz = Math.hypot(piece.position.x - slot.pos.x, piece.position.z - slot.pos.z);
      if (xz > limit) return;
      const d = slotDist(piece, slot);
      if (d < bestD) {
        bestD = d;
        best = slot;
      }
    });
    if (!best) return null;
    const supported = type !== "brick" || slotSupport(best);
    return {
      pos: best.pos.clone(),
      rot: best.rot,
      valid: !best.filled && supported,
      slot: best,
      layer: best.layer,
      dist: bestD
    };
  }

  function findSnap(piece) {
    const type = piece.userData.type;
    const x = piece.position.x;
    const z = piece.position.z;
    if (type === "roof") {
      const dist = Math.hypot(x, z);
      if (dist < 4.2) {
        return {
          pos: new THREE.Vector3(0, FOUNDATION_TOP + LAYERS * BRICK_H, 0),
          rot: 0,
          valid: canPlaceRoof(),
          roof: true
        };
      }
      return null;
    }
    return findBestSlot(piece, false, 2.35);
  }

  function nearbySlots(piece, limit) {
    const type = piece.userData.type;
    if (type === "brick") return [];
    if (type === "roof") {
      const snap = findSnap(piece);
      return snap ? [{ slot: { pos: snap.pos, rot: 0, len: OUTER_W, kind: "roof" }, dist: Math.hypot(piece.position.x, piece.position.z), valid: snap.valid, roof: true }] : [];
    }
    const list = [];
    masonrySlots.forEach((slot) => {
      if (slot.kind !== type || slot.filled) return;
      const dist = Math.hypot(piece.position.x - slot.pos.x, piece.position.z - slot.pos.z);
      if (dist > 2.6) return;
      const valid = type !== "brick" || slotSupport(slot);
      if (!valid) return;
      list.push({ slot, dist, valid: true });
    });
    list.sort((a, b) => a.dist - b.dist);
    return list.slice(0, limit || 6);
  }

  function updatePlacementGlow(piece) {
    ghosts.forEach((g) => { g.visible = false; });
    if (!piece) return;
    if (piece.userData.type === "brick") {
      const pose = computeBrickPlacement(piece, 2.8);
      if (!pose) return;
      const pulse = 0.86 + Math.sin(clock.elapsedTime * 5) * 0.14;
      const show = pose.corner && pose.arms ? pose.arms : [{ x: pose.x, z: pose.z, rot: pose.rot, len: pose.len }];
      show.forEach((arm, i) => {
        const g = ghosts[i];
        if (!g) return;
        g.visible = true;
        g.position.set(arm.x, pose.y, arm.z);
        g.rotation.set(0, arm.rot, 0);
        g.scale.set(arm.len, BRICK_H, BRICK_T);
        g.material.opacity = 0.55 * pulse;
        g.material.emissiveIntensity = 3.2 * pulse;
        g.material.color.set(0x7dff7a);
        g.material.emissive.set(0x3dff2a);
      });
      return;
    }
    const near = nearbySlots(piece, 6);
    near.forEach((item, i) => {
      const g = ghosts[i];
      if (!g) return;
      const slot = item.slot;
      const glow = Math.pow(THREE.MathUtils.clamp(1 - (item.dist - 0.2) / 2.0, 0, 1), 1.35);
      if (glow < 0.06) return;
      g.visible = true;
      if (item.roof) {
        g.position.set(slot.pos.x, slot.pos.y + 0.72, slot.pos.z);
        g.rotation.set(0, 0, 0);
        g.scale.set(OUTER_W + 0.7, 1.45, OUTER_D + 0.55);
      } else {
        g.position.copy(slot.pos);
        g.rotation.set(0, slot.rot || 0, 0);
        const h = piece.userData.type === "door" ? BRICK_H * 2 : BRICK_H;
        g.scale.set(slot.len + 0.04, h + 0.05, BRICK_T + 0.06);
      }
      const boost = i === 0 ? 1.3 : 0.7;
      const pulse = 0.88 + Math.sin(clock.elapsedTime * 7) * 0.12 * glow;
      g.material.opacity = (0.1 + 0.78 * glow) * pulse * (i === 0 ? 1 : 0.75);
      g.material.emissiveIntensity = (0.25 + 3.4 * glow) * pulse * boost;
      g.material.color.set(item.valid ? 0x7dff7a : 0xff6b6b);
      g.material.emissive.set(item.valid ? 0x3dff2a : 0xff3333);
    });
  }

  function placeOnSlot(piece, slot) {
    piece.position.copy(slot.pos);
    piece.rotation.set(0, slot.rot, 0);
    if (piece.userData.type === "brick") setBrickLength(piece, slot.len);
    piece.userData.onHouse = true;
    piece.userData.layer = slot.layer;
    piece.userData.slotIds = [slot.id];
    slot.filled = piece;
  }

  function grabPiece(target) {
    carrying = target;
    clearPieceCells(target);
    target.userData.onHouse = false;
    target.userData.a = null;
    target.userData.b = null;
    target.userData.falling = false;
    if (target.userData.type === "brick") {
      restoreBrickShape(target);
      setBrickLength(target, BRICK_L);
    }
    grabFrom.set(target.position.x, target.position.z);
    pickupLock = 0.2;
    canAutoPlace = false;
    stickyWall = null;
    document.body.classList.add("carrying");
    carrying.position.set(hookPos.x, hookPos.y - carrying.userData.hang, hookPos.z);
    beep(420, 0.08, "square", 0.04);
    updateGrabButton();
    updateProgress();
  }

  function grabOrDrop() {
    if (!playing || won) return;
    if (carrying) {
      dropCarrying(true);
      return;
    }
    const target = findGrabTarget();
    if (!target) {
      showToast("Подведите крюк ближе к детали и сделайте двойной клик.");
      return;
    }
    grabPiece(target);
  }

  function finishDrop() {
    carrying = null;
    document.body.classList.remove("carrying");
    canAutoPlace = false;
    stickyWall = null;
    updateGrabButton();
    updateProgress();
  }

  function dropCarrying(force) {
    if (!carrying) return;
    const type = carrying.userData.type;

    if (type === "brick") {
      const pose = computeBrickPlacement(carrying, 2.8);
      if (pose) {
        commitBrickPlacement(carrying, pose);
        pickupLock = 0.5;
        beep(180, 0.09, "triangle", 0.05);
        finishDrop();
        return;
      }
      if (nearHouse(carrying.position.x, carrying.position.z)) {
        if (force) {
          showToast("Поднесите кирпич к зелёной рамке на контуре.");
          beep(140, 0.1, "sawtooth", 0.04);
        }
        return;
      }
      if (!force) return;
      restoreBrickShape(carrying);
      setBrickLength(carrying, BRICK_L);
      carrying.position.set(hookPos.x, 0.14 + carrying.userData.height / 2, hookPos.z);
      carrying.rotation.set(0, 0, 0);
      carrying.userData.onHouse = false;
      pickupLock = 0.2;
      beep(160, 0.08, "square", 0.03);
      finishDrop();
      return;
    }

    const snap = type === "roof"
      ? findSnap(carrying)
      : findBestSlot(carrying, true, 2.45) || findSnap(carrying);

    if (snap && snap.valid) {
      if (snap.roof) {
        carrying.position.copy(snap.pos);
        carrying.rotation.set(0, 0, 0);
        carrying.userData.onHouse = true;
        pickupLock = 0.4;
        beep(520, 0.12, "triangle", 0.05);
        finishDrop();
        finishWin();
        updateProgress();
        return;
      }
      placeOnSlot(carrying, snap.slot);
      pickupLock = 0.35;
      beep(180, 0.09, "triangle", 0.05);
      finishDrop();
      return;
    }

    if (!force) {
      if (snap && snap.roof) {
        showToast("Сначала стены, дверь и оба окна — крыша рано.");
        beep(140, 0.12, "sawtooth", 0.04);
        return;
      }
      if (snap && !snap.valid) {
        showToast("Сначала опустите деталь ближе к проёму.");
        beep(140, 0.1, "sawtooth", 0.04);
      }
      return;
    }

    const onPad = nearHouse(hookPos.x, hookPos.z);
    const groundY = (onPad ? FOUNDATION_TOP : 0.14) + carrying.userData.height / 2;
    carrying.position.set(hookPos.x, groundY, hookPos.z);
    carrying.userData.onHouse = false;
    pickupLock = 0.2;
    beep(160, 0.08, "square", 0.03);
    finishDrop();
  }

  function startFall(piece, from) {
    piece.position.copy(from);
    piece.userData.falling = true;
    piece.userData.vel = new THREE.Vector3((Math.random() - 0.5) * 1.4, 0.4, (Math.random() - 0.5) * 1.4);
    piece.userData.onHouse = false;
    if (piece.userData.type === "brick") {
      restoreBrickShape(piece);
      setBrickLength(piece, BRICK_L);
    }
  }

  function updateGrabButton() {
    grabBtn.textContent = carrying ? "Отпустить" : "Взять";
    grabBtn.classList.toggle("carrying", !!carrying);
  }

  function syncSlider() {
    const t = (hookTarget.y - 0.7) / (10.2 - 0.7);
    heightSlider.value = String(Math.round(THREE.MathUtils.clamp(t, 0, 1) * 92 + 8));
  }

  function sliderToY() {
    const t = (Number(heightSlider.value) - 8) / 92;
    hookTarget.y = THREE.MathUtils.lerp(0.7, 10.2, t);
    projectPointer();
  }

  function clampReach() {
    const dx = hookTarget.x - CRANE.x;
    const dz = hookTarget.z - CRANE.z;
    const dist = Math.hypot(dx, dz);
    if (dist > CRANE.maxReach) {
      hookTarget.x = CRANE.x + (dx / dist) * CRANE.maxReach;
      hookTarget.z = CRANE.z + (dz / dist) * CRANE.maxReach;
    } else if (dist < CRANE.minReach && dist > 0.001) {
      hookTarget.x = CRANE.x + (dx / dist) * CRANE.minReach;
      hookTarget.z = CRANE.z + (dz / dist) * CRANE.minReach;
    }
    hookTarget.x = THREE.MathUtils.clamp(hookTarget.x, -11, 12);
    hookTarget.z = THREE.MathUtils.clamp(hookTarget.z, -10, 12);
    hookTarget.y = THREE.MathUtils.clamp(hookTarget.y, 0.7, 10.2);
  }

  function projectPointer() {
    hookPlane.setFromNormalAndCoplanarPoint(up, tmp.set(0, hookTarget.y, 0));
    raycaster.setFromCamera(pointer, camera);
    if (raycaster.ray.intersectPlane(hookPlane, movePoint)) {
      hookTarget.x = movePoint.x;
      hookTarget.z = movePoint.z;
      clampReach();
    }
  }

  function updatePointer(event) {
    const rect = canvas.getBoundingClientRect();
    const cx = event.clientX ?? (event.touches && event.touches[0].clientX);
    const cy = event.clientY ?? (event.touches && event.touches[0].clientY);
    if (cx == null || cy == null) return;
    pointer.x = ((cx - rect.left) / rect.width) * 2 - 1;
    pointer.y = -((cy - rect.top) / rect.height) * 2 + 1;
    pointerOnCanvas = true;
    projectPointer();
  }

  function finishWin() {
    won = true;
    playing = true;
    winTime = 0;
    winCamFrom.copy(camera.position);
    winOverlay.hidden = true;
    grabBtn.hidden = true;
    heightPanel.hidden = true;
    if (reticle) reticle.visible = false;
    document.body.classList.remove("carrying");
    spawnConfetti();
    beep(392, 0.12, "triangle", 0.05);
    setTimeout(() => beep(523, 0.14, "triangle", 0.05), 120);
    setTimeout(() => beep(659, 0.28, "triangle", 0.06), 240);
  }

  function spawnConfetti() {
    confetti.forEach((c) => scene.remove(c));
    confetti = [];
    const colors = [0xe85d04, 0xd32f2f, 0xffeb3b, 0xffffff, 0x4caf50];
    for (let i = 0; i < 28; i++) {
      const m = new THREE.Mesh(
        new THREE.BoxGeometry(0.12, 0.08, 0.02),
        new THREE.MeshStandardMaterial({ color: colors[i % colors.length] })
      );
      m.position.set((Math.random() - 0.5) * 5, 5.2 + Math.random() * 2.4, (Math.random() - 0.5) * 4.2);
      m.userData.vel = new THREE.Vector3((Math.random() - 0.5) * 1.5, Math.random() * 0.5, (Math.random() - 0.5) * 1.5);
      scene.add(m);
      confetti.push(m);
    }
  }

  function startGame(resetPieces) {
    ensureAudio();
    playing = true;
    won = false;
    winTime = 0;
    winOverlay.hidden = true;
    startOverlay.hidden = true;
    hud.hidden = false;
    heightPanel.hidden = false;
    grabBtn.hidden = false;
    document.body.classList.add("playing");
    document.body.classList.remove("carrying");
    if (reticle) reticle.visible = true;
    confetti.forEach((c) => scene.remove(c));
    confetti = [];
    camera.position.set(16.8, 11.4, 6.4);
    camera.lookAt(-0.4, 1.3, 0.1);
    if (resetPieces !== false) spawnPieces();
    hookTarget.set(0, 2.8, 1.4);
    hookPos.copy(hookTarget);
    pickupLock = 0;
    canAutoPlace = false;
    syncSlider();
    updateGrabButton();
    updateProgress();
  }

  function bindInput() {
    window.addEventListener("resize", () => {
      camera.aspect = window.innerWidth / window.innerHeight;
      camera.updateProjectionMatrix();
      renderer.setSize(window.innerWidth, window.innerHeight);
    });

    canvas.addEventListener("pointermove", (e) => {
      if (!playing) return;
      updatePointer(e);
    });
    window.addEventListener("pointermove", (e) => {
      if (!playing || won) return;
      if (e.target.closest && e.target.closest(".height-panel, .overlay, .primary-btn")) return;
      updatePointer(e);
    });

    canvas.addEventListener("pointerdown", (e) => {
      if (!playing) return;
      canvas.setPointerCapture(e.pointerId);
      dragStart = { x: e.clientX, y: e.clientY, t: performance.now() };
      updatePointer(e);
    });

    let lastTap = 0;
    canvas.addEventListener("dblclick", (e) => {
      e.preventDefault();
      grabOrDrop();
    });
    canvas.addEventListener("pointerup", (e) => {
      dragStart = null;
      if (!playing || won) return;
      if (e.pointerType === "mouse") return;
      const now = performance.now();
      if (now - lastTap < 400) {
        lastTap = 0;
        grabOrDrop();
      } else {
        lastTap = now;
      }
    });

    canvas.addEventListener("wheel", (e) => {
      if (!playing) return;
      e.preventDefault();
      hookTarget.y -= e.deltaY * 0.008;
      clampReach();
      syncSlider();
      projectPointer();
    }, { passive: false });

    heightSlider.addEventListener("input", sliderToY);
    const hold = (dir) => (e) => {
      e.preventDefault();
      heightHold = dir;
    };
    const stopHold = () => { heightHold = 0; };
    document.getElementById("btn-up").addEventListener("pointerdown", hold(1));
    document.getElementById("btn-down").addEventListener("pointerdown", hold(-1));
    window.addEventListener("pointerup", stopHold);
    window.addEventListener("pointercancel", stopHold);

    grabBtn.addEventListener("click", (e) => {
      e.stopPropagation();
      grabOrDrop();
    });

    window.addEventListener("keydown", (e) => {
      if (!playing) return;
      if (e.code === "Space") {
        e.preventDefault();
        grabOrDrop();
      }
      if (e.code === "KeyQ" || e.code === "ArrowUp") hookTarget.y += 0.35;
      if (e.code === "KeyE" || e.code === "ArrowDown") hookTarget.y -= 0.35;
      clampReach();
      syncSlider();
      projectPointer();
    });

    document.getElementById("start-btn").addEventListener("click", () => startGame(true));
    document.getElementById("again-btn").addEventListener("click", () => startGame(true));
  }

  function tryAutoStick() {
    if (!playing || won || pickupLock > 0 || !carrying) return;
    if (Math.hypot(carrying.position.x - grabFrom.x, carrying.position.z - grabFrom.y) > 0.85) {
      canAutoPlace = true;
    }
    if (!canAutoPlace) return;
    if (carrying.userData.type === "brick") return;
    const snap = carrying.userData.type === "roof" ? findSnap(carrying) : findBestSlot(carrying, true, 2.2);
    if (pieceTouchesSnap(carrying, snap)) dropCarrying(false);
  }

  function updateCrane(dt) {
    if (pickupLock > 0) pickupLock -= dt;
    if (heightHold) {
      hookTarget.y += heightHold * 4.2 * dt;
      clampReach();
      syncSlider();
      projectPointer();
    }

    hookPrev.copy(hookPos);
    hookPos.x = hookTarget.x;
    hookPos.z = hookTarget.z;
    hookPos.y += (hookTarget.y - hookPos.y) * Math.min(1, dt * 16);

    const dx = hookPos.x - CRANE.x;
    const dz = hookPos.z - CRANE.z;
    slewing.getWorldPosition(tmp2);
    slewing.lookAt(hookPos.x, tmp2.y, hookPos.z);
    const dist = Math.hypot(dx, dz);
    trolley.position.z = -THREE.MathUtils.clamp(dist, CRANE.minReach, CRANE.maxReach);

    trolley.getWorldPosition(tmp);
    tmp.y -= 0.08;
    tmp2.set(hookPos.x, hookPos.y + 0.16, hookPos.z);
    const cableLen = Math.max(0.2, tmp.distanceTo(tmp2));
    cable.position.copy(tmp).add(tmp2).multiplyScalar(0.5);
    cable.scale.set(1, cableLen, 1);
    tmp2.sub(tmp);
    if (tmp2.lengthSq() > 0.0001) {
      tmp2.normalize();
      cable.quaternion.setFromUnitVectors(up, tmp2);
    }

    hook.position.set(hookPos.x, hookPos.y, hookPos.z);
    hook.rotation.set(0, 0, 0);
    magnet.material.emissive.setHex(carrying || nearest ? 0x335500 : 0x000000);
    magnet.material.emissiveIntensity = carrying || nearest ? 0.45 : 0;

    reticle.position.set(hookPos.x, hookPos.y - 0.04, hookPos.z);
    reticle.material.color.set(carrying ? 0x4caf50 : nearest ? 0xffeb3b : 0xff7a00);

    if (carrying) {
      carrying.position.set(hookPos.x, hookPos.y - carrying.userData.hang, hookPos.z);
      let rot = null;
      if (carrying.userData.type === "brick") {
        const pose = computeBrickPlacement(carrying, 2.8);
        if (pose) rot = pose.rot;
      } else {
        const snap = findSnap(carrying);
        if (snap) rot = snap.rot || 0;
      }
      if (rot != null) {
        carrying.rotation.set(0, rot, 0);
      }
      updatePlacementGlow(carrying);
    } else {
      updatePlacementGlow(null);
    }

    tryAutoStick();
  }

  function updatePieces(dt) {
    pieces.forEach((p) => {
      if (!p.userData.falling) return;
      p.userData.vel.y -= 12 * dt;
      p.position.addScaledVector(p.userData.vel, dt);
      p.rotation.z += dt * 1.2;
      const floor = FOUNDATION_TOP + p.userData.height / 2;
      if (p.position.y <= floor) {
        p.position.y = floor;
        p.userData.falling = false;
        p.rotation.z = 0;
      }
    });
  }

  function tick() {
    requestAnimationFrame(tick);
    const dt = Math.min(0.033, clock.getDelta());
    clouds.forEach((c) => {
      c.position.x += c.userData.speed * dt;
      if (c.position.x > 30) c.position.x = -30;
    });
    trees.forEach((t, i) => {
      t.rotation.z = Math.sin(clock.elapsedTime * 0.6 + i) * 0.015;
    });

    if (playing) {
      if (!won) {
        if (nearest && nearest !== carrying) highlight(nearest, false);
        nearest = carrying ? null : nearestPiece();
        if (nearest) highlight(nearest, true);
        updateCrane(dt);
        updatePieces(dt);
      }

      if (toastTimer > 0) {
        toastTimer -= dt;
        if (toastTimer <= 0) toastEl.hidden = true;
      }

      if (won) {
        winTime += dt;
        const ang = 1.05 + Math.max(0, winTime - 1.15) * 0.32;
        const tx = Math.sin(ang) * 12.6;
        const tz = Math.cos(ang) * 12.2;
        const ty = 6.5;
        const blend = Math.min(1, winTime / 1.35);
        const smooth = blend * blend * (3 - 2 * blend);
        camera.position.set(
          winCamFrom.x + (tx - winCamFrom.x) * smooth,
          winCamFrom.y + (ty - winCamFrom.y) * smooth,
          winCamFrom.z + (tz - winCamFrom.z) * smooth
        );
        camera.lookAt(0, 2.15, 0);
        if (winTime > 3.4 && winOverlay.hidden) winOverlay.hidden = false;
      }

      confetti.forEach((m) => {
        m.userData.vel.y -= 6 * dt;
        m.position.addScaledVector(m.userData.vel, dt);
        m.rotation.x += dt * 4;
        m.rotation.z += dt * 3;
      });
    }

    renderer.render(scene, camera);
  }

  function init() {
    buildMasonry();
    initMaterials();
    createRenderer();
    createScene();
    createWorld();
    spawnPieces();
    bindInput();
    hookTarget.set(0, 2.8, 1.4);
    hookPos.copy(hookTarget);
    updateProgress();
    if (location.hash === "#play" || /(?:\?|&)play=1(?:&|$)/.test(location.search)) startGame(true);
    tick();
  }

  init();
})();
