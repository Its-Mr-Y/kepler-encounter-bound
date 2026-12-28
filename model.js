/* Exact Kepler parameterization, evaluated in binary64. No time-stepping. */
const Encounter = (() => {
  "use strict";
  const R = 6371, mu = 398600.4418, cap = 9000;
  const unit = Math.sqrt(R ** 3 / mu);
  const initial = Object.freeze({gap: 60, miss: 1.5, axis: cap, phase: 0.5});
  const cases = Object.freeze({
    optimum: initial,
    rounding: {...initial, axis: 8999.9999},
    shifted: {...initial, phase: 0.3},
    circle: {...initial, axis: R}
  });
  function orbit(axis, miss) {
    if (!(axis >= R && axis <= cap && miss >= 0 && miss <= 0.01 * R))
      throw new RangeError('Outside the stated family');
    const e = 1 - R / axis, n = Math.sqrt(mu / axis ** 3);
    const d = miss / (2 * R), c = Math.sqrt(1 - d * d);
    const b = Math.sqrt(R * (2 * axis - R));
    return function at(seconds) {
      const M = n * seconds;
      let E = M;
      for (let i = 0; i < 10; i++) {
        const correction = (E - e * Math.sin(E) - M) / (1 - e * Math.cos(E));
        E -= correction;
        if (Math.abs(correction) < 2e-16) break;
      }
      const X = axis * (Math.cos(E) - e), Y = b * Math.sin(E);
      const posA = [c * X, Y, d * X], posB = [c * X, -Y, -d * X];
      const rate = n / (1 - e * Math.cos(E));
      const V = -axis * Math.sin(E) * rate, W = b * Math.cos(E) * rate;
      return {E, X, Y, posA, posB, velA:[c * V, W, d * V], velB:[c * V, -W, -d * V],
              range: 2 * Math.hypot(Y, d * X), radius: Math.hypot(X, Y),
              relativeSpeed: 2 * Math.hypot(W, d * V)};
    };
  }
  function experiment({axis, miss, phase, gap}) {
    if (!(gap > 0 && gap / (2 * unit) <= 0.04 && phase >= 0 && phase <= 1))
      throw new RangeError('Time outside the theorem');
    const closest = phase * gap, sample = orbit(axis, miss);
    const at = t => sample(t - closest);
    const first = at(0).range, last = at(gap).range;
    const bound = orbit(cap, miss)(gap / 2).range;
    return {gap, phase, axis, miss, at, first, last, closest, bound, smaller: Math.min(first,last)};
  }
  function csv(data) {
    const out = ['time_s,A_x_km,A_y_km,A_z_km,B_x_km,B_y_km,B_z_km,separation_km,relative_speed_km_s,axis_km,miss_km,cap_km,bound_km'];
    const times = new Set(Array.from({length: 201}, (_,i) => data.gap * i / 200));
    times.add(data.closest);
    for (const t of [...times].sort((a,b) => a-b)) {
      const r = data.at(t);
      out.push([t,...r.posA,...r.posB,r.range,r.relativeSpeed,data.axis,data.miss,cap,data.bound].join(','));
    }
    return out.join('\r\n') + '\r\n';
  }
  return {R, mu, cap, unit, initial, cases, orbit, experiment, csv};
})();
if (typeof module !== 'undefined') module.exports = Encounter;
