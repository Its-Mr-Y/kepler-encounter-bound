# A sharp two-sample bound for Kepler encounters

**0RB1T research note 02** · Yanni Roguski · 28 December 2026 · AI-assisted preprint

[Try the interactive simulation](https://its-mr-y.github.io/kepler-encounter-bound/) · [Read the paper](paper/encounter.pdf) · [Inspect the Lean proof](verification/Encounter539.lean#L2183) · [Read the reviews](verification/Reviews.md) · [Sources](SOURCES.md)

Two satellites pass within 1.5 km between observations spaced a minute apart. How far apart could they look **at both observations**?

In a specified two-body model, the sharp limit $G$ on the smaller of those two readings satisfies

$$539.346101650 < G < 539.346101651 \quad\text{km}.$$

The three-decimal shorthand **539.346 km rounds down**. A pair can exceed it at both observations. [Open that example](https://its-mr-y.github.io/kepler-encounter-bound/?axis=8999.9999&miss=1.5&phase=0.5&gap=60&t=0&view=orbit) and jump to closest approach.

| Axis condition on each body | Conclusion |
| --- | --- |
| At most 9,000 km | The limit is a maximum. Two periapsis passages with opposite transverse velocities attain it. |
| Strictly below 9,000 km | The same limit is a supremum. Every pair falls short and values arbitrarily close to it occur. |

## What was proved

Both bodies move independently about a fixed center, with $\mu=398600.4418$ km³/s² and periapsis radius at least $R=6371$ km. Orbital planes and phases can vary freely. The theorem allows an encounter anywhere in a complete sample interval. The one-micrometre interval above describes exact arithmetic on model inputs. It says nothing about measurement accuracy.

More generally, measure distance in units of $R$ and time in units of $\sqrt{R^3/\mu}$. Let the semimajor-axis cap be $1\le A\le 3/2$, the spacing $2h$ with $0<h\le0.04$, and the encounter threshold $0\le m\le0.01$. With $\alpha=1/A$, define $E$ by $E-(1-\alpha)\sin E=\alpha^{3/2}h$. The greatest possible smaller endpoint distance is

$$\sqrt{m^2\left(\frac{\cos E-(1-\alpha)}{\alpha}\right)^2 + 4\frac{2-\alpha}{\alpha}\sin^2 E}.$$

For the strict-cap supremum assume $A>1$. The proof compares the squared separation in both directions from the true minimum. [Read the proof guide](verification/Proof.md) or follow sections 3–7 of the paper.

The model permits contact with a spherical surface and excludes atmospheric forces, perturbations, finite object sizes, uncertain ephemerides and numerical error. The motivating [0RB1T scan](https://github.com/Its-Mr-Y/0RB1T/blob/3bc821d79e800d86f37b2a9b63353f470ea85b52/src/sim/emergent.odin#L447-L523) has additional filters and lacks the required periapsis check. The result cannot certify the game or a flight-safety system.

## Reproduce the work

**Lean** — See the [setup and declaration map](verification/README.md), [run record](verification/Verification.txt), [compiler output](verification/replay.log) and [dependency lock](verification/lake-manifest.json). From `verification/` using elan and Git with dependency access, run

```sh
lake exe cache get
lake build Encounter539
lake env lean Encounter539.lean
lake env leanchecker Encounter539
```

The source was compiled against the pinned Mathlib build. A separate module replay passed. The final declaration `Encounter.Earth.result` reports only `propext`, `Classical.choice` and `Quot.sound`.

**Simulation** — Open `index.html` locally in a modern browser. No build, external data, backend or third-party scripts are needed. [The solver](model.js) evaluates the example family directly using Newton's method. [The display](app.js) projects 3D coordinates, plots simultaneous separation and exports CSV. The cap stays fixed at 9,000 km when you change the example axis. Distances and velocities on screen are floating-point approximations.

**Tests** — From the repository root use `node tests/model.cjs` for a bisection cross-check, dynamics, symmetry, timing, domain, rounding and CSV tests. Run `python tests/records.py` with Python 3 for file and review integrity. Optionally run `node tests/browser.cjs` with Playwright and its Chromium browser installed. Pass a site URL as the last argument to check a deployment.

**Paper** — The typesetting source is [encounter.tex](paper/encounter.tex). Both vector figures are included. To regenerate them, install Python 3 and ReportLab and run `python paper/figures.py`. Use `tectonic paper/encounter.tex` to rebuild the PDF. Figure coordinates use a separate bisection implementation. Font and toolchain versions can affect the resulting PDF bytes.

## Research status and credit

AI assisted with mathematical development, formalization, review, software and writing. The [36 targeted FreeHand sessions](verification/reviews.json) used the same underlying model in separate contexts. Their [assignments, findings and limitations](verification/Reviews.md) are public. A [limited literature comparison](verification/PriorWork.md) identified related screening methods. Human peer review and historical priority remain open. References to equivalent earlier results and corrections are welcome through [Issues](https://github.com/Its-Mr-Y/kepler-encounter-bound/issues).

**Suggested citation** — Yanni Roguski (2026). *A sharp two-sample bound for Kepler encounters*. 0RB1T Research Note 02, preprint, version 1.0.1. [Paper, software and formal proof](https://github.com/Its-Mr-Y/kepler-encounter-bound/releases/tag/v1.0.1).

[Research note 01 · Five stationary pairs](https://github.com/Its-Mr-Y/five-stationary-pairs) addresses a separate geometric problem.
