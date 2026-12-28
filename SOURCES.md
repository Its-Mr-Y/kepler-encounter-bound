# Sources and provenance

## Starting point

* [0RB1T snapshot 3bc821d](https://github.com/Its-Mr-Y/0RB1T/commit/3bc821d79e800d86f37b2a9b63353f470ea85b52). The [conjunction scan](https://github.com/Its-Mr-Y/0RB1T/blob/3bc821d79e800d86f37b2a9b63353f470ea85b52/src/sim/emergent.odin#L447-L523) supplies the strict 9,000 km semimajor-axis cap, 60 s sampling, 450 km rejection and 1.5 km encounter criterion. The [solar system configuration](https://github.com/Its-Mr-Y/0RB1T/blob/3bc821d79e800d86f37b2a9b63353f470ea85b52/src/sim/solar_system.odin#L96-L98) supplies the Earth model constants. Using the configured radius as a periapsis floor is an added mathematical assumption. No game files or external trajectory data are needed to run this example.

## Prior literature

* D. Escobar Antón, A. Pérez Cambriles, F. M. Martínez Fadrique and A. Águeda Maté (2009), [*closeap: GMV’s solution for collision risk assessment*](https://conference.sdo.esoc.esa.int/proceedings/sdc5/paper/22/SDC5-paper22.pdf#page=4), Fifth European Conference on Space Debris, p. 4. Screening with speed and acceleration limits.
* S. Singh (2019), [*A new tool for conjunction analysis of ISRO’s operational satellites: Close Approach Prediction Software: CLAPS*](https://www.hou.usra.edu/meetings/orbitaldebris2019/orbital2019paper/pdf/6158.pdf#page=3), First International Orbital Debris Conference, 6158, sections 2.2–2.3. Comparison with escape-speed filtering and local refinement.
* NASA/JPL Solar System Dynamics, [*Approximate Positions of the Planets*](https://ssd.jpl.nasa.gov/planets/approx_pos.html). Background on Kepler’s equation and orbital-plane coordinates. The paper and simulator use radians and ideal fixed elements.
* [Full comparison, links and search limits](verification/PriorWork.md) covers Hoots, Crawford and Roehrich, the Smart Sieve literature, conjunction parameter studies, recent occupancy and path-distance filters, geometric orbit distance and Lambert's theorem. It distinguishes inspected material from citations and abstracts. The original 2002 Smart Sieve paper and the 1984 Hoots paper were not checked in full. Third-party publications are linked at their sources.

## Proof, implementation and records

* [Lean source](verification/Encounter539.lean), [mathematical guide](verification/Proof.md), [verification record](verification/Verification.txt), [transcript](verification/replay.log) and [published checksums](verification/SHA256SUMS).
* [Lean 4.37.1](https://github.com/leanprover/lean4/tree/6be762c4573d467cf3159beda61a8e74cc269a36), [LeanChecker](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/LeanChecker.lean), [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and [complete Lake manifest](verification/lake-manifest.json).
* [Review summary](verification/Reviews.md), [all 36 prompts and responses](verification/reviews.json) and [digests](verification/sessions.csv). Review outputs can contain incorrect claims or unverified references. They document attempts to challenge the mathematics and identify leads. The formal proof takes no premises from them.
* [Paper source](paper/encounter.tex), [original figure generator](paper/figures.py), [pass figure](paper/pass.pdf) and [timing figure](paper/timing.pdf). Typeset with [Tectonic](https://tectonic-typesetting.github.io/) using [ReportLab](https://www.reportlab.com/) for vector graphics.
* [Simulation markup](index.html), [styles](style.css), [Kepler solver](model.js), [visualization and controls](app.js), [numerical](tests/model.cjs), [record](tests/records.py) and [browser](tests/browser.cjs) checks. All graphics are drawn from code. Only the optional browser test uses [Playwright](https://playwright.dev/).

This release collects the artifacts for the encounter theorem. The earlier exploratory game search covered unrelated hypotheses. Its outputs do not supply proof steps or external evidence of priority.
