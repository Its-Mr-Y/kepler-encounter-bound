# Fresh adversarial reviews

The review used 36 fresh FreeHand sessions, all recorded as GPT-6.3-Astra at low effort. Every session produced a response and exited with status 0. The 36 session identifiers were checked for uniqueness against one another and against the 500 in the earlier search. Runs were queued at up to three at a time. The published records use numbered reviews in place of local session identifiers. SHA-256 hashes cover the UTF-8 prompt and answer strings exactly as decoded from JSON.

[Prompts and full answers](reviews.json) · [Review numbers and content digests](sessions.csv) · [Literature comparison](PriorWork.md)

| Sessions | Assignment |
|---|---|
| 001–012 | Attempted disproof, perturbations, exact circle cases, off-center timing, numerical interpretation and alternative approaches |
| 013–018 | Prior-art suggestions from the model's existing knowledge |
| 019–026 | Challenges to the new differential inequality, its constants and its application at unequal times |
| 027–032 | Review of the mathematical scope, orbital invariants, normalization, witness and strict cap |
| 033–036 | Comparison of the target statement with specific descriptions of earlier results |

The sessions were given targeted mathematical descriptions. They did not run Lean or browse the literature, and their outputs can contain errors. The same underlying model served all roles. These are additional attempts to find mistakes and possible references. They do not establish priority or amount to human peer review.

## Issues raised and disposition

* **An unsafe rounding.** Sessions 005 and 032 highlighted the difference between the short decimal name and a valid upper cutoff. The final theorem includes the existence of a counterexample to exactly 539.346 km even with strict axes.
* **A failed shortcut.** Session 009 shifted the time of periapsis. This defeats a proposed pointwise comparison of curvature about the sample midpoint. The checked proof centers at the true minimum and combines the two time directions.
* **The radial correction.** Sessions 009, 010, 019 and 020 explored a positive correction term in the separation equation and the benefit of reflecting the radial equations. The checked proof retains and bounds this term.
* **Unequal endpoint times.** Sessions 021–023 challenged the change of dependent variable. The proof bounds the weighted error on one side and the sum of the two weighted errors. It does not require a lower bound on each error separately.
* **Minimum versus threshold.** Session 030 distinguished a pass at most as far away as the threshold from an exact minimum equal to it. The upper bound holds for every pass inside the threshold. The explicit maximizing pair realizes equality at the minimum.
* **Strict cap.** Session 031 noted that a least upper bound alone leaves open whether the limit is attained. The checked proof rules this out through a strict loss estimate, independently of the reviewer's suggested monotonicity argument.

The diagnostic that matters most for formal correctness is the [axiom report](replay.log) for the actual final statement. For scope, inspect the trajectory definition and the definition of the sample set in [the source](Encounter539.lean).
