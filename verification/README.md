# A sharp two-sample bound for Kepler encounters

**Lean 4.37.1 verification record • 0RB1T**

Two satellites pass within 1.5 km during a 60-second interval. How far apart can they look **at both ends** of that interval? Under the model below, the exact limiting value $G$ satisfies

$$539.346101650 < G < 539.346101651 \quad \mathrm{km}.$$

This encloses the answer within one micrometre in the mathematical model. The precision expresses how tightly the formula was evaluated, with no claim about the physical accuracy of those inputs.

| Assumption about the semimajor axis of each orbit | Conclusion for the smaller endpoint distance |
|---|---|
| At most 9000 km | Maximum $G$. A pair of orbits attains it. |
| Strictly below 9000 km | Supremum $G$. Every pair falls short and values arbitrarily close to $G$ occur. |

**Rounding matters.** A threshold of exactly 539.346 km is about 10.17 cm too small. Even under the strict cap, Lean proves that some allowed pair passes within 1.5 km although both samples exceed 539.346 km. If working in whole metres, the next value up is 539.347 km. This observation applies only to the stated mathematical screening problem.

## Verification

* [The standalone Lean source](Encounter539.lean) contains the full proof. The most direct statement is `Encounter.Earth.result` near line 2183. [The Lean transcript](replay.log) includes the statement and its axiom report.
* [Proof guide](Proof.md) explains the comparison argument and the attaining example. [Prior work](PriorWork.md) records the scope of the literature search. [Review notes](Reviews.md) link the 36 FreeHand sessions, including their limitations.
* The [verification record](Verification.txt) identifies the exact source hash. The source compiled from scratch against the pinned Mathlib dependencies. A separate `leanchecker Encounter539` replay of the compiled module exited successfully. The final result depends on `propext`, `Classical.choice` and `Quot.sound`. No placeholders, project-specific axioms or native decision shortcuts are used.
* The proof is self-contained in one source file apart from imported Mathlib modules. The [checksum file](SHA256SUMS) covers the source, configuration and accompanying records.

## Scope of the theorem

The bodies follow independent, three-dimensional elliptic Kepler motions around a common fixed point with $\mu=398600.4418$ km³/s². Both have periapsis radius at least $R=6371$ km. The initial phases, planes, eccentricities and senses of travel are arbitrary within these restrictions. Distances are simultaneous Euclidean separations. The observations bracket a complete 60-second interval, and the encounter can occur at any real time in it, including a boundary.

`Orbit` uses Cartesian coordinates as functions of normalized time. It requires actual first and second derivatives, the inverse-square acceleration, positive radius and the Kepler energy and angular momentum conditions that specify the orbit class. Section 21 also proves the equivalence of the angular momentum cutoff and the periapsis cutoff given the turning-radius identity. The force, relative-motion and comparison estimates are derived in the file. The final statement does not take a screening bound, a Taylor estimate or a candidate optimizer as an assumption.

This is an idealized two-body result. An orbit touching the reference sphere is admissible in this model. Earth's shape, atmosphere, perturbations, finite object sizes, ephemeris uncertainty and finite-precision implementations are outside the theorem. It does not certify spacecraft operations or the entire game. The game snapshot `3bc821d` motivated the question. Its candidate filter does not enforce the perigee floor, and its other rejection criteria, sample horizon and numerical refinement require separate checks.

## Read the Lean result

The constants `Earth.R`, `Earth.mu`, `Earth.α`, `Earth.h` and `Earth.m` encode length, gravity, reciprocal axis cap, dimensionless half interval and dimensionless encounter threshold. `Earth.readings False` allows equality in the cap. `Earth.readings True` uses the strict cap. Each set consists of the smaller of the two observed distances **in kilometres**, over all allowed pairs and all starting times in seconds.

| Lean declaration | Claim |
|---|---|
| `Encounter.gate_upper` | Universal normalized bound for a pass anywhere in the closed interval |
| `Encounter.attaining_pair` and `Encounter.gate_minimum` | Actual admissible motions and an exact closest approach at the midpoint |
| `Encounter.sharp` | The bound is the largest attainable squared normalized separation |
| `Encounter.strictCap` and `Encounter.noMaximum` | Least upper bound and nonattainment for the strict class when the interval is positive and the cap exceeds the floor |
| `Encounter.Earth.certified` | Strict rational enclosure via the anomaly equation and polynomial bounds |
| `Encounter.Earth.encounter` | Direct implication for a pair of orbits at a specified starting time |
| `Encounter.Earth.result` | Both dimensional optimization statements, the enclosure and the rounding counterexample |

## Reproduce

In a fresh extracted directory with Lean's `elan` toolchain manager, Lake and Git available, run the following commands. The first setup requires access to dependencies. The check uses [Mathlib commit 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

```sh
lake exe cache get
lake build Encounter539
lake env lean Encounter539.lean
lake env leanchecker Encounter539
```

The recorded local run used `lean -o Encounter539.olean Encounter539.lean` with the same pinned Mathlib build already on `LEAN_PATH`. It then ran the module checker with the compiled file on that path. Checking the module reuses the installed Mathlib environment. It does not rebuild all of Mathlib or verify the compiler implementation. [Lean's checker source](https://github.com/leanprover/lean4/blob/6be762c4573d467cf3159beda61a8e74cc269a36/src/LeanChecker.lean) describes the checker.

**Status.** The result is formally proved in the stated model. A limited literature search found substantial related work and no exact match. Historical priority and human peer review remain open.
