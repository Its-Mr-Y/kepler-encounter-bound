# Prior work and the limits of the search

**Finding.** The search located earlier methods for screening satellite pairs between discrete samples. I did not locate the same sharp extremal theorem in the sources I could inspect. This is a limited negative search result. Earlier work with different terminology, inaccessible proceedings, unpublished work or an equivalent derivation could change it.

## What an exact precedent would need to establish

The comparison is about **the maximum possible smaller endpoint distance** for two independently moving, confocal Kepler ellipses that come within a prescribed distance at a common time during a complete interval. There is a periapsis floor and a semimajor-axis cap, and planes and phases are free. The formula uses a reference trajectory at the limiting axis and periapsis. A matching earlier result might appear as a sharp time-step bound, as an optimal exclusion filter, or as the inverse inequality. It need not use Earth, 60 seconds or the decimal 539.346.

## Closest earlier methods

| Source | What overlaps and what still needs comparison |
|---|---|
| [Hoots, Crawford and Roehrich, *An analytic method to determine future close approaches between satellites* (1984)](https://doi.org/10.1007/BF01234152) | Foundational geometric and temporal filtering. The [bibliographic entry](https://pascal-francis.inist.fr/vibad/index.php?action=getRecordDetail&idt=9674362) and later descriptions were accessible. I could not check the full original text. |
| [Alarcón-Rodríguez, Martínez-Fadrique and Klinkrad, *Collision Risk Assessment with a Smart Sieve Method* (2002)](https://ui.adsabs.harvard.edu/abs/2002ESASP.486..159A/abstract) | This is a high-priority lead for a human reviewer. The original abstract and bibliographic references surfaced in search, but the full proceedings paper was unavailable. Later implementations describe velocity and acceleration limits. |
| [Escobar Antón et al., *closeap* (2009), p. 4](https://conference.sdo.esoc.esa.int/proceedings/sdc5/paper/22/SDC5-paper22.pdf#page=4) | The same practical question of rejecting distant pairs at sampled times. The paper explains how the sieve uses limits based on escape speed and surface acceleration. The inspected discussion does not give the attaining two-orbit configuration in this proof. |
| [Satyendra Singh, *CLAPS* (2019), §2.2 and §2.3](https://www.hou.usra.edu/meetings/orbitaldebris2019/orbital2019paper/pdf/6158.pdf#page=3) | The clearest direct comparison. Section 2.2 adds escape speed times the time step to the critical radius, using an upper bound on relative speed. It also uses the perigee radii in a rule for skipping steps. Section 2.3 discusses cubic interpolation for particular trajectories. The present proof optimizes over a constrained family and supplies a matching construction. |
| [*On selecting satellite conjunction filter parameters* (2014)](https://www.sciencedirect.com/science/article/pii/S0094576514000502) | Relevant to choosing and evaluating filters. The accessible abstract and search excerpts describe parameter selection and testing with catalog snapshots. |
| [Rivero, Bombardelli and Vazquez, *Short-Term Space Occupancy and Conjunction Filter*](https://arxiv.org/abs/2309.02379) and [Rivero et al., *A novel conjunction filter based on the minimum distance between perturbed trajectories*](https://arxiv.org/abs/2410.20928) | Related approaches based on radial occupancy and perturbed orbital-path distance. Their stated optimization objectives differ from this simultaneous two-sample problem. |
| [Hedo et al., *Minimum Orbital Intersection Distance*](https://arxiv.org/abs/1910.02609) | The geometric orbital-path problem looks for close points on the two paths. A short simultaneous passage requires the objects to be at those points at the same time. |
| [Albouy and Zhao, *Lambert's theorem and projective dynamics*](https://arxiv.org/abs/1910.05391) | Lambert's theorem constrains flight time along one trajectory. A single chord estimate leaves two different trajectories, a nonzero miss and an off-center encounter to handle. |

The [JPL orbital elements guide](https://ssd.jpl.nasa.gov/planets/approx_pos.html) supplies background for the eccentric-anomaly parameterization. The Lean proof verifies the model identities directly.

## Search coverage

I used general web and scientific-paper searches, then checked accessible primary material, abstracts, and follow-up citations. Search terms included “smart sieve”, “maximum relative velocity”, “screening threshold”, “sampling interval”, “guaranteed conjunction detection”, “missed conjunction”, “maximum Keplerian chord”, “Lambert”, “periapsis”, “Keplerian distance bound”, “minimum distance between perturbed trajectories” and combinations of these. Additional searches used Russian and Chinese terms for orbital approach filters and time steps. Those searches were exploratory. No exhaustive multilingual database or patent review was performed.

The new FreeHand sessions supplied search suggestions and challenged comparisons. They did not browse. Their responses are recorded separately in [reviews.json](reviews.json). The source checks above were a separate step. The highest-value unresolved priority check is access to the full 2002 conference paper and follow-up work on optimal nonlinear versions of the sieve.

**Suggested wording for a research communication.** We have a Lean-checked sharp two-observation bound for a restricted family of Kepler encounters. We are seeking references to any earlier proof of this extremal formula or an equivalent optimal time-step criterion.
