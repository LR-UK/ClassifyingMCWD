# Proof routes and source correspondence

The formalisation follows source/MCWD.pdf, with the following alternate routes
for cited results and supporting ingredients.

| Result or ingredient | Route used | Scope |
|---|---|---|
| Quoted Theorem A | Deduction from the present classification and the eventual deck-group description. | The stated classification, rather than the earlier paper's proof. |
| Connectivity in Theorem 1.5 and Lemma 6.2 | Bolsch's connectivity consequences and planar Riemann–Hurwitz. | Proper planar formulas and the required nonproper consequence; not a full arbitrary-genus formula or all infinite-valence conclusions. |
| Finite eventual connectivity k ≥ 3 ⇒ global eventual isometry (Ferreira 2022, Theorem 1.1(i), cited in the proof of Theorem 1.5) | Direct deduction from Bolsch and planar Riemann–Hurwitz: properness, then eventual conformal isomorphisms. | The required consequence of Ferreira's result, without formalising its original proof. |
| Small-generator facts for disc Möbius groups | Direct arguments for the particular disc-automorphism groups. | The specific group statements used here, rather than a general Zassenhaus theorem. |
| Hyperbolic harmonic-measure identity in Theorem 5.5 | Bounded-harmonic Poisson representation and radial boundary values. | The required identity, replacing the manuscript's Loewner-lemma step. |

The Ferreira replacement is implemented in
[ConditionalTheorem15FiniteConnectivity.lean](../packages/Dynamics/Classification/MCWDClassification/ConditionalTheorem15FiniteConnectivity.lean).
Bolsch's nonproper alternative rules out a nonproper step between the relevant
finite-connectivity components. Once their common connectivity is k ≥ 3,
the proper Riemann–Hurwitz formula forces each sufficiently late map to be a
conformal isomorphism, giving global eventual isometry. The corresponding
declarations are `forwardComponentMap_conformal_of_equal_finite_connectivity_of_nonproperBolsch`
and `wanderingGloballyEventuallyIsometric_of_eventualConnectivity_ge_three_of_nonproperBolsch`.
Their Bolsch hypothesis is supplied by the proved Bolsch result in the final
classification assembly.

## Supporting constructions and reuse

Uniformisation and covering geometry reuse RiemannDynamics and
BoundedWanderingDomains. Realisation uses the WanderingDynamics development.
Additional analytic and topological sources are attributed in formalization.yaml
and THIRD_PARTY_NOTICES.md.

Proposition 5.2 follows the manuscript's annular normalisation, orientation,
varying lifts, kernel convergence and modulus comparison. Proposition 5.3
uses genus zero at one time for forward genus-zero persistence and end
disjointness at every time. Theorem 5.5 has no genus assumption; its hyperbolic
formula assumes a harmonic-measure-null intersection of the end sets.

The genus-zero preservation proof uses finite target subsurfaces, connected
proper preimages, boundary capping, compact Riemann–Hurwitz and exhaustion.
Its endpoint is genus-zero preservation, not a general numerical genus formula
for arbitrary open surfaces.

The uniqueness arguments for topological singular foliations use local pronged
models and continuation of leaves. Local harmonicity is a separate property
of the constructed foliations; it is not imposed on uniqueness competitors.

All proof interfaces and representation conversions are implemented in the
subject libraries. Mathematical conventions are explained in STATEMENT_NOTES.md.
