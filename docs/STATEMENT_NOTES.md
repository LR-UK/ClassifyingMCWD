# Mathematical conventions and statement correspondence

## Domains and metrics

The hyperbolic metric has curvature −1. Definition 2.2 uses the coordinate-density
formula; a supporting theorem proves agreement with the distance-ratio limit.
Lemma 2.6 includes the lifted distortion at zero in its full equality chain.

Geometric convergence agrees with the topology on closed disc-automorphism
subgroups induced by Mathlib's Vietoris topology.

## Distance modes

The three modes are positive distance tending to zero; strict approach to a
positive limit; and eventually constant positive distance. Bimodality requires
the first two and excludes the third. Trimodality requires all three.
Four-way exhaustiveness, including eventual coincidence, is a theorem in the
intended wandering-domain setting.

## Singular foliations

Leaves are path-connected. Local leaves are path components of intersections
with a pointed pronged chart. A singular point and its incident arms belong to
one leaf. General topological competitors may have odd prongs.

Local harmonicity uses a real harmonic function on the same neighbourhood
as the pronged chart, with local leaves given by path components of its levels.
A constant potential is incompatible with the pronged model, so nonconstancy
need not be a separate field. No global harmonic first integral is required.

A dynamical foliation starts one compatible family on the forward domains,
with each map sending leaves into leaves. Different source leaves may merge.
The eventual-isometry condition has one common cutoff for separation and
distance constancy, as in Definition 1.7. The proof also establishes uniqueness
against the broader pair-dependent eventual-constancy condition.

## Annuli and connectivity

Double connectivity means homeomorphic to the punctured plane. Theorem 1.8
uses the numerical eventual-connectivity predicate. For arbitrary surfaces,
annular topology is expressed through homeomorphisms.

Theorem 4.7 assumes a compact connected set not contained in one contracting
leaf; nonempty interior is not required. Its annuli are closed. Theorem 1.9
uses their interiors and covering maps onto the next image. Homotopical
nontriviality is relative to the forward domain.

Proposition 4.8 uses ordinary Mathlib IsDiscrete. The relative closure is
specified by the separate orbit-closure identity; no closed-discrete
strengthening is inserted.

## Harmonic functions, ends and measure

Theorem 5.1 identifies contracting leaves with path-connected components of
harmonic levels. Proposition 5.2 normalises the union of the ranges over all
times, not just the initial range.

Proposition 5.3 uses precisely the appropriate pair of end sets: limits 0 and 1
in the hyperbolic case, or 0 and infinity in the parabolic case. Genus zero at
one time implies forward genus-zero persistence and disjointness at every time.

Theorem 5.5 gives full measure to the union without a genus assumption. In the
parabolic case the lower ends have full measure. The hyperbolic upper-end
identity assumes the intersection has harmonic measure zero.

## Scope

Challenge.lean contains the statements claimed in the introduction. The section companions retain the
remaining numbered statements from the paper. The external interfaces state the required planar
Riemann–Hurwitz results and nonproper Bolsch consequence, rather than a complete
formalisation of those sources.

The manuscript states, in its prose in Section 2, an equivalence between local harmonicity and conformal
even-pronged charts. Since it is not a numbered statement, is not separately stated as a proved Lean theorem. 
The numbered results use the constructed harmonic charts and do not require that additional equivalence.
