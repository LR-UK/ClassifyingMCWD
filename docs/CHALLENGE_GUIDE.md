# Reading the statement files

Challenge.lean contains only the introduction results selected for the intended Palomar entry: six numbered results and the quoted Theorem A. It displays all required non-Mathlib definitions directly and imports only Mathlib. The later statements remain in StatementSections/Section02.lean through Section07.lean, with the additional established external results in External.lean. README.md links every file.

The section companions use the definition-only modules described below and earlier statement sections. Their deliberate sorry placeholders express statements for reading; no proof-library module imports them. Solution.lean contains the seven introduction proofs; MCWDClassification.Readable.SectionSolutions contains the thirty other proved interfaces. Only the main introduction file is selected by comparator.json.

Palomar has one Comparator configuration per submission and entry. Its selected Challenge is limited to 1,000 physical lines and 100 KiB, with advisory thresholds of 300 lines and 32 KiB. Project-local definition imports and locally vendored copies named TauCeti are not automatically approved dependencies. The main Challenge's Mathlib-only imports avoid that issue.

The reading guide precedes all definitions. Metric and distortion data appear
before Proposition 1.1; radius before Proposition 1.4; global modes before
Theorem 1.5; foliations before Theorem 1.8. The disc formula has curvature −1.
Forward domains are unions of forward Fatou components, without choosing a
point. The Fatou set uses compact-open relative compactness.

| Data module | Contents |
|---|---|
| Section01 | Introduction definitions, also literally displayed in Challenge; used by Solution. |
| Geometry | Disc coverings, density, distance, distortion and loop radius. |
| PathCover | Path-cover carrier, charts and elementary well-formedness constructions. |
| Section02 | Systems, preferred lifts, disc automorphisms and subgroup topology. |
| Section03 | Orbit behaviour, injectivity radius and thickness. |
| Foliations | Local harmonicity and leaf saturation for the common topological singular-foliation definition. |
| Section04 | Limit maps, foliations, leaves, annuli and modulus. |
| Section05 | Harmonic data, ends, approach filters and boundary measures. |
| Section06 | Bimodal/trimodal behaviour and connectivity. |
| Section07 | Finite Blaschke products for the example. |
| External | Multiplicity, ramification and homology data. |

These modules import Mathlib and earlier definition sections, with selected
Tau Ceti definitions used by the later companions. They do not import the implementation
proof libraries. The path-cover construction also includes supporting proofs
that its topology and complex charts satisfy their required structural properties.

AreaDeficit.Surfaces.DiscCover is project data originating in BoundedOrbit,
displayed in Geometry, not a Mathlib primitive. The introduction displays its
own plane-covering structure explicitly.

The public Solution theorems are stated with the mathematical definitions
displayed in Challenge. Conversion lemmas inside the implementation connect
the earlier proof-library constructions to those public interfaces.

The section companions keep their mathematical data in independent definition-only modules. They are readable companions, outside the selected Comparator statement. The main introduction uses explicit Mathlib-based definitions. The scope of completed interface and proof checks is recorded in VERIFICATION_LOCAL.md. The completed export/Comparator/kernel checks and their precise local scope are described there.

The statement files and Solution are separate Lean environments and should not be imported together. Implementation conversions stay inside proof-only modules.

Hover explanations are Lean declaration docstrings, written as /-- ... -/
immediately before the declaration. Dynamical predicates state their intended
setting of a wandering Fatou component of a meromorphic function, even when
their Lean parameter lists remain unrestricted.

Run lake build Challenge to build the statements without the proof library.
Run lake build Solution for the introduction proofs and lake build MCWDClassification.Readable.SectionSolutions for the later section proofs. Open this folder as the
editor's Lean project so it uses the pinned toolchain and source roots.

Every entry in comparator.json definition_names has an explicit definition body
in Challenge.lean; these bodies specify the intended mathematical meanings
for comparison with the proved implementation. The self-contained Challenge
exceeds the advisory 300-line target while remaining within the hard limits.
