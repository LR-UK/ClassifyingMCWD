# Third-party source provenance

The project’s own code is released under [Apache-2.0](LICENSE), as confirmed by the maintainer on 13 November 2026. Reused components retain their own licences and attribution. The complete retained notices are collected in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md); the original files in third_party/ are preserved as well. The manuscript PDF is separately copyrighted and is not relicensed by the code licence.

- BoundedWanderingDomains (39 modules), RiemannDynamics (44 modules) and RMT4 (2 modules), reused through the bounded-orbit project: notices: third_party/44d4b40bd7b09076-RIEMANN_DYNAMICS_LICENSE, third_party/b40930bbcf80744c-LICENSE, third_party/c66e5ee1c48d2c30-THIRD_PARTY_NOTICES.md, third_party/d8c4abc948663fa5-RMT4_LICENSE.
- ComplexApproximation: 30 source modules; notices: third_party/b40930bbcf80744c-LICENSE, third_party/ff3b210438cbaccb-THIRD_PARTY_NOTICES.md.
- ComplexDynamics: 6 source modules; notices: third_party/19ba03a191c82882-THIRD_PARTY_NOTICES.md, third_party/b40930bbcf80744c-LICENSE.
- EremenkosConjecture: 12 source modules; notices: third_party/b40930bbcf80744c-LICENSE, third_party/c169d69335e73190-THIRD_PARTY_NOTICES.md.
- FunctionTheory: 197 source modules; notices: third_party/56b15026c278215f-THIRD_PARTY_NOTICES.md, third_party/b40930bbcf80744c-LICENSE.
- Schoenflies: 128 source modules; notices: third_party/b40930bbcf80744c-LICENSE.
- analytic-arcs-port: 2 source modules; notices: third_party/b40930bbcf80744c-LICENSE.
- compat: 3 source modules; notices: third_party/38eeb73c1ad33f3b-BlaschkeDiscMap.NOTICE.txt, third_party/b40930bbcf80744c-LICENSE.
- MCWD project and additional attributed selections: 2509 source modules; notices: third_party/b40930bbcf80744c-LICENSE.

The owned Comparator adapter derives from PalomarRegistry/PalomarTemplate commit cb5c79b69a740d2dc299071fc35994627050d77a (Apache-2.0), via the attributed BoundedOrbit wrapper. It invokes only this stage and bundled pinned-toolchain kernels. Foundation package git URLs/revisions and copied source hashes appear in portable-lock.json. A hash is an exact source pin, not an assertion that an upstream git worktree was clean.

DefinitionSections extracts mathematical declarations from the attributed BoundedOrbit, RiemannDynamics, FunctionTheory and MCWD sources. Original source notices and licences remain in the vendored sources and third_party/. The extracted data are checked against the implementation; inclusion does not change third-party attribution or licensing.

Review-history comments in 64 implementation files were replaced by references to the supplied PDF. Every non-comment character, including whitespace, was preserved. The source lock records exact candidate bytes. That earlier annotation pass changed no mathematical proof code; subsequent documented interface and Lean API/linter repairs are tracked separately.

The current source also includes the attributed finite-simplex coordinate-bound proof adapted from the pinned Mathlib StdSimplex file. Its original copyright and authors are retained in SimplexCoordinateCompatibility.lean. Local warning/API compatibility edits preserve the mathematical constructions and are recorded in the working audit.

Selected DifferentialGeometry sources: commit bafefb7ce5ce7e40417641d67e6e95727b7bba1f, Apache-2.0. See the root THIRD_PARTY_NOTICES.md and retained upstream licence.


- ClassificationOfSurfaces: 75 selected source modules from
  mccorvie/classification-of-surfaces at e3c7230fe78d7b056a415d9ecae6f77887046b32;
  see [retained licence](third_party/classification-of-surfaces-e3c7230-LICENSE)
  and the corresponding section of THIRD_PARTY_NOTICES.md.
- DifferentialGeometry: 479 selected source modules; see
  [retained licence](third_party/differential-geometry-bafefb7-LICENSE).
- KaczynskiWorks: two selected harmonic-analysis modules from
  micah541/kaczynski-mathematical-works at f1836ae5f3cafb467a3553fe0848f2494ba1978a;
  see [retained licence](third_party/kaczynski-mathematical-works-f1836ae-LICENSE)
  and the corresponding section of THIRD_PARTY_NOTICES.md.
