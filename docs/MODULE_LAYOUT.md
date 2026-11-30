# Source layout

Only Challenge.lean and Solution.lean are top-level Lean files. Challenge selects
the seven introduction statements and imports only Mathlib. StatementSections
contains the later and external statements, and DefinitionSections supplies their
independent mathematical data. Solution.lean contains only the seven introduction proofs; the thirty later proved interfaces are in MCWDClassification.Readable.SectionSolutions.

Supporting proof modules are grouped by subject, preserving module names.
MODULE_LAYOUT.json records every current module, its source hash and its Lake
library. Reused libraries retain their own source roots and attribution.

| Subject directory | Modules |
|---|---:|
| Analysis/HarmonicMeasure | 140 |
| Analysis/LogarithmicLimits | 146 |
| Analysis/LogarithmicLimits/Annuli | 33 |
| Analysis/LogarithmicLimits/Convergence | 157 |
| Analysis/LogarithmicLimits/Uniformisation | 73 |
| Dynamics/Classification | 91 |
| Dynamics/Examples | 78 |
| Dynamics/OrbitBehaviour | 49 |
| Dynamics/Systems | 11 |
| External | 346 |
| Foliations/Analytic | 131 |
| Foliations/Annuli | 139 |
| Foliations/Topological | 28 |
| Foundations/Analysis | 15 |
| Geometry/Hyperbolic | 25 |
| Geometry/MobiusGroups | 107 |
| Interface/Compatibility | 7 |
| Interface/Definitions | 1 |
| Interface/Readable | 16 |
| PaperSections | 27 |
| Public/reused libraries | 483 |
| Surfaces/CoveringSurfaces/BoundaryCurves | 283 |
| Surfaces/CoveringSurfaces/Cutting | 60 |
| Surfaces/CoveringSurfaces/Exhaustions | 39 |
| Surfaces/CoveringSurfaces/GraphTopology | 68 |
| Surfaces/CoveringSurfaces/LengthArea | 117 |
| Surfaces/CoveringSurfaces/LocalCharts | 80 |
| Surfaces/CoveringSurfaces/Mapping | 209 |
| Surfaces/Genus/Capping | 49 |
| Surfaces/Genus/CompactCores | 68 |
| Surfaces/Genus/ProperMaps | 28 |
| Topology/CanonicalTopology | 105 |
| Topology/RiemannHurwitz | 109 |
| Topology/SurfaceAttachments | 6 |
| Topology/SurfaceClassification/Classification | 10 |
| Topology/SurfaceClassification/Homology | 25 |
| Topology/SurfaceClassification/LocalTopology | 134 |
| Topology/SurfaceClassification/Triangulations | 30 |
| Topology/Triangulations | 1 |

The new genus material separates proper maps, compact cores and capping.
Supporting surface topology is divided into homology, triangulations,
classification and local topology. The canonical-topology source selections
retain their upstream subdirectory structure. Implementation conversions live
under Interface; the public definitions remain readable without them.
