module
public import DefinitionSections.Section01

/-! # Harmonicity and saturation of singular foliations

Source: source/MCWD.pdf, singular-foliation preliminaries and Sections 4–5.
The topological foliation and pointed pronged models are defined in Section01.
Harmonicity is a separate local property; it imposes no global harmonic first
integral. These definitions require only Mathlib and the introduction definitions.
-/
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Manifold
namespace MCWDClassificationPalomar

/-- The subset contains a closed loop that is not null-homotopic in the ambient surface. -/
abbrev homotopicallyNontrivialSubset {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∃ x ∈ S, ∃ γ : Path x x, Set.range γ ⊆ S ∧ ¬ γ.Homotopic (Path.refl x)


/-- A real function is harmonic on V when its expressions in the surface's
complex charts are harmonic in Mathlib's sense at every point of V. -/
def harmonicOnSurface {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (V : Set M) : Prop :=
  ∀ x ∈ V, InnerProductSpace.HarmonicAt
    (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

/-- A singular foliation of a Riemann surface is harmonic when a single
pronged-chart neighbourhood at each point also carries a real harmonic function
whose level-set path components agree with the local leaves. No global harmonic
first integral is required. The pronged-chart condition excludes a constant
local potential, so no separate nonconstancy field is imposed. -/
def SingularFoliation.IsHarmonic {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (C : SingularFoliation M) : Prop :=
  ∀ x, ∃ (m : ℕ) (e : OpenPartialHomeomorph M ℂ) (u : M → ℝ),
    0 < m ∧ x ∈ e.source ∧ e x = 0 ∧ e.target = prongedModelDomain m ∧
    (∀ y ∈ e.source,
      e '' pathComponentIn (C.leaf y ∩ e.source) y = prongedModelLeaf m (e y)) ∧
    harmonicOnSurface u e.source ∧
    ∀ y ∈ e.source, pathComponentIn (C.leaf y ∩ e.source) y =
      pathComponentIn ({w | u w = u y} ∩ e.source) y

/-- The union of all leaves intersecting K. For the contracting foliation,
Theorem 4.7 applies this operation to a compact connected forward image. -/
def SingularFoliation.saturation {M : Type*} [TopologicalSpace M]
    (C : SingularFoliation M) (K : Set M) : Set M :=
  {y | ∃ x ∈ K, y ∈ C.leaf x}

end MCWDClassificationPalomar
