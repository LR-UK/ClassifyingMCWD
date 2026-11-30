module
public import MCWDClassification.Prop52UnivalentOmittedPointNormality
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Topological selection adapters for the classical expanding-annulus argument.
These statements concern actual normal families and continuous maps; they do
not assume any annular modulus bound or near-roundness conclusion. -/
@[expose] public section
open Set Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- A finite family is normal, by a constant subsequence. -/
theorem isNormal_of_finite_family {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {S : Set (X → Y)} (hS : S.Finite) (U : Set X) : IsNormal S U := by
  classical
  let : Finite S := hS.to_subtype
  intro seq
  have hf : ∃ f : S, ∃ᶠ n in atTop, seq n = f := by
    apply Filter.frequently_exists.mp
    exact .of_forall fun n => ⟨seq n, rfl⟩
  obtain ⟨f, hf⟩ := hf
  obtain ⟨φ, hφ, hφf⟩ := Filter.extraction_of_frequently_atTop hf
  refine ⟨φ, hφ, f, ?_⟩
  intro V hV x hx
  refine ⟨univ, Filter.univ_mem, .of_forall fun n y _ => ?_⟩
  dsimp only
  rw [hφf n]
  exact refl_mem_uniformity hV

/-- A union of two normal families is normal on the same domain. -/
theorem isNormal_family_union {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {S T : Set (X → Y)} {U : Set X} (hS : IsNormal S U) (hT : IsNormal T U) :
    IsNormal (S ∪ T) U := by
  classical
  intro seq
  by_cases hf : ∃ᶠ n in atTop, (seq n : X → Y) ∈ S
  · obtain ⟨φ, hφ, hφS⟩ := Filter.extraction_of_frequently_atTop hf
    obtain ⟨ψ, hψ, g, hg⟩ := hS (fun n => ⟨seq (φ n), hφS n⟩)
    exact ⟨φ ∘ ψ, hφ.comp hψ, g, hg⟩
  · have ht : ∀ᶠ n in atTop, (seq n : X → Y) ∈ T := by
      filter_upwards [Filter.not_frequently.mp hf] with n hn
      exact (seq n).2.resolve_left hn
    obtain ⟨φ, hφ, hφT⟩ := Filter.extraction_of_eventually_atTop ht
    obtain ⟨ψ, hψ, g, hg⟩ := hT (fun n => ⟨seq (φ n), hφT n⟩)
    exact ⟨φ ∘ ψ, hφ.comp hψ, g, hg⟩

/-- Finitely many initial maps do not affect local normality. -/
theorem isNormalAt_range_of_tail {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    {F : ℕ → X → Y} {x : X} (N : ℕ)
    (hN : IsNormalAt (range (fun n => F (n + N))) x) :
    IsNormalAt (range F) x := by
  classical
  obtain ⟨U, hU, hNU⟩ := hN
  have hhead : (F '' (↑(Finset.range N) : Set ℕ)).Finite :=
    (Finset.finite_toSet _).image F
  refine ⟨U, hU, (isNormal_family_union (isNormal_of_finite_family hhead U) hNU).of_subfamily ?_⟩
  rintro f ⟨n, rfl⟩
  by_cases hn : n < N
  · exact Or.inl ⟨n, by simpa using hn, rfl⟩
  · exact Or.inr ⟨n - N, by simp only [Nat.sub_add_cancel (Nat.le_of_not_gt hn)]⟩

/-- Normality of an indexed family pulls back along a continuous map. -/
theorem isNormalAt_range_comp {X Y Z ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] [UniformSpace Y] {F : ι → X → Y} {e : Z → X}
    (he : Continuous e) {z : Z} (hN : IsNormalAt (range F) (e z)) :
    IsNormalAt (range (fun i => F i ∘ e)) z := by
  classical
  obtain ⟨U, hU, hNU⟩ := hN
  refine ⟨e ⁻¹' U, he.continuousAt.preimage_mem_nhds hU, ?_⟩
  intro seq
  choose i hi using fun n => (seq n).2
  obtain ⟨φ, hφ, g, hg⟩ := hNU (fun n => ⟨F (i n), mem_range_self _⟩)
  refine ⟨φ, hφ, g ∘ e, ?_⟩
  exact (hg.comp e (fun _ hx => hx) he.continuousOn).congr
    (fun n x _ => congrFun (hi (φ n)) x)

end MCWDClassification


