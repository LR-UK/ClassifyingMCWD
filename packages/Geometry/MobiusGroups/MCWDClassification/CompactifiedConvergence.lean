module
public import MCWDClassification.OnePointClosedModel
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section
open Set Function Topology TopologicalSpace Filter
open scoped OnePoint
noncomputable section
namespace MCWDClassification

/-- Membership survives simultaneous Vietoris convergence of compact sets and
convergence of selected points. -/
theorem compacts_mem_of_tendsto {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {l : Filter ι} [NeBot l] {K : ι → Compacts X} {K₀ : Compacts X}
    {x : ι → X} {x₀ : X} (hK : Tendsto K l (𝓝 K₀))
    (hx : Tendsto x l (𝓝 x₀)) (hm : ∀ᶠ i in l, x i ∈ K i) : x₀ ∈ K₀ := by
  by_contra hn
  obtain ⟨U, V, hU, hV, hKU, hxV, hd⟩ := K₀.isCompact.separation_of_notMem hn
  have hsets := hK.eventually ((Compacts.isOpen_subsets_of_isOpen hU).mem_nhds hKU)
  have hpoints := hx.eventually (hV.mem_nhds hxV)
  have hfalse : ∀ᶠ i in l, False := by
    filter_upwards [hsets, hpoints, hm] with i hi hxi hmi
    exact Set.disjoint_left.mp hd (hi hmi) hxi
  exact hfalse.exists.choose_spec

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Finite limits of selected points survive convergence in the compactified model. -/
theorem compactified_mem_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {F : ι → Closeds X} {F₀ : Closeds X} {x : ι → X} {x₀ : X}
    (hF : Tendsto (fun i => compactifyClosedSet (F i)) l (𝓝 (compactifyClosedSet F₀)))
    (hx : Tendsto x l (𝓝 x₀)) (hm : ∀ᶠ i in l, x i ∈ F i) : x₀ ∈ F₀ := by
  apply (coe_mem_compactifyClosedSet F₀ x₀).mp
  apply compacts_mem_of_tendsto
    ((continuous_subtype_val.tendsto _).comp hF)
    ((OnePoint.continuous_coe.tendsto x₀).comp hx)
  filter_upwards [hm] with i hi
  exact (coe_mem_compactifyClosedSet (F i) (x i)).mpr hi

/-- The upper-limit clause of Definition 2.7, including arbitrary subsequences. -/
theorem compactified_upper_limit {F : ℕ → Closeds X} {F₀ : Closeds X}
    (hF : Tendsto (fun n => compactifyClosedSet (F n)) atTop (𝓝 (compactifyClosedSet F₀)))
    {k : ℕ → ℕ} (hk : StrictMono k) {x : ℕ → X} {x₀ : X}
    (hm : ∀ n, x n ∈ F (k n)) (hx : Tendsto x atTop (𝓝 x₀)) : x₀ ∈ F₀ :=
  compactified_mem_of_tendsto (hF.comp hk.tendsto_atTop) hx (Eventually.of_forall hm)

omit [T2Space X] [LocallyCompactSpace X] in
/-- Every neighbourhood of a finite limit point eventually meets the finite
parts of the compactified sets. This precedes the full-sequence selection step. -/
theorem compactified_eventually_meets {ι : Type*} {l : Filter ι}
    {F : ι → Closeds X} {F₀ : Closeds X}
    (hF : Tendsto (fun i => compactifyClosedSet (F i)) l (𝓝 (compactifyClosedSet F₀)))
    {a : X} (ha : a ∈ F₀) {U : Set X} (hU : IsOpen U) (haU : a ∈ U) :
    ∀ᶠ i in l, ∃ x ∈ F i, x ∈ U := by
  have hV : IsOpen ((↑) '' U : Set (OnePoint X)) := OnePoint.isOpen_image_coe.mpr hU
  have hm : (((compactifyClosedSet F₀).val : Set (OnePoint X)) ∩ ((↑) '' U)).Nonempty :=
    ⟨(a : OnePoint X), (coe_mem_compactifyClosedSet F₀ a).mpr ha, ⟨a, haU, rfl⟩⟩
  have ht := ((continuous_subtype_val.tendsto _).comp hF).eventually
    ((Compacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hm)
  filter_upwards [ht] with i hi
  obtain ⟨y, hy, z, hz, hzy⟩ := hi
  subst y
  exact ⟨z, (coe_mem_compactifyClosedSet (F i) z).mp hy, hz⟩

end MCWDClassification
