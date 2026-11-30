module
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.SeparatedMap

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- Uniform inverse sections over a connected open neighbourhood give an
actual evenly covered neighbourhood. Used to descend a universal-cover
factorisation; the sections must be constructed, not assumed in the surface theorem. -/
theorem evenlyCovered_of_sections {E X : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace X] {f : E → X} (hf : IsLocalHomeomorph f)
    {y : X} {V : Set X} (hV : IsOpen V) (hy : y ∈ V) (hc : IsPreconnected V)
    [Nonempty (f ⁻¹' {y})]
    (s : (f ⁻¹' {y}) → V → E) (hs : ∀ i, Continuous (s i))
    (hsection : ∀ i v, f (s i v) = v)
    (hbase : ∀ i, s i ⟨y, hy⟩ = i)
    (hexhaust : ∀ e, f e ∈ V → ∃ i v, s i v = e) :
    IsEvenlyCovered f y (f ⁻¹' {y}) := by
  let : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hc
  let : DiscreteTopology (f ⁻¹' {y}) :=
    (IsDiscrete.of_openPartialHomeomorph f (subset_refl _) (fun e _ => by
      obtain ⟨φ, hφ, he⟩ := hf e
      exact ⟨φ, hφ, he.symm⟩)).1
  let : Nonempty E := ⟨(Classical.arbitrary (f ⁻¹' {y})).val⟩
  let U := fun i => Set.range (s i)
  have hemb (i : f ⁻¹' {y}) : IsOpenEmbedding (s i) := by
    apply hf.isOpenEmbedding_of_comp _ (hs i)
    have he : f ∘ s i = Subtype.val := funext (hsection i)
    rw [he]
    exact hV.isOpenEmbedding_subtypeVal
  have hU (i : f ⁻¹' {y}) : IsOpen (U i) := (hemb i).isOpen_range
  have hinj (i : f ⁻¹' {y}) : (U i).InjOn f := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hsection, hsection] at hab
    exact congrArg (s i) (Subtype.ext hab)
  have hsurj (i : f ⁻¹' {y}) : (U i).SurjOn f V := by
    intro v hv
    exact ⟨s i ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, hsection i ⟨v, hv⟩⟩
  have hdis : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, rfl⟩ ⟨b, he⟩
    have hab : a = b := Subtype.ext (by
      have ht := congrArg f he
      simpa only [hsection] using ht.symm)
    have hfunctions : s i = s j := (T2Space.isSeparatedMap f).eq_of_comp_eq
      hf.isLocallyInjective (hs i) (hs j)
      (funext fun v => (hsection i v).trans (hsection j v).symm)
      a (by simpa only [hab] using he.symm)
    apply hij
    apply Subtype.ext
    simpa only [hbase] using congrFun hfunctions ⟨y, hy⟩
  have hopen (i : f ⁻¹' {y}) {W : Set X} (hWV : W ⊆ V) :
      IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U i) := by
    constructor
    · intro hW
      exact (hW.preimage hf.continuous).inter (hU i)
    · intro hW
      have he : f '' (f ⁻¹' W ∩ U i) = W := by
        apply Set.Subset.antisymm
        · rintro _ ⟨e, he, rfl⟩; exact he.1
        · intro v hv
          obtain ⟨e, he, hev⟩ := hsurj i (hWV hv)
          exact ⟨e, ⟨(show f e ∈ W from hev.symm ▸ hv), he⟩, hev⟩
      rw [← he]
      exact hf.isOpenMap _ hW
  have hex : f ⁻¹' V ⊆ ⋃ i, U i := by
    intro e he
    obtain ⟨i, v, rfl⟩ := hexhaust e he
    exact mem_iUnion.mpr ⟨i, ⟨v, rfl⟩⟩
  exact IsEvenlyCovered.of_trivialization
    (t := IsOpen.trivializationDiscrete (f := f) (U := U) (V := V)
      hV hopen hinj hsurj hdis hex) hy

end MCWDClassification
