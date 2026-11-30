module
public import MCWDClassification.AnalyticComponentFrontiers
public import MCWDClassification.TwoSidedOpenSubspace

@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace MCWDClassification

/-- The SAME regular analytic carrier has an actual two-sided plaque
inside any prescribed open neighbourhood. Restrict the existing analytic
coordinate before applying the existing coordinate-plaque constructor. -/
theorem exists_twoSidedCurvePlaque_analytic_within_open
    {K V : Set ℂ} {p : ℂ} (harc : FunctionTheory.HasRegularAnalyticArcAt K p)
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ P : TwoSidedCurvePlaque K p,P.neighborhood ⊆ V := by
  obtain ⟨e,hp,_,_,hzero,haxis⟩ := harc
  let f := e.restr V
  have hfp : p ∈ f.source := by
    rw [e.restr_source' V hV]
    exact ⟨hp,hpV⟩
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := f.trans R.toOpenPartialHomeomorph
  have hpq : p ∈ q.source := ⟨hfp,mem_univ _⟩
  have hcoord : ∀ w ∈ q.source,w ∈ K ↔ (q w).im = (q p).im := by
    intro w hw
    have hwf : w ∈ f.source := hw.1
    rw [e.restr_source' V hV] at hwf
    have hws : w ∈ e.source := hwf.1
    change w ∈ K ↔ (Complex.I * e w).im = (Complex.I * e p).im
    simpa [Complex.mul_im,hzero] using haxis w hws
  obtain ⟨P,hP⟩ := exists_twoSidedCurvePlaque_of_coordinate q K p hpq hcoord
  refine ⟨P,hP.trans ?_⟩
  intro w hw
  have hwf : w ∈ f.source := hw.1
  rw [e.restr_source' V hV] at hwf
  exact hwf.2

/-- Relative connected components under a subtype embedding have EXACT
ambient images, provided the ambient set lies inside the subtype. Both
inclusions follow from the existing connected-component universal property. -/
theorem image_subtype_connectedComponentIn
    {X : Type*} [TopologicalSpace X] {C S : Set X} (hSC : S ⊆ C)
    {x : X} (hx : x ∈ S) :
    (Subtype.val : C → X) '' connectedComponentIn ((Subtype.val : C → X) ⁻¹' S)
        (⟨x,hSC hx⟩ : C) = connectedComponentIn S x := by
  have hImage : (Subtype.val : C → X) '' ((Subtype.val : C → X) ⁻¹' S) = S := by
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr hSC]
  apply Subset.antisymm
  · have hh := continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
      (show (⟨x,hSC hx⟩ : C) ∈ (Subtype.val : C → X) ⁻¹' S from hx)
    rwa [hImage] at hh
  · let B := connectedComponentIn S x
    have hBC : B ⊆ C := (connectedComponentIn_subset S x).trans hSC
    have hpre : IsPreconnected ((Subtype.val : C → X) ⁻¹' B) := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [Subtype.image_preimage_coe,inter_eq_right.mpr hBC]
      exact isPreconnected_connectedComponentIn
    have hsub : (Subtype.val : C → X) ⁻¹' B ⊆
        connectedComponentIn ((Subtype.val : C → X) ⁻¹' S) (⟨x,hSC hx⟩ : C) :=
      hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (fun y hy => connectedComponentIn_subset S x hy)
    intro y hy
    exact ⟨⟨y,hBC hy⟩,hsub hy,rfl⟩

end MCWDClassification

