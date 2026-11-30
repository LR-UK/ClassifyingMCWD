module
public import MCWDClassification.SurfaceRadialCompressionPort
public import MCWDClassification.SurfaceCompactSupportExtensionPort
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Metric Topology Function
namespace MCWDClassification

/-- Apply the checked supported radial compression in coordinates
centred at a point of an arbitrary nonempty open target. -/
theorem exists_supported_complex_compression_of_compact
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ h : ℂ ≃ₜ ℂ, h '' K ⊆ O ∧
      ∃ C : Set ℂ, IsCompact C ∧ EqOn h id Cᶜ := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO p hp
  let t : ℂ ≃ₜ ℂ := Homeomorph.addRight p
  let K' := t.symm '' K
  have hK' : IsCompact K' := hK.image t.symm.continuous
  obtain ⟨R,hR,hbound⟩ := hK'.isBounded.exists_pos_norm_le
  let r : ℝ := R + ε + 1
  have hεr : ε < r := by dsimp [r]; linarith
  obtain ⟨a,_hafix,hacompress,hafinal⟩ :=
    DifferentialGeometry.Topology.exists_radial_compression_supported
      (E := ℂ) (δ := ε / 2) (ε := ε) (R := r) (S := r + 1)
      (by linarith) (by linarith) hεr (by linarith)
  let h := (t.symm.trans a).trans t
  refine ⟨h,?_,t '' closedBall (0 : ℂ) (r + 1),
    (isCompact_closedBall _ _).image t.continuous,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    have hx' : t.symm x ∈ K' := ⟨x,hx,rfl⟩
    have hxr : t.symm x ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      exact (hbound _ hx').trans (by dsimp [r]; linarith)
    have ha : ‖a (t.symm x)‖ < ε := mem_ball_zero_iff.mp (hacompress hxr)
    apply hball
    rw [mem_ball,dist_eq_norm]
    change ‖(a (t.symm x) + p) - p‖ < ε
    simpa only [add_sub_cancel_right] using ha
  · intro x hx
    have hnorm : r + 1 ≤ ‖t.symm x‖ := by
      by_contra hn
      exact hx ⟨t.symm x,mem_closedBall_zero_iff.mpr (le_of_not_ge hn),
        t.apply_symm_apply x⟩
    change t (a (t.symm x)) = x
    rw [hafinal _ hnorm,t.apply_symm_apply]

/-- A compact subset of a full plane chart can be compressed into any
nonempty open subset of that chart, with compact support in the chart. -/
theorem exists_supported_compression_in_full_complex_chart
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (κ : OpenPartialHomeomorph ℂ S) (hκ : κ.source = univ)
    {K O : Set S} (hK : IsCompact K) (hKt : K ⊆ κ.target)
    (hO : IsOpen O) (hne : O.Nonempty) (hOt : O ⊆ κ.target) :
    ∃ H : S ≃ₜ S, H '' K ⊆ O ∧
      ∃ C : Set S, IsCompact C ∧ C ⊆ κ.target ∧ EqOn H id Cᶜ := by
  have hκopen : IsOpenEmbedding κ := κ.isOpenEmbedding hκ
  let K' := κ.symm '' K
  have hK' : IsCompact K' := hK.image_of_continuousOn (κ.continuousOn_symm.mono hKt)
  let O' := κ ⁻¹' O
  have hO' : IsOpen O' := hO.preimage hκopen.continuous
  have hne' : O'.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    refine ⟨κ.symm p,?_⟩
    change κ (κ.symm p) ∈ O
    rwa [κ.right_inv (hOt hp)]
  obtain ⟨a,hamap,C,hC,hafix⟩ :=
    exists_supported_complex_compression_of_compact hK' hO' hne'
  obtain ⟨H,hHe,hHfix,_hHimages⟩ :=
    DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding
      hκopen a hC (fun x hx => hafix hx)
  refine ⟨H,?_,κ '' C,hC.image hκopen.continuous,?_,hHfix⟩
  · rintro y ⟨x,hx,rfl⟩
    have ha : a (κ.symm x) ∈ O' := hamap ⟨κ.symm x,⟨x,hx,rfl⟩,rfl⟩
    change κ (a (κ.symm x)) ∈ O at ha
    rwa [← hHe,κ.right_inv (hKt hx)] at ha
  · rintro y ⟨x,_hx,rfl⟩
    exact κ.map_source (by rw [hκ]; exact mem_univ _)

end MCWDClassification
#print axioms MCWDClassification.exists_supported_complex_compression_of_compact
#print axioms MCWDClassification.exists_supported_compression_in_full_complex_chart
