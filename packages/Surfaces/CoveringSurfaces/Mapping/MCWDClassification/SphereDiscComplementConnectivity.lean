module
public import MCWDClassification.OnePointClosedConnected
public import MCWDClassification.JordanSphereExterior
public import MCWDClassification.ComplementComponentConnectivity
public import TauCeti.Topology.JordanCurve.Basic
@[expose] public section
noncomputable section
open Set Function Metric Topology
open scoped OnePoint
namespace MCWDClassification
/-- The actual closed exterior of a positive-radius complex disk is a
continuous radial image of the connected unit circle times a half-line. -/
theorem complex_disc_complement_isConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected ((ball c r)ᶜ) := by
  let f : ℂ × ℝ → ℂ := fun q => c + q.2 • q.1
  have hf : Continuous f := by fun_prop
  have hc := ((TauCeti.isJordanCurve_sphere (0 : ℂ) (by norm_num : (0 : ℝ) < 1)).isConnected.prod
    (isConnected_Ici : IsConnected (Ici r))).image f hf.continuousOn
  have heq : f '' ((sphere (0 : ℂ) 1) ×ˢ Ici r) = (ball c r)ᶜ := by
    apply Subset.antisymm
    · rintro y ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have hzN : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
      have htpos : 0 < t := hr.trans_le ht
      change ¬ dist (c+t • z) c < r
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos htpos,hzN,mul_one]
      exact not_lt_of_ge ht
    · intro y hy
      have htge : r ≤ ‖y-c‖ := le_of_not_gt (by
        simpa only [mem_compl_iff,mem_ball,dist_eq_norm] using hy)
      let t := ‖y-c‖
      have htpos : 0 < t := hr.trans_le htge
      refine ⟨⟨t⁻¹ • (y-c),t⟩,⟨?_,htge⟩,?_⟩
      · change dist (t⁻¹ • (y-c)) 0 = 1
        rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr htpos)]
        exact inv_mul_cancel₀ htpos.ne'
      · change c + t • (t⁻¹ • (y-c)) = y
        rw [smul_smul,mul_inv_cancel₀ htpos.ne',one_smul,add_sub_cancel]
  exact heq ▸ hc

/-- The actual sphere complement of a disk is connected, with infinity
adjoined by the existing closed-noncompact-set compactification theorem. -/
theorem sphereComplement_disc_isConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (sphereComplement (ball c r)) := by
  have hF : IsClosed ((ball c r)ᶜ) := isOpen_ball.isClosed_compl
  have hnon : ¬ IsCompact ((ball c r)ᶜ) := by
    intro h
    have huniv : closedBall c r ∪ (ball c r)ᶜ = univ := by
      apply eq_univ_iff_forall.mpr
      intro x
      by_cases hx : x ∈ ball c r
      · exact Or.inl (ball_subset_closedBall hx)
      · exact Or.inr hx
    have hh := (isCompact_closedBall c r).union h
    rw [huniv] at hh
    exact noncompact_univ ℂ hh
  have hh := (isClosed_isConnected_onePoint_closed_noncompact hF
    (complex_disc_complement_isConnected c hr) hnon).2
  rw [sphereComplement_eq_insert_infty_image_compl]
  exact hh

/-- Intersecting with a disk can merge spherical complementary components
but cannot add any. Infinity provides the genuine common point of the two
complements, so no original-domain connectivity comparison is assumed. -/
theorem sphereConnectivity_inter_disc_le (D : Set ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    sphereConnectivity (D ∩ ball c r) ≤ sphereConnectivity D := by
  have heq : sphereComplement (D ∩ ball c r) =
      sphereComplement D ∪ sphereComplement (ball c r) := by
    unfold sphereComplement
    rw [image_inter OnePoint.coe_injective,compl_inter]
  change ENat.card (ConnectedComponents (sphereComplement (D ∩ ball c r))) ≤
    ENat.card (ConnectedComponents (sphereComplement D))
  rw [heq]
  apply connectedComponents_union_card_le_of_preconnected_inter
    (sphereComplement_disc_isConnected c hr).isPreconnected
  exact ⟨∞,infinity_mem_sphereComplement D,infinity_mem_sphereComplement _⟩
end MCWDClassification
