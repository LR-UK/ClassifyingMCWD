module
public import MCWDClassification.BlaschkeModelCriticalUniqueness

@[expose] public section
open Set Metric Function
open scoped ComplexConjugate
noncomputable section
namespace MCWDClassification

/-- The second point in a fibre of the degree-two model. This makes the
source proof's two preimage components explicit. -/
def modelBlaschkePartner (a : ℝ) (z : ℂ) : ℂ :=
  -(z + (a : ℂ)) / (1 + (a : ℂ) * z)

theorem modelBlaschkePartner_mapsTo_disc {a : ℝ} (ha : |a| < 1) :
    MapsTo (modelBlaschkePartner a) (ball 0 1) (ball 0 1) := by
  intro z hz
  have he : modelBlaschkePartner a z =
      -FunctionTheory.blaschkeFactor (-(a : ℂ)) z := by
    simp only [modelBlaschkePartner, FunctionTheory.blaschkeFactor, map_neg,
      Complex.conj_ofReal, sub_neg_eq_add, neg_mul, neg_div]
  rw [mem_ball_zero_iff, he, norm_neg]
  exact FunctionTheory.norm_blaschkeFactor_lt_one
    (by simpa [Complex.norm_real] using ha) (mem_ball_zero_iff.mp hz)

theorem modelBlaschkePartner_analyticOnNhd {a : ℝ} (ha : |a| < 1) :
    AnalyticOnNhd ℂ (modelBlaschkePartner a) (closedBall 0 1) := by
  intro z hz
  exact ((analyticAt_id.add analyticAt_const).neg).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    (modelBlaschkeEval_den_ne_zero ha (mem_closedBall_zero_iff.mp hz))

theorem modelBlaschkePartner_involutive {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    modelBlaschkePartner a (modelBlaschkePartner a z) = z := by
  have hd := modelBlaschkeEval_den_ne_zero ha hz.le
  have hp := modelBlaschkePartner_mapsTo_disc ha (mem_ball_zero_iff.mpr hz)
  have hd' := modelBlaschkeEval_den_ne_zero ha (mem_ball_zero_iff.mp hp).le
  change -(modelBlaschkePartner a z + (a : ℂ)) /
      (1 + (a : ℂ) * modelBlaschkePartner a z) = z
  apply (div_eq_iff hd').2
  unfold modelBlaschkePartner
  have hdc : 1 + z * (a : ℂ) ≠ 0 := by simpa only [mul_comm] using hd
  field_simp [hd, hdc]
  ring

/-- The second-point operation is a homeomorphism of the whole disc. -/
def modelBlaschkePartnerHomeomorph (a : ℝ) (ha : |a| < 1) :
    ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨modelBlaschkePartner a z, modelBlaschkePartner_mapsTo_disc ha z.property⟩
  invFun z := ⟨modelBlaschkePartner a z, modelBlaschkePartner_mapsTo_disc ha z.property⟩
  left_inv z := Subtype.ext (modelBlaschkePartner_involutive ha (mem_ball_zero_iff.mp z.property))
  right_inv z := Subtype.ext (modelBlaschkePartner_involutive ha (mem_ball_zero_iff.mp z.property))
  continuous_toFun := ((modelBlaschkePartner_analyticOnNhd ha).continuousOn.mono
    ball_subset_closedBall).domRestrict.subtype_mk _
  continuous_invFun := ((modelBlaschkePartner_analyticOnNhd ha).continuousOn.mono
    ball_subset_closedBall).domRestrict.subtype_mk _

theorem modelBlaschkeEval_eq_iff_partner {a : ℝ} (ha : |a| < 1)
    {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    modelBlaschkeEval a z = modelBlaschkeEval a w ↔
      z = w ∨ z = modelBlaschkePartner a w := by
  rw [modelBlaschkeEval_eq_iff ha hz hw]
  apply or_congr Iff.rfl
  constructor
  · intro h
    unfold modelBlaschkePartner
    apply (eq_div_iff (modelBlaschkeEval_den_ne_zero ha hw)).2
    linear_combination h
  · intro h
    rw [h]
    unfold modelBlaschkePartner
    field_simp [modelBlaschkeEval_den_ne_zero ha hw]
    ring

theorem modelBlaschkeEval_partner {a : ℝ} (ha : |a| < 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    modelBlaschkeEval a (modelBlaschkePartner a z) = modelBlaschkeEval a z := by
  have hp := modelBlaschkePartner_mapsTo_disc ha (mem_ball_zero_iff.mpr hz)
  exact (modelBlaschkeEval_eq_iff_partner ha (mem_ball_zero_iff.mp hp).le hz.le).2 (Or.inr rfl)

theorem modelBlaschkePartner_fixed_iff {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    modelBlaschkePartner a z = z ↔ z = (modelBlaschkeCritical a : ℂ) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  calc
    modelBlaschkePartner a z = z ↔ (a : ℂ) * z ^ 2 + 2 * z + a = 0 := by
      rw [modelBlaschkePartner, div_eq_iff (modelBlaschkeEval_den_ne_zero haa hz)]
      constructor <;> intro h <;> linear_combination -h
    _ ↔ z = (modelBlaschkeCritical a : ℂ) := modelBlaschke_critical_equation_iff ha ha1 hz

/-- Exact preimage of an old hole and its partner, the set identity behind
component preservation in the source induction. -/
theorem modelBlaschke_preimage_image_eq {a : ℝ} (ha : |a| < 1)
    {A : Set ℂ} (hA : A ⊆ ball 0 1) :
    ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' (modelBlaschkeEval a '' A) =
      A ∪ modelBlaschkePartner a '' A := by
  ext z
  constructor
  · rintro ⟨hz, w, hw, he⟩
    rcases (modelBlaschkeEval_eq_iff_partner ha (mem_ball_zero_iff.mp hz).le
      (mem_ball_zero_iff.mp (hA hw)).le).mp he.symm with he | he
    · exact Or.inl (he ▸ hw)
    · exact Or.inr ⟨w, hw, he.symm⟩
  · rintro (hz | ⟨w, hw, rfl⟩)
    · exact ⟨hA hz, z, hz, rfl⟩
    · exact ⟨modelBlaschkePartner_mapsTo_disc ha (hA hw), w, hw,
        (modelBlaschkeEval_partner ha (mem_ball_zero_iff.mp (hA hw))).symm⟩

/-- If the inner disc is univalent and misses the critical point, the
partner of each old hole is disjoint from that entire inner disc. -/
theorem modelBlaschke_partner_image_disjoint_inner
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1) (hr : r < 1)
    (hi : InjOn (modelBlaschkeEval a) (closedBall (0 : ℂ) r))
    (hc : (modelBlaschkeCritical a : ℂ) ∉ closedBall (0 : ℂ) r)
    {A : Set ℂ} (hA : A ⊆ closedBall 0 r) :
    Disjoint (modelBlaschkePartner a '' A) (closedBall (0 : ℂ) r) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  apply disjoint_left.mpr
  rintro z ⟨w, hw, rfl⟩ hz
  have hwR := hA hw
  have hwD := (mem_closedBall_zero_iff.mp hwR).trans_lt hr
  have heq : modelBlaschkePartner a w = w :=
    hi hz hwR (modelBlaschkeEval_partner haa hwD)
  have hec := (modelBlaschkePartner_fixed_iff ha ha1 hwD.le).mp heq
  exact hc (hec ▸ hwR)

end MCWDClassification
