module
public import MCWDClassification.BlaschkeModelPartner
public import Mathlib.Data.Set.Card

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification

/-- Every disc fibre of the actual degree-two family is the point and its
partner. They coincide exactly at the critical fibre. -/
theorem modelBlaschke_disc_fibre_pair
    (a : ℝ) (ha : |a| < 1) (y : ball (0 : ℂ) 1) :
    ∃ x : ball (0 : ℂ) 1, (modelBlaschke a ha).discMap x = y ∧
      (modelBlaschke a ha).discMap ⁻¹' {y} =
        {x, modelBlaschkePartnerHomeomorph a ha x} := by
  obtain ⟨x, hxy⟩ := (modelBlaschke a ha).surjective_discMap y
  refine ⟨x, hxy, ?_⟩
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro hz
    have he := congrArg Subtype.val (hz.trans hxy.symm)
    change (modelBlaschke a ha).eval z = (modelBlaschke a ha).eval x at he
    rw [modelBlaschke_eval, modelBlaschke_eval] at he
    rcases (modelBlaschkeEval_eq_iff_partner ha (mem_ball_zero_iff.mp z.property).le
      (mem_ball_zero_iff.mp x.property).le).mp he with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl)
    · exact hxy
    · apply Subtype.ext
      change (modelBlaschke a ha).eval (modelBlaschkePartner a x) = (y : ℂ)
      rw [modelBlaschke_eval, modelBlaschkeEval_partner ha (mem_ball_zero_iff.mp x.property)]
      have he := congrArg Subtype.val hxy
      change (modelBlaschke a ha).eval x = (y : ℂ) at he
      simpa only [modelBlaschke_eval] using he

theorem modelBlaschke_disc_fibre_finite
    (a : ℝ) (ha : |a| < 1) (y : ball (0 : ℂ) 1) :
    ((modelBlaschke a ha).discMap ⁻¹' {y}).Finite := by
  obtain ⟨x, _, heq⟩ := modelBlaschke_disc_fibre_pair a ha y
  rw [heq]
  exact (finite_singleton _).insert _

/-- Each regular-value fibre has exactly two points, for use both in the
pullback-hole construction and in the final covering-degree verification. -/
theorem modelBlaschke_disc_regular_fibre_ncard
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (y : ball (0 : ℂ) 1)
    (hy : (y : ℂ) ≠ modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) :
    let haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
    ((modelBlaschke a haa).discMap ⁻¹' {y}).ncard = 2 := by
  dsimp only
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  obtain ⟨x, hxy, heq⟩ := modelBlaschke_disc_fibre_pair a haa y
  have hne : x ≠ modelBlaschkePartnerHomeomorph a haa x := by
    intro h
    have hfix : modelBlaschkePartner a x = (x : ℂ) := congrArg Subtype.val h.symm
    have hxc := (modelBlaschkePartner_fixed_iff ha ha1
      (mem_ball_zero_iff.mp x.property).le).mp hfix
    apply hy
    have he := congrArg Subtype.val hxy
    change (modelBlaschke a haa).eval x = (y : ℂ) at he
    rw [modelBlaschke_eval] at he
    exact he.symm.trans (congrArg (modelBlaschkeEval a) hxc)
  rw [heq, ncard_pair hne]

end MCWDClassification
