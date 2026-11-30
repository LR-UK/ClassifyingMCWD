module
public import MCWDClassification.DiscreteAffineTranslations

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The inverse of a positive affine action has reciprocal slope. -/
theorem affine_inverse_action (φ : ℂ → ℂ) (e : DiscAut) (s b : ℝ) (hs : s ≠ 0)
    (he : ∀ z : unitDisc, φ (e.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ)) :
    ∀ z : unitDisc, φ (e⁻¹.val z : ℂ) = (s⁻¹ : ℝ) * φ (z : ℂ) + ((-b / s : ℝ) : ℂ) := by
  intro z
  have h := he (e.val.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  change φ (e.val.symm z : ℂ) = _
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  push_cast
  field_simp
  linear_combination -h

/-- In affine coordinates, a discrete group containing a contraction is abelian. -/
theorem discrete_affine_commute_of_contraction
    (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ w ∈ Ω, φ (ψ w) = w)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)
    (H : Subgroup DiscAut) [DiscreteTopology H] (c e f : H) (r q s b u v : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc : ∀ z : unitDisc, φ (c.val.val z : ℂ) = (r : ℂ) * φ (z : ℂ) + (q : ℂ))
    (he : ∀ z : unitDisc, φ (e.val.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ))
    (hf : ∀ z : unitDisc, φ (f.val.val z : ℂ) = (u : ℂ) * φ (z : ℂ) + (v : ℂ)) :
    Commute e.val f.val := by
  have hd : e * f * e⁻¹ * f⁻¹ = 1 :=
    discrete_affine_translation_eq_one Ω φ ψ hφ hψ hmφ hmψ hl hr ht H
      c (e * f * e⁻¹ * f⁻¹) r q (s * v + b - u * b - v) hr0 hr1 hc
      (affine_commutator_translation φ e.val f.val s b u v he hf)
  have heq := congrArg (fun x : H => x * f * e) hd
  have hcomm : e * f = f * e := by
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] using heq
  exact congrArg (fun x : H => x.val) hcomm

/-- Every discrete group of positive affine disc-coordinate actions is abelian. -/
theorem discrete_positive_affine_group_commute
    (Ω : Set ℂ) (φ ψ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1)) (hψ : AnalyticOnNhd ℂ ψ Ω)
    (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω) (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ z ∈ ball (0 : ℂ) 1, ψ (φ z) = z)
    (hr : ∀ w ∈ Ω, φ (ψ w) = w)
    (ht : ∀ (t : ℝ) w, w ∈ Ω → w + (t : ℂ) ∈ Ω)
    (H : Subgroup DiscAut) [DiscreteTopology H]
    (ha : ∀ e : H, ∃ s b : ℝ, 0 < s ∧ ∀ z : unitDisc,
      φ (e.val.val z : ℂ) = (s : ℂ) * φ (z : ℂ) + (b : ℂ)) :
    ∀ e f : H, Commute e.val f.val := by
  by_cases hc : ∃ c : H, ∃ r q : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : unitDisc,
      φ (c.val.val z : ℂ) = (r : ℂ) * φ (z : ℂ) + (q : ℂ)
  · obtain ⟨c, r, q, hr0, hr1, hc⟩ := hc
    intro e f
    obtain ⟨s, b, hs, he⟩ := ha e
    obtain ⟨u, v, hu, hf⟩ := ha f
    exact discrete_affine_commute_of_contraction Ω φ ψ hφ hψ hmφ hmψ hl hr ht
      H c e f r q s b u v hr0 hr1 hc he hf
  · have htrans : ∀ e : H, ∃ b : ℝ, ∀ z : unitDisc,
        φ (e.val.val z : ℂ) = φ (z : ℂ) + (b : ℂ) := by
      intro e
      obtain ⟨s, b, hs, he⟩ := ha e
      have hs1 : s = 1 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with hlt | hgt
        · exact hc ⟨e, s, b, hs.le, hlt, he⟩
        · exact hc ⟨e⁻¹, s⁻¹, -b / s, (inv_pos.mpr hs).le,
            (inv_lt_one₀ hs).mpr hgt, affine_inverse_action φ e.val s b (ne_of_gt hs) he⟩
      refine ⟨b, ?_⟩
      simpa [hs1] using he
    intro e f
    obtain ⟨b, he⟩ := htrans e
    obtain ⟨v, hf⟩ := htrans f
    apply discAut_eq_of_coordinate φ ψ hl
    intro z
    change φ (e.val.val (f.val.val z) : ℂ) = φ (f.val.val (e.val.val z) : ℂ)
    rw [he, hf, hf, he]
    ring

end MCWDClassification
