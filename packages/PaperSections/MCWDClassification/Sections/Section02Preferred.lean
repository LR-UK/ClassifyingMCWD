module
public import MCWDClassification.Sections.Section02Lifts
public import MCWDClassification.DiscRotations
public import MCWDClassification.LiftDistortion
public import MCWDClassification.GeometryCompatibility
public import MCWDClassification.Dynamics

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The normalised recursive step of Lemma 2.6: postcompose the lift by
its derivative-normalising rotation and precompose the cover by its inverse. -/
theorem exists_preferred_lift_step (F : HyperbolicSystem) (z : F.U 0) (n : ℕ)
    (p : DiscCover (F.U n)) (hp : p.projection discZero = F.orbit z n) :
    ∃ (q : DiscCover (F.U (n + 1))) (g : unitDisc → unitDisc),
      q.projection discZero = F.orbit z (n + 1) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g discZero = discZero ∧
      F.map n ∘ p.projection = q.projection ∘ g ∧
      (¬ ∃ c : unitDisc, ∀ u, g u = c) ∧
      deriv (planeExtension (fun u => (g u : ℂ))) 0 = (F.distortion n z : ℂ) ∧
      ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = F.distortion n z := by
  obtain ⟨q, g, hq, hg, hg0, hfac, hnc⟩ := exists_pointed_lift_step F z n p hp
  have hnorm : ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = F.distortion n z := by
    rw [pointed_lift_derivative_norm p q (F.holomorphic n) hg hg0 hfac]
    rw [hyperbolicDistortion_cover_independent p (F.discCover n) q (F.discCover (n+1))]
    rw [hp]
    rfl
  obtain ⟨a, ha, had⟩ := exists_derivative_rotation
    (deriv (planeExtension (fun u => (g u : ℂ))) 0)
  let e := discRotationHomeomorph a ha
  let q' : DiscCover (F.U (n + 1)) :=
    { projection := q.projection ∘ e.symm
      holomorphic := q.holomorphic.comp (discRotation_holomorphic a⁻¹ (by simp [ha]))
      covering := q.covering.comp_homeomorph e.symm
      surjective := q.surjective.comp e.symm.surjective }
  let g' : unitDisc → unitDisc := e ∘ g
  have hg' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g' :=
    (discRotation_holomorphic a ha).comp hg
  have hg'0 : g' discZero = discZero := by
    change discRotation a ha (g discZero) = discZero
    rw [hg0, discRotation_zero]
  have hderiv : deriv (planeExtension (fun u => (g' u : ℂ))) 0 = (F.distortion n z : ℂ) := by
    change deriv (planeExtension (fun u => (discRotation a ha (g u) : ℂ))) 0 = _
    rw [discRotation_deriv_comp a ha hg, had, hnorm]
  refine ⟨q', g', ?_, hg', hg'0, ?_, ?_, hderiv, ?_⟩
  · change q.projection (discRotation a⁻¹ (by simp [ha]) discZero) = _
    rw [discRotation_zero, hq]
  · funext u
    change F.map n (p.projection u) = q.projection (e.symm (e (g u)))
    rw [e.symm_apply_apply]
    exact congrFun hfac u
  · rintro ⟨c, hc⟩
    apply hnc
    refine ⟨e.symm c, fun u => ?_⟩
    exact e.injective (by simpa only [e.apply_symm_apply, g', Function.comp_apply] using hc u)
  · rw [hderiv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (F.distortion_nonneg n z)]


/-- Lemma 2.6, constructed recursively as in the manuscript. -/
theorem lemma_2_6 (F : HyperbolicSystem) (z : F.U 0) :
    ∃ (p : ∀ n, DiscCover (F.U n)) (g : ℕ → unitDisc → unitDisc),
      ∀ n,
        (p n).projection discZero = F.orbit z n ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g n) ∧
        (¬ ∃ c : unitDisc, ∀ u, g n u = c) ∧
        g n discZero = discZero ∧
        F.map n ∘ (p n).projection = (p (n + 1)).projection ∘ g n ∧
        deriv (planeExtension (fun u => (g n u : ℂ))) 0 = (F.distortion n z : ℂ) ∧
        ‖deriv (planeExtension (fun u => (g n u : ℂ))) 0‖ = F.distortion n z ∧
        (deriv ((chartAt ℂ (F.map n (F.orbit z n))) ∘ F.map n ∘
          (chartAt ℂ (F.orbit z n)).symm) ((chartAt ℂ (F.orbit z n)) (F.orbit z n)) ≠ 0 →
          0 < (deriv (planeExtension (fun u => (g n u : ℂ))) 0).re) := by
  let P := fun n => { p : DiscCover (F.U n) // p.projection discZero = F.orbit z n }
  have hstep : ∀ n (p : P n), ∃ q : P (n + 1), ∃ g : unitDisc → unitDisc,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ g discZero = discZero ∧
      F.map n ∘ p.val.projection = q.val.projection ∘ g ∧
      (¬ ∃ c : unitDisc, ∀ u, g u = c) ∧
      deriv (planeExtension (fun u => (g u : ℂ))) 0 = (F.distortion n z : ℂ) ∧
      ‖deriv (planeExtension (fun u => (g u : ℂ))) 0‖ = F.distortion n z := by
    intro n p
    obtain ⟨q, g, hq, hg⟩ := exists_preferred_lift_step F z n p.val p.property
    exact ⟨⟨q, hq⟩, g, hg⟩
  choose next g hg using hstep
  obtain ⟨p₀, hp₀⟩ := exists_initial_pointed_cover F z
  let initial : P 0 := ⟨p₀, hp₀⟩
  let covers : ∀ n, P n := fun n => Nat.rec initial (fun k p => next k p) n
  refine ⟨fun n => (covers n).val, fun n => g n (covers n), ?_⟩
  intro n
  obtain ⟨hh, hzero, hfac, hnc, hderiv, hnorm⟩ := hg n (covers n)
  refine ⟨(covers n).property, hh, hnc, hzero, hfac, hderiv, hnorm, ?_⟩
  intro hnoncritical
  rw [hderiv, Complex.ofReal_re]
  apply div_pos
  · apply mul_pos
    · exact (F.discCover (n + 1)).density_pos
        (mdifferentiable_chart (I := 𝓘(ℂ)) (F.map n (F.orbit z n))).1
        (mem_chart_source ℂ (F.map n (F.orbit z n)))
    · exact norm_pos_iff.mpr hnoncritical
  · exact (F.discCover n).density_pos
      (mdifferentiable_chart (I := 𝓘(ℂ)) (F.orbit z n)).1
      (mem_chart_source ℂ (F.orbit z n))

end MCWDClassification

