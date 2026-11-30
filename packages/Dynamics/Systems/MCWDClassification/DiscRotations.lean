module
public import BoundedWanderingDomains.Surfaces.LocalCoveringDiscs

@[expose] public section
open Set Function Metric Filter
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Rotation of the unit disc, used in the normalisation in Lemma 2.6. -/
def discRotation (a : ℂ) (ha : ‖a‖ = 1) (z : unitDisc) : unitDisc :=
  ⟨a * z, by simpa only [unitDisc, TopologicalSpace.Opens.mem_mk,
    mem_ball_zero_iff, norm_mul, ha, one_mul] using z.property⟩

@[simp] theorem discRotation_zero (a : ℂ) (ha : ‖a‖ = 1) :
    discRotation a ha discZero = discZero := by
  apply Subtype.ext
  exact mul_zero a

theorem discRotation_holomorphic (a : ℂ) (ha : ‖a‖ = 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (discRotation a ha) := by
  apply (mdifferentiable_subtypeVal_comp_iff unitDisc _).mp
  have hm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => a * z) :=
    (differentiable_id.const_mul a).mdifferentiable
  exact hm.comp (mdifferentiable_subtype_val unitDisc)

def discRotationHomeomorph (a : ℂ) (ha : ‖a‖ = 1) : unitDisc ≃ₜ unitDisc := by
  have hai : ‖a⁻¹‖ = 1 := by simp [ha]
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  exact
    { toFun := discRotation a ha
      invFun := discRotation a⁻¹ hai
      left_inv := fun z => Subtype.ext (by simp [discRotation, ha0])
      right_inv := fun z => Subtype.ext (by simp [discRotation, ha0])
      continuous_toFun := (discRotation_holomorphic a ha).continuous
      continuous_invFun := (discRotation_holomorphic a⁻¹ hai).continuous }

/-- Postcomposition by a rotation multiplies the derivative at zero. -/
theorem discRotation_deriv_comp (a : ℂ) (ha : ‖a‖ = 1)
    {g : unitDisc → unitDisc} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    deriv (planeExtension (fun u => (discRotation a ha (g u) : ℂ))) 0 =
      a * deriv (planeExtension (fun u => (g u : ℂ))) 0 := by
  have he : planeExtension (fun u => (discRotation a ha (g u) : ℂ)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => a * planeExtension (fun u => (g u : ℂ)) z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with z hz
    change planeExtension (fun u => (discRotation a ha (g u) : ℂ)) (⟨z, hz⟩ : unitDisc) =
      a * planeExtension (fun u => (g u : ℂ)) (⟨z, hz⟩ : unitDisc)
    rw [planeExtension_coe _ (⟨z, hz⟩ : unitDisc),
      planeExtension_coe _ (⟨z, hz⟩ : unitDisc)]
    rfl
  rw [he.deriv_eq]
  apply deriv_const_mul
  exact planeExtension_mdifferentiableAt
    (((mdifferentiable_subtype_val unitDisc).comp hg) discZero)

/-- The scalar rotation chosen in the noncritical branch. -/
theorem exists_derivative_rotation (b : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ a * b = (‖b‖ : ℂ) := by
  by_cases hb : b = 0
  · exact ⟨1, norm_one, by simp [hb]⟩
  · refine ⟨(‖b‖ : ℂ) / b, ?_, ?_⟩
    · simp [ Complex.norm_real,
        norm_ne_zero_iff.mpr hb]
    · exact div_mul_cancel₀ _ hb

end MCWDClassification
