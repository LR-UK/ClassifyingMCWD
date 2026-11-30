module
public import MCWDClassification.Prop52ActualNormalizedCoreSeparation

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.Prop52NormalizedPlaneData
variable {F : HyperbolicSystem} {z : F.U 0}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D)

/-- The actual radial model rescaled by its base point, with phase retained. -/
def normalizedRadialDomain (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) : TopologicalSpace.Opens ℂ :=
  ⟨(fun ζ : ℂ => e a * ζ) ⁻¹' e.target,
    e.open_target.preimage (continuous_const.mul continuous_id)⟩

def normalizedRadialEmbedding (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (ζ : ℂ) : ℂ :=
  N.embedding n (e.symm (e a * ζ))

/-- Exact round radii of the ACTUAL normalized source annulus. -/
theorem normalizedRadialDomain_eq_round (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (ρ : ℝ) (hea : e a ≠ 0)
    (heT : e.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1}) :
    (normalizedRadialDomain n B e a : Set ℂ) =
      {ζ : ℂ | ρ / ‖e a‖ < ‖ζ‖ ∧ ‖ζ‖ < 1 / ‖e a‖} := by
  have hnorm : 0 < ‖e a‖ := norm_pos_iff.mpr hea
  ext ζ
  change e a * ζ ∈ e.target ↔ _
  rw [heT]
  change (ρ < ‖e a * ζ‖ ∧ ‖e a * ζ‖ < 1) ↔
    (ρ / ‖e a‖ < ‖ζ‖ ∧ ‖ζ‖ < 1 / ‖e a‖)
  rw [norm_mul, div_lt_iff₀ hnorm, lt_div_iff₀ hnorm]
  simp only [mul_comm ‖ζ‖]

/-- Actual base normalization is preserved exactly, not asymptotically. -/
theorem normalizedRadialEmbedding_one (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (heS : e.source = univ)
    (ha : (a : F.U n) = F.orbit z n) :
    N.normalizedRadialEmbedding n B e a 1 = 1 := by
  unfold normalizedRadialEmbedding
  rw [mul_one, e.left_inv (heS.symm ▸ mem_univ a), ha, N.base_one]

/-- The normalized inverse model is holomorphic on its ACTUAL source annulus. -/
theorem normalizedRadialEmbedding_mdifferentiableOn (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B)
    (heInv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (N.normalizedRadialEmbedding n B e a)
      (normalizedRadialDomain n B e a) := by
  have hm : MapsTo (fun ζ : ℂ => e a * ζ) (normalizedRadialDomain n B e a) e.target := fun _ hζ => hζ
  have hd : Differentiable ℂ (fun ζ : ℂ => e a * ζ) := (differentiable_const (e a)).mul differentiable_id
  have hmul : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun ζ : ℂ => e a * ζ) (normalizedRadialDomain n B e a) :=
    hd.differentiableOn.mdifferentiableOn
  have hinner := heInv.comp hmul hm
  have hpoint := (mdifferentiable_subtype_val B).comp_mdifferentiableOn hinner
  exact (N.holomorphic n).comp_mdifferentiableOn hpoint

/-- The same actual holomorphic map in ordinary complex differentiability
notation, ready for the existing classical normal-family API. -/
theorem normalizedRadialEmbedding_differentiableOn (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B)
    (heInv : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target) :
    DifferentiableOn ℂ (N.normalizedRadialEmbedding n B e a) (normalizedRadialDomain n B e a) := by
  intro ζ hζ
  have hm := (N.normalizedRadialEmbedding_mdifferentiableOn n B e a heInv ζ hζ).mdifferentiableAt
    ((normalizedRadialDomain n B e a).isOpen.mem_nhds hζ)
  exact hm.differentiableAt.differentiableWithinAt
/-- The actual normalized inverse embedding is univalent on its source. -/
theorem normalizedRadialEmbedding_injective (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (hea : e a ≠ 0) :
    InjOn (N.normalizedRadialEmbedding n B e a) (normalizedRadialDomain n B e a) := by
  intro ζ hζ ω hω heq
  have hpoint : (e.symm (e a * ζ) : F.U n) = (e.symm (e a * ω) : F.U n) :=
    (N.open_embedding n).injective heq
  have hsubpoint : e.symm (e a * ζ) = e.symm (e a * ω) := Subtype.ext hpoint
  exact mul_left_cancel₀ hea (e.symm.injOn hζ hω hsubpoint)

/-- Its image is the WHOLE given plane embedding of the actual enclosing
annulus, without loss of points or a guessed image-domain hypothesis. -/
theorem normalizedRadialEmbedding_image (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (hea : e a ≠ 0) (heS : e.source = univ) :
    (N.normalizedRadialEmbedding n B e a) '' (normalizedRadialDomain n B e a : Set ℂ) =
      N.embedding n '' (B : Set (F.U n)) := by
  apply Subset.antisymm
  · rintro w ⟨ζ, hζ, rfl⟩
    exact ⟨e.symm (e a * ζ), (e.symm (e a * ζ)).property, rfl⟩
  · rintro w ⟨x, hx, rfl⟩
    let x' : B := ⟨x, hx⟩
    refine ⟨e x' / e a, ?_, ?_⟩
    · change e a * (e x' / e a) ∈ e.target
      rw [mul_div_cancel₀ _ hea]
      exact e.map_source (heS.symm ▸ mem_univ x')
    · change N.embedding n (e.symm (e a * (e x' / e a))) = N.embedding n x
      rw [mul_div_cancel₀ _ hea, e.left_inv (heS.symm ▸ mem_univ x')]

/-- The omitted point required by the classical normal-family theorem is
proved for the ACTUAL normalized maps from source condition(b). -/
theorem normalizedRadialEmbedding_ne_zero (n : ℕ) (B : TopologicalSpace.Opens (F.U n))
    (e : OpenPartialHomeomorph B ℂ) (a : B) (ζ : ℂ) :
    N.normalizedRadialEmbedding n B e a ζ ≠ 0 := N.avoids_zero n _
end MCWDClassification.Prop52NormalizedPlaneData





