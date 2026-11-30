module
public import MCWDClassification.Prop52ExpandingAnnulusHolomorphicLimit
public import MCWDClassification.Prop52NormalizedAnnularNonconstancy
public import MCWDClassification.Prop52PuncturedPlaneClassification

/-! Classification of the actual normalized annular limit. The hypotheses
refer to the approximating embeddings, their actual limit, and marked-set
separation; finiteness, holomorphy, injectivity and nonconstancy are proved. -/
@[expose] public section
open Set Filter Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- Every normalized marked annular limit is the identity or inversion on
the punctured plane. Both have unit modulus on the marked unit circle. -/
theorem normalized_spherical_limit_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (hnorm : ∀ n, f n 1 = 1)
    (g : C(({0}ᶜ : Set ℂ), (OnePoint ℂ)))
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
      ((f n z : ℂ) : (OnePoint ℂ))) g atTop)
    {K : Set ({0}ᶜ : Set ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hsep : ∀ᶠ n in atTop,
      (0 : ℂ) ∈ TauCeti.filledHull ((fun z : ({0}ᶜ : Set ℂ) => f n z) '' K)) :
    (∀ z : ({0}ᶜ : Set ℂ), g z = ((z : ℂ) : (OnePoint ℂ))) ∨
      (∀ z : ({0}ᶜ : Set ℂ), g z = (((z : ℂ)⁻¹ : ℂ) : (OnePoint ℂ))) := by
  classical
  let oneStar : ({0}ᶜ : Set ℂ) := ⟨1, by simp⟩
  have hnc := nonconstant_limit_of_normalization_filledHull_separation
    g hconv oneStar hnorm hK hKne hsep
  have hfinite := finite_nonzero_limit_expanding_annuli f r a b R hr hR hat hbt hf hne
    g hconv hnc
  have hread (z : ({0}ᶜ : Set ℂ)) : ((chartFiniteMap (g z) : ℂ) : (OnePoint ℂ)) = g z := by
    cases he : g z with
    | infty => exact ((hfinite z).2 he).elim
    | coe v => rfl
  have hchart : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z)
      (fun z => chartFiniteMap (g z)) atTop := by
    simpa only [chartFiniteMap] using finiteChart_locallyUniform_on_punctured_plane
      (F := fun n z => ((f n z : ℂ) : (OnePoint ℂ))) g hconv (fun z => (hfinite z).2)
  have hncC : ∀ p : ℂ, ¬ ∀ z, chartFiniteMap (g z) = p := by
    intro p hp
    apply hnc (p : (OnePoint ℂ))
    intro z
    rw [← hread z, hp z]
  have hiG := injective_limit_expanding_annuli f r a b R hr hR hat hbt hf hi
    (fun z => chartFiniteMap (g z)) hchart hncC
  let G : ℂ → ℂ := fun z => if hz : z ≠ 0 then chartFiniteMap (g ⟨z, hz⟩) else 0
  have hGz (z : ({0}ᶜ : Set ℂ)) : G z = chartFiniteMap (g z) := by
    dsimp only [G]
    split_ifs with hz
    · rfl
    · exact (hz z.2).elim
  have hGc : G ∘ (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) =
      fun z => chartFiniteMap (g z) := funext hGz
  have hFG : TendstoLocallyUniformlyOn f G atTop ({0}ᶜ : Set ℂ) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hGc]
    exact hchart
  have hGD := differentiableOn_limit_expanding_annuli f r a b R hr hR hat hbt hf hFG
  have hGI : InjOn G ({0}ᶜ : Set ℂ) := by
    intro x hx y hy hxy
    have he : chartFiniteMap (g ⟨x, hx⟩) = chartFiniteMap (g ⟨y, hy⟩) := by
      rw [← hGz, ← hGz]
      exact hxy
    exact congrArg Subtype.val (hiG he)
  have hGne : ∀ z, z ≠ 0 → G z ≠ 0 := by
    intro z hz he
    apply (hfinite ⟨z, hz⟩).1
    rw [← hread]
    exact congrArg (fun v : ℂ => (v : (OnePoint ℂ))) ((hGz ⟨z, hz⟩).symm.trans he)
  have hG1 : G 1 = 1 := by
    apply tendsto_nhds_unique (hFG.tendsto_at (by simp : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ)))
    simpa only [hnorm] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 (1 : ℂ)))
  rcases normalized_univalent_nonvanishing_punctured_plane_classification G hGD hGI hGne hG1 with h | h
  · exact Or.inl (fun z => by rw [← hread z, ← hGz z, h z z.2])
  · exact Or.inr (fun z => by rw [← hread z, ← hGz z, h z z.2])

end MCWDClassification

