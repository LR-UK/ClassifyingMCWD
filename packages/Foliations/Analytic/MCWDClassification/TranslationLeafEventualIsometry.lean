module
public import MCWDClassification.ConstructedLeafEventualIsometry
public import MCWDClassification.HolomorphicCoordinateAffine
public import MCWDClassification.FoliationCoordinateChanges

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The model-coordinate criterion applies to any full holomorphic
translation coordinate for the same group, by the paper's affine
coordinate-independence argument. -/
theorem PreferredDiscLift.eventually_constant_iff_same_translation_perpendicular_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (hcompat : ∀ k, G k = G (k + 1) ∘ P.map k)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (φ : unitDisc → ℂ)
    (hmodel : (∃ q : Circle, φ = fun v : unitDisc => boundaryCayley q v) ∨
      ∃ (q : Circle) (r : ℝ), φ = fun v : unitDisc => boundaryStrip q r v)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ v, φ (γ.val.val v) = φ v + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ v, φ (γ.val.val v) = φ v + (t : ℂ))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (ψ : unitDisc → ℂ)
    (hψhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ) (hψinj : Injective ψ)
    (hψtrans : ∀ γ : H, ∃ t : ℝ, ∀ v, ψ (γ.val.val v) = ψ v + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : H, ∀ v, ψ (γ.val.val v) = ψ v + (t : ℂ))
    (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (ψ (G n b)).re) a)
    (hF : F.InfinitesimallyEventuallyIsometric) (x y : F.U 0) :
    (∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n) := by
  obtain ⟨r, c, hr, hc⟩ := disc_holomorphic_affine_of_imaginary_levels φ ψ hφhol hψhol
    (by
      rintro ⟨c, hconst⟩
      obtain ⟨γ, hγ⟩ := hfull 1
      have h := congrArg Complex.re (hγ discZero)
      simp only [hconst, Complex.add_re, Complex.ofReal_re] at h
      linarith)
    (fun a b => (imaginary_eq_iff_translation_orbit H φ hφinj htrans hfull a b).trans
      (imaginary_eq_iff_translation_orbit H ψ hψinj hψtrans hψfull a b).symm)
  have hmodelleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a := by
    intro n a
    rw [hleaf n a]
    have he := levelComponent_eq_of_nonzero_affine
      (fun b => (φ (G n b)).re) (fun b => (ψ (G n b)).re) r c.re hr
      (fun b => by simp [hc (G n b), Complex.mul_re]) a
    rw [he]
  exact P.eventually_constant_iff_same_model_perpendicular_leaf G hlim hcompat H hgroups
    Ψ hequiv φ hmodel htrans hfull C hmodelleaf hF x y

end MCWDClassification
