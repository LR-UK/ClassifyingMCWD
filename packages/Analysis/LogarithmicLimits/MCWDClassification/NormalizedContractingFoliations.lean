module
public import MCWDClassification.HarmonicFoliationSequence
public import MCWDClassification.ShiftedHarmonicContraction

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Equal level relations have exactly the same connected level components. -/
theorem levelComponent_eq_of_same_levels {X : Type*} [TopologicalSpace X]
    (u v : X → ℝ) (h : ∀ x y, u x = u y ↔ v x = v y) (x : X) :
    levelComponent u x = levelComponent v x := by
  unfold levelComponent
  congr 1
  ext y
  exact h y x

/-- Transfer the analytic foliation constructed in the paper to any sequence
with the same orbit levels, including the normalized sequence. Contraction
and forward leaf mapping hold for these very same foliations. -/
theorem exists_contracting_foliations_for_orbit_levels
    (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut)
    (hmodels : ConformallyConjugateToTranslations H translationHalfPlane ∨
      ∃ height : ℝ, 0 < height ∧ ConformallyConjugateToTranslations H (translationStrip height))
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop)
    (Ψ : ∀ n, discDeckGroup (L.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (L.map n x))
    (u : ∀ n, F.U n → ℝ)
    (hl : ∀ n a b, u n ((L.cover n).projection a) = u n ((L.cover n).projection b) ↔
      ∃ γ : H, γ.val.val (G n a) = G n b) :
    ∃ C : ∀ n, SingularAnalyticFoliation (F.U n),
      (∀ n x, (C n).leaf x = levelComponent (u n) x) ∧
      (∀ n x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
      ∀ k a x y, x ∈ (C k).leaf a → y ∈ (C k).leaf a →
        Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0) := by
  obtain ⟨v, C, hv⟩ := exists_harmonic_foliation_sequence
    F z L H hmodels G hGhol hGn Ψ hG hrec
  have he (n : ℕ) (x y : F.U n) : v n x = v n y ↔ u n x = u n y := by
    obtain ⟨a, rfl⟩ := (L.cover n).surjective x
    obtain ⟨b, rfl⟩ := (L.cover n).surjective y
    exact ((hv n).2.2.2.1 a b).trans (hl n a b).symm
  have hc (n : ℕ) (x : F.U n) : (C n).leaf x = levelComponent (u n) x :=
    ((hv n).2.2.2.2.2.1 x).trans
      (levelComponent_eq_of_same_levels (v n) (u n) (he n) x)
  refine ⟨C, hc, ?_, ?_⟩
  · intro n
    exact (hv n).2.2.2.2.2.2.1
  · exact L.level_foliations_contract_at_every_time G hlim H hgroups u hl C hc

end MCWDClassification
