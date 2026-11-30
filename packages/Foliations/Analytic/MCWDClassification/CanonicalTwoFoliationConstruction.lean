module
public import MCWDClassification.TwoFoliationFullConstruction

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The constructed foliation families are independent of every admissible
choice of base point, preferred lift, limit maps and translation coordinate.
The statement retains the upstairs construction and forward leaf maps. -/
theorem exists_choice_independent_two_foliation_sequences
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (Ψ : ∀ n, discDeckGroup (P.cover n) →* H),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop ∧
        G k = G (k + 1) ∘ P.map k) ∧
      TendstoLocallyUniformly G id atTop ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H ∧
      (∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a)) ∧
    ∃ (φ : C(unitDisc, ℂ))
      (C L : ∀ n, SingularAnalyticFoliation (F.U n))
      (Cu Lu : ℕ → SingularAnalyticFoliation unitDisc),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ n,
        (∀ a, (Cu n).leaf a = levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (Lu n).leaf a = levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ (γ : discDeckGroup (P.cover n)) a,
          γ.val.val '' (Cu n).leaf a = (Cu n).leaf (γ.val.val a) ∧
          γ.val.val '' (Lu n).leaf a = (Lu n).leaf (γ.val.val a)) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Cu n).leaf a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) = (P.cover n).projection '' (Lu n).leaf a) ∧
        (∀ a, (C n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x)))) ∧
      ∀ (w : F.U 0) (Q : PreferredDiscLift F w)
        (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
        (ψ : unitDisc → ℂ) (D K : ∀ n, SingularAnalyticFoliation (F.U n)),
        (∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate Q.map k n) (J k) atTop) →
        EventuallyGeometricallyConverges
          (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ → Injective ψ →
        (∀ γ : B, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ t : ℝ, ∃ γ : B, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ)) →
        (∀ n a, (D n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).im) a) →
        (∀ n a, (K n).leaf ((Q.cover n).projection a) =
          (Q.cover n).projection '' levelComponent (fun b => (ψ (J n b)).re) a) →
        ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by
  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, Cu, Lu, hφ, hinj, htrans, hfull, hfol⟩ :=
    exists_two_foliation_sequences_with_descent F z P hF hthin
  refine ⟨G, H, Ψ, hG, ht, hg, hΨ, φ, C, L, Cu, Lu,
    hφ, hinj, htrans, hfull, hfol, ?_⟩
  intro w Q J B ψ D K hJ hB hψ hiψ htψ hfψ hD hK
  exact two_foliation_sequences_choice_independent P Q G J
    (fun k a => (hG k).2.2.2.1.tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
    (fun k a => (hJ k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
    H B hg hB φ ψ hφ hψ hinj hiψ htrans hfull htψ hfψ C L D K
    (fun n => (hfol n).2.2.2.2.2.1)
    (fun n => (hfol n).2.2.2.2.2.2.1) hD hK

end MCWDClassification
