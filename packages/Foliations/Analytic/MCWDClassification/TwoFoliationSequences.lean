module
public import MCWDClassification.LimitMapFoliationDescent
public import MCWDClassification.HarmonicSequenceConstruction
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Both surface foliation families, with one common translation coordinate
and compatible forward leaf mapping at every time. The translation
classification is explicit; choice independence and onto-image claims are
not included in this intermediate construction. -/
theorem exists_two_foliation_sequences_of_limit_data
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hconj : ConformallyConjugateToTranslations H Ω)
    (G : ℕ → unitDisc → unitDisc)
    (hGhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (hGn : ∀ n, ¬ ∃ a : unitDisc, ∀ x, G n x = a)
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hG : ∀ n γ x, G n (γ.val.val x) = (Ψ n γ).val.val (G n x))
    (hrec : ∀ n x, G n x = G (n + 1) (P.map n x)) :
    ∃ (φ : C(unitDisc, ℂ))
      (C L : ∀ n, SingularAnalyticFoliation (F.U n)),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ ∧ Injective φ ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, φ (γ.val.val a) = φ a + (t : ℂ)) ∧
      ∀ n,
        (∀ a, (C n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
        (∀ a, (L n).leaf ((P.cover n).projection a) =
          (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) ∧
        (∀ x, MapsTo (F.map n) ((C n).leaf x) ((C (n + 1)).leaf (F.map n x))) ∧
        (∀ x, MapsTo (F.map n) ((L n).leaf x) ((L (n + 1)).leaf (F.map n x))) := by
  obtain ⟨φ, hφhol, hφinj, hφmap, hφtrans, hφfull⟩ :=
    exists_full_holomorphic_translation_coordinate H Ω hconj
  have hex (n : ℕ) : ∃ C L : SingularAnalyticFoliation (F.U n),
      (∀ a, C.leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a) ∧
      (∀ a, L.leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a) := by
    apply exists_projected_coordinate_foliations (P.cover n) (φ ∘ G n)
      (hφhol.comp (hGhol n))
    · exact coordinate_comp_nonconstant φ hφinj
        (⟨G n, (hGhol n).continuous⟩ : C(unitDisc, unitDisc)) (hGn n)
    · intro γ
      obtain ⟨t, ht⟩ := hφtrans (Ψ n γ)
      refine ⟨t, ?_⟩
      intro a
      dsimp only [comp_apply]
      rw [hG n γ a, ht (G n a)]
  choose C L hC hL using hex
  refine ⟨φ, C, L, hφhol, hφinj, hφtrans, hφfull, ?_⟩
  intro n
  refine ⟨hC n, hL n, ?_, ?_⟩
  · exact mapsTo_projected_coordinate_leaf (P.cover n) (P.cover (n + 1))
      (fun a => (φ (G n a)).im) (fun a => (φ (G (n + 1) a)).im)
      (P.map n) (F.map n) (P.holomorphic n).continuous
      (fun a => congrArg (fun b => (φ b).im) (hrec n a))
      (fun a => congrFun (P.intertwines n) a)
      (C n) (C (n + 1)) (hC n) (hC (n + 1))
  · exact mapsTo_projected_coordinate_leaf (P.cover n) (P.cover (n + 1))
      (fun a => (φ (G n a)).re) (fun a => (φ (G (n + 1) a)).re)
      (P.map n) (F.map n) (P.holomorphic n).continuous
      (fun a => congrArg (fun b => (φ b).re) (hrec n a))
      (fun a => congrFun (P.intertwines n) a)
      (L n) (L (n + 1)) (hL n) (hL (n + 1))

end MCWDClassification
