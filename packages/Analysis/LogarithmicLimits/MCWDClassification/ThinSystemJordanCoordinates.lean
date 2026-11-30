module
public import MCWDClassification.AnnularJordanCoordinateTail
public import MCWDClassification.AnnularSmallDeckSetup
public import MCWDClassification.ProjectedCoordinateFoliations
public import MCWDClassification.CoordinateLeafConnectedness

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Jordan contracting-coordinate leaves obtained from the preferred thin
system itself. This is the simple-closed-curve portion of Theorem 4.7;
annular-neighbourhood and modulus conclusions are not yet asserted. -/
theorem exists_eventually_jordan_descended_coordinates
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
      (u : ∀ n, C(F.U n, ℝ)),
      (∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧ Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c ∘ G n)) ∧
      (∀ n, ¬ ∃ v : ℂ, ∀ a, c (G n a) = v) ∧
      (∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im) ∧
      ∀ (K : Set unitDisc), IsCompact K → ∀ r R : ℝ,
        0 ≤ r → r < R → R < 1 → (∀ a ∈ K, (a : ℂ) ∈ ball (0 : ℂ) r) →
        ∀ᶠ n in atTop, ∀ a ∈ K,
          (D n).leaf ((P.cover n).projection a) =
            levelComponent (u n) ((P.cover n).projection a) ∧
          TauCeti.IsJordanCurve ((D n).leaf ((P.cover n).projection a)) ∧
          ∃ γ : discDeckGroup (P.cover n), ∃ β : C(Icc (0 : ℝ) 1, unitDisc),
            Injective β ∧ β ⟨0, by simp⟩ = a ∧ β ⟨1, by simp⟩ = γ.val.val a ∧
            (P.cover n).projection '' range β = (D n).leaf ((P.cover n).projection a) := by
  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, hm, N, e, hne, he, _, _⟩ :=
    P.exists_annular_small_deck_setup hF hthin
  obtain ⟨Ω, hΩ, hmodel⟩ : ∃ Ω : Set ℂ, Convex ℝ Ω ∧
      ConformallyConjugateToTranslations H Ω := by
    rcases hm with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, convex_halfSpace_im_gt 0, hh⟩
    · exact ⟨translationStrip height,
        (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt height), hh⟩
  obtain ⟨φ, ψ, hφ, hψ, hmφ, hmψ, hl, hr, htrans, hfull⟩ := hmodel
  let c : C(unitDisc, ℂ) := ⟨fun a => φ (a : ℂ),
    hφ.continuousOn.comp_continuous continuous_subtype_val (fun a => a.property)⟩
  have hchol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c := by
    intro a
    exact (hφ a a.property).differentiableAt.mdifferentiableAt.comp a
      (mdifferentiable_subtype_val unitDisc a)
  have hci : Injective c := by
    intro a b hab
    apply Subtype.ext
    have h := congrArg ψ hab
    change ψ (φ a) = ψ (φ b) at h
    simpa only [hl a a.property, hl b b.property] using h
  have hex (n : ℕ) : ∃ D : SingularAnalyticFoliation (F.U n), ∀ a,
      D.leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a := by
    apply exists_projected_coordinate_foliation (P.cover n) (c ∘ G n)
      (hchol.comp (hG n).1)
    · exact coordinate_comp_nonconstant c hci
        (⟨G n, (hG n).1.continuous⟩ : C(unitDisc, unitDisc)) (hG n).2.2.1
    · intro γ
      obtain ⟨t, htγ⟩ := htrans (Ψ n γ).val (Ψ n γ).property
      refine ⟨0, ?_⟩
      intro a
      change (φ (G n (γ.val.val a) : ℂ)).im = (φ (G n a : ℂ)).im + 0
      rw [hΨ n γ a, htγ (G n a)]
      simp
  choose D hD using hex
  have hexu (n : ℕ) : ∃ u : C(F.U n, ℝ),
      ∀ a, u ((P.cover n).projection a) = (c (G n a)).im := by
    exact (existsUnique_imaginary_coordinate_descent (P.cover n) H c
      ⟨G n, (hG n).1.continuous⟩ (Ψ n) (hΨ n)
      (fun γ => htrans γ.val γ.property)).exists
  choose u hu using hexu
  have hnon (n : ℕ) : ¬ ∃ v : ℂ, ∀ a, c (G n a) = v :=
    coordinate_comp_nonconstant c hci
      (⟨G n, (hG n).1.continuous⟩ : C(unitDisc, unitDisc)) (hG n).2.2.1
  refine ⟨G, H, c, D, u, (fun n => (hG n).2.2.2.1), hg, hchol, hci,
    (fun γ => htrans γ.val γ.property), ?_, hD,
    (fun n => hchol.comp (hG n).1), hnon, hu, ?_⟩
  · intro t
    obtain ⟨γ, hγ, htγ⟩ := hfull t
    exact ⟨⟨γ, hγ⟩, htγ⟩
  · intro K hK r R hr0 hrR hR hKr
    exact eventually_jordan_coordinate_leaves_of_deck_tail P.cover G (fun n => (hG n).1)
      ht H Ω hΩ φ ψ hφ.differentiableOn hψ.continuousOn hmφ hmψ hl hr htrans Ψ hΨ
      N e he (Eventually.of_forall hne) D hD u hu K hK hr0 hrR hR hKr

end MCWDClassification.PreferredDiscLift

