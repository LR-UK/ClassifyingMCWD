module
public import MCWDClassification.ModelSurfaceAnnularRegularNeighborhoods
public import MCWDClassification.ThinSystemJordanCoordinates
public import MCWDClassification.GrandOrbitCompactCancellation
public import MCWDClassification.CoverHarmonicDescent

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Model data retained from the construction, so subsequent annulus results
use the very same coordinate as the descended harmonic potential. -/
structure AnnularCoordinateData
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
    (c : C(unitDisc, ℂ)) where
  holomorphic : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n)
  limit_identity : TendstoLocallyUniformly G id atTop
  domain : Set ℂ
  domain_model : domain = translationHalfPlane ∨ ∃ h : ℝ, domain = translationStrip h
  forward : ℂ → ℂ
  inverse : ℂ → ℂ
  forward_continuous : ContinuousOn forward (ball (0 : ℂ) 1)
  inverse_continuous : ContinuousOn inverse domain
  forward_maps : MapsTo forward (ball (0 : ℂ) 1) domain
  inverse_maps : MapsTo inverse domain (ball (0 : ℂ) 1)
  left_inverse : ∀ a ∈ ball (0 : ℂ) 1, inverse (forward a) = a
  right_inverse : ∀ a ∈ domain, forward (inverse a) = a
  coordinate_eq : ∀ a : unitDisc, forward (a : ℂ) = c a
  translations : ∀ γ ∈ H, ∃ t : ℝ, ∀ a : unitDisc,
    forward (γ.val a : ℂ) = forward (a : ℂ) + (t : ℂ)
  hom : ∀ n, discDeckGroup (P.cover n) →* H
  equivariant : ∀ n γ a, G n (γ.val.val a) = (hom n γ).val.val (G n a)
  cutoff : ℕ
  deck : ∀ n, discDeckGroup (P.cover (n + cutoff))
  deck_nonidentity : ∀ n, deck n ≠ 1
  deck_limit : Tendsto (fun n => (deck n).val) atTop (𝓝 1)

/-- The preferred thin system itself supplies descended coordinates and
common open neighbourhoods of the whole leaves through every compact disc
seed. The finite prefix before nontrivial deck maps exist is removed explicitly. -/
theorem exists_descended_coordinates_with_regular_neighborhoods_with_model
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
      Nonempty (AnnularCoordinateData P G H c) ∧
      ∀ K : Set unitDisc, IsCompact K → ∀ᶠ n in atTop,
        ∃ W : Set (F.U n), IsOpen W ∧
          (∀ a ∈ K,
            (D n).leaf ((P.cover n).projection a) = levelComponent (u n) ((P.cover n).projection a) ∧
            TauCeti.IsJordanCurve ((D n).leaf ((P.cover n).projection a)) ∧
            levelComponent (u n) ((P.cover n).projection a) ⊆ W) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
      ∀ x ∈ W,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, Ψ, hG, ht, hg, hΨ, hm, N, e, hne, he, _, _⟩ :=
    P.exists_annular_small_deck_setup hF hthin
  obtain ⟨Ω, hΩmodel, hmodel⟩ : ∃ Ω : Set ℂ,
      (Ω = translationHalfPlane ∨ ∃ h : ℝ, Ω = translationStrip h) ∧
      ConformallyConjugateToTranslations H Ω := by
    rcases hm with hh | ⟨height, _, hh⟩
    · exact ⟨translationHalfPlane, Or.inl rfl, hh⟩
    · exact ⟨translationStrip height, Or.inr ⟨height, rfl⟩, hh⟩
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
  have hexD (n : ℕ) : ∃ D : SingularAnalyticFoliation (F.U n), ∀ a,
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
  choose D hD using hexD
  have hexu (n : ℕ) : ∃ u : C(F.U n, ℝ),
      ∀ a, u ((P.cover n).projection a) = (c (G n a)).im := by
    exact (existsUnique_imaginary_coordinate_descent (P.cover n) H c
      ⟨G n, (hG n).1.continuous⟩ (Ψ n) (hΨ n)
      (fun γ => htrans γ.val γ.property)).exists
  choose u hu using hexu
  have hh (n : ℕ) : RiemannDynamics.MHarmonicOn (u n) univ :=
    mharmonicOn_of_cover_imaginary_descent (P.cover n) (c ∘ G n)
      (hchol.comp (hG n).1) (u n) (hu n)
  have hnon (n : ℕ) : ¬ ∃ v : ℂ, ∀ a, c (G n a) = v :=
    coordinate_comp_nonconstant c hci
      (⟨G n, (hG n).1.continuous⟩ : C(unitDisc, unitDisc)) (hG n).2.2.1
  refine ⟨G, H, c, D, u, (fun n => (hG n).2.2.2.1), hg, hchol, hci,
    (fun γ => htrans γ.val γ.property), ?_, hD,
    (fun n => hchol.comp (hG n).1), hnon, hu, ?_, ?_⟩
  · intro t
    obtain ⟨γ, hγ, htγ⟩ := hfull t
    exact ⟨⟨γ, hγ⟩, htγ⟩
  · exact ⟨{
      holomorphic := fun n => (hG n).1
      limit_identity := ht
      domain := Ω
      domain_model := hΩmodel
      forward := φ
      inverse := ψ
      forward_continuous := hφ.continuousOn
      inverse_continuous := hψ.continuousOn
      forward_maps := hmφ
      inverse_maps := hmψ
      left_inverse := hl
      right_inverse := hr
      coordinate_eq := fun _ => rfl
      translations := htrans
      hom := Ψ
      equivariant := hΨ
      cutoff := N
      deck := e
      deck_nonidentity := hne
      deck_limit := he }⟩
  · intro K hK
    have htN : TendstoLocallyUniformly (fun n => G (n + N)) id atTop := by
      intro v hv a
      obtain ⟨s, hsa, hs⟩ := ht v hv a
      exact ⟨s, hsa, (tendsto_add_atTop_nat N).eventually hs⟩
    obtain ⟨W, hW⟩ := exists_model_surface_annular_regular_neighborhoods
      (fun n => P.cover (n + N)) (fun n => G (n + N))
      (fun n => (hG (n + N)).1) htN H Ω hΩmodel φ ψ
      hφ.differentiableOn hψ.continuousOn hmφ hmψ hl hr htrans
      (fun n => Ψ (n + N)) (fun n => hΨ (n + N)) e he
      (Eventually.of_forall hne) (fun n => (u (n + N) : F.U (n + N) → ℝ))
      (fun n => hu (n + N)) (fun n x => hh (n + N) x (mem_univ x)) K hK
    have hWoriginal : ∀ᶠ n in atTop, ∃ W : Set (F.U n), IsOpen W ∧
        (∀ a ∈ K, levelComponent (u n) ((P.cover n).projection a) ⊆ W) ∧
        (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
      ∀ x ∈ W,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hW
      refine eventually_atTop.mpr ⟨n₀ + N, ?_⟩
      intro n hn
      have hN : N ≤ n := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + N := ⟨n - N, (Nat.sub_add_cancel hN).symm⟩
      subst n
      exact ⟨W k, hn₀ k (by omega)⟩
    obtain ⟨s, hs, hKs⟩ := compact_disc_norm_bound K hK
    let r := (max 0 s + 1) / 2
    let R := (r + 1) / 2
    have hm : max 0 s < 1 := max_lt zero_lt_one hs
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_left (0 : ℝ) s]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hrR : r < R := by dsimp [R]; linarith
    have hR : R < 1 := by dsimp [R]; linarith
    have hKr : ∀ a ∈ K, (a : ℂ) ∈ ball (0 : ℂ) r := by
      intro a ha
      apply mem_ball_zero_iff.mpr
      have hb := hKs a ha
      dsimp [r]
      linarith [le_max_right (0 : ℝ) s]
    have hΩ : Convex ℝ Ω := by
      rcases hΩmodel with rfl | ⟨h, rfl⟩
      · exact convex_halfSpace_im_gt 0
      · exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
    have hjordan := eventually_jordan_coordinate_leaves_of_deck_tail P.cover G
      (fun n => (hG n).1) ht H Ω hΩ φ ψ hφ.differentiableOn hψ.continuousOn
      hmφ hmψ hl hr htrans Ψ hΨ N e he (Eventually.of_forall hne)
      D hD u hu K hK hr0 hrR hR hKr
    filter_upwards [hWoriginal, hjordan] with n hn hj
    obtain ⟨W, hWo, hleaves, hlevels, hcharts⟩ := hn
    refine ⟨W, hWo, ?_, hlevels, hcharts⟩
    intro a ha
    exact ⟨(hj a ha).1, (hj a ha).2.1, hleaves a ha⟩



/-- Compatibility interface for consumers needing only regular neighbourhoods. -/
theorem exists_descended_coordinates_with_regular_neighborhoods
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
      ∀ K : Set unitDisc, IsCompact K → ∀ᶠ n in atTop,
        ∃ W : Set (F.U n), IsOpen W ∧
          (∀ a ∈ K,
            (D n).leaf ((P.cover n).projection a) = levelComponent (u n) ((P.cover n).projection a) ∧
            TauCeti.IsJordanCurve ((D n).leaf ((P.cover n).projection a)) ∧
            levelComponent (u n) ((P.cover n).projection a) ⊆ W) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
      ∀ x ∈ W,
        fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
  obtain ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, _, hn⟩ :=
    P.exists_descended_coordinates_with_regular_neighborhoods_with_model hF hthin
  exact ⟨G, H, c, D, u, hG, hg, hc, hi, ht, hf, hD, hhol, hnon, hu, hn⟩

end MCWDClassification.PreferredDiscLift
