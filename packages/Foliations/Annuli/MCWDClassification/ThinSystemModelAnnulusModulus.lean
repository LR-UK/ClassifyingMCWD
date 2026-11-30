module
public import MCWDClassification.ThinSystemClosedBandComponents
public import MCWDClassification.DownstairsIntrinsicModulusSequence
public import Mathlib.Analysis.Complex.Convex
public import MCWDClassification.DiscCoordinateCompactCriterion
public import MCWDClassification.ThinSystemSaturationCoverings

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Equal descended heights of compactly controlled lifts eventually
belong to the same connected downstairs leaf. This uses the existing
uniform disc-leaf criterion, not merely equality of scalar levels. -/
theorem eventually_same_descended_leaf_on_closedDisc
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {r : ℝ} (hr : r < 1) :
    ∀ᶠ n in atTop, ∀ a b : unitDisc,
      ‖(a : ℂ)‖ ≤ r → ‖(b : ℂ)‖ ≤ r →
      u n ((P.cover n).projection a) = u n ((P.cover n).projection b) →
      (P.cover n).projection b ∈ levelComponent (u n) ((P.cover n).projection a) := by
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]
      exact convex_halfSpace_im_gt 0
    · rw [heq]
      exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hleaf := disc_maps_eventually_leaf_iff_coordinate G A.holomorphic A.limit_identity
    A.domain hconvex A.forward A.inverse A.forward_continuous A.forward_maps
    A.inverse_continuous A.inverse_maps A.left_inverse A.right_inverse hr
  filter_upwards [hleaf] with n hn
  intro a b ha hb heq
  let v : unitDisc → ℝ := fun x => (c (G n x)).im
  have hcoord : (fun x : unitDisc => Complex.imCLM.toLinearMap
      (A.forward (G n x : ℂ))) = v := by
    funext x
    rw [A.coordinate_eq]
    rfl
  have heq' : Complex.imCLM.toLinearMap (A.forward (G n a : ℂ)) =
      Complex.imCLM.toLinearMap (A.forward (G n b : ℂ)) := by
    change (A.forward (G n a : ℂ)).im = (A.forward (G n b : ℂ)).im
    simpa only [A.coordinate_eq, hu] using heq
  have hmem := (hn Complex.imCLM.toLinearMap a b ha hb).mpr heq'
  rw [hcoord] at hmem
  exact mapsTo_levelComponent v (u n) (P.cover n).projection
    (P.cover n).holomorphic.continuous (fun x => (hu n x).symm) a hmem

/-- A compactly bounded lift at any height attained by K eventually
projects into the exact whole-leaf saturation of the orbit image of K. -/
theorem eventually_bounded_lifts_mem_orbit_saturation
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (K : Set (F.U 0)) (hK : IsCompact K)
    (hleaves : ∀ᶠ n in atTop, ∀ x ∈ K,
      (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n))
    {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, ∀ b : unitDisc, ‖(b : ℂ)‖ ≤ s →
      u n ((P.cover n).projection b) ∈ (u 0) '' K →
      (P.cover n).projection b ∈ (D n).saturation ((fun x => F.orbit x n) '' K) := by
  obtain ⟨B, hB, hcover⟩ := P.exists_uniform_disc_cover_of_compact_orbits K hK
  let L : Set unitDisc := {a | RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) ≤ B}
  have hL : IsCompact L := disc_sublevel_isCompact discZero B
  obtain ⟨r, hr, hbound⟩ := compact_disc_norm_bound L hL
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  have hcomp := A.eventually_same_descended_leaf_on_closedDisc u hu
    (max_lt hr hs)
  filter_upwards [hcomp, hleaves] with n hn hleaf
  intro b hb hheight
  obtain ⟨x, hx, hxb⟩ := hheight
  obtain ⟨a, ha, hax⟩ := hcover n (mem_image_of_mem (fun x => F.orbit x n) hx)
  have haL : a ∈ L := (show RiemannDynamics.hyperbolicDistDisk 0 (a : ℂ) < B from ha).le
  have heq : u n ((P.cover n).projection a) = u n ((P.cover n).projection b) := by
    rw [hax, hvalue]
    exact hxb
  have hsame := hn a b ((hbound a haL).trans (le_max_left r s))
    (hb.trans (le_max_right r s)) heq
  rw [hax] at hsame
  refine ⟨F.orbit x n, mem_image_of_mem (fun x => F.orbit x n) hx, ?_⟩
  rw [hleaf x hx]
  exact hsame

/-- Endpoint heights attained by the retained coordinate give a compact
rectangle inside its strip or half-plane, with exactly those vertical bounds. -/
theorem exists_rectangle_for_height_endpoints
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    {l r : ℝ} (_hlr : l < r)
    (hl : ∃ x, (c x).im = l) (hr : ∃ x, (c x).im = r) :
    ∃ S : Set ℂ, IsCompact S ∧ Convex ℝ S ∧ S ⊆ A.domain ∧
      interior S = {w : ℂ | -1 < w.re ∧ w.re < 1 ∧ l < w.im ∧ w.im < r} := by
  let S : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc l r
  have hcompact : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hconvex : Convex ℝ S :=
    ((convex_halfSpace_re_ge (-1)).inter (convex_halfSpace_re_le 1)).inter
      ((convex_halfSpace_im_ge l).inter (convex_halfSpace_im_le r))
  have him (x : unitDisc) : c x ∈ A.domain := by
    rw [← A.coordinate_eq]
    exact A.forward_maps x.property
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  have hsubset : S ⊆ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · intro w hw
      have hpos := him x
      rw [heq] at hpos ⊢
      change 0 < (c x).im at hpos
      change 0 < w.im
      exact (hx ▸ hpos).trans_le hw.2.1
    · intro w hw
      have hlow := him x
      have hhigh := him y
      rw [heq] at hlow hhigh ⊢
      change 0 < (c x).im ∧ (c x).im < h at hlow
      change 0 < (c y).im ∧ (c y).im < h at hhigh
      change 0 < w.im ∧ w.im < h
      exact ⟨(hx ▸ hlow.1).trans_le hw.2.1, hw.2.2.trans_lt (hy ▸ hhigh.2)⟩
  refine ⟨S, hcompact, hconvex, hsubset, ?_⟩
  rw [show S = Icc (-1 : ℝ) 1 ×ℂ Icc l r from rfl,
    Complex.interior_reProdIm, interior_Icc, interior_Icc]
  ext w
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨h₁, h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

/-- Apply annulus modulus divergence to the same model coordinate retained
by the exact closed leaf-saturation construction. The finite deck prefix is
removed explicitly, rather than assuming early nontrivial deck groups. -/
theorem exists_annulus_modulus_sequence_with_bounded_seeds
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ A.domain)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r})
    (hlr : l < r) :
    ∃ seedRadius : ℝ, 0 < seedRadius ∧ seedRadius < 1 ∧
    ∃ (V : ℕ → Set unitDisc) (q : ℕ → unitDisc)
      (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (∀ n, V n ⊆ {x : unitDisc | ‖(x : ℂ)‖ < seedRadius}) ∧
      (∀ᶠ n in atTop, q n ∈ V n ∧
        (fun x => c (G (n + A.cutoff) x)) '' V n = interior S ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r)
          ((P.cover (n + A.cutoff)).projection (q n)) ∧
        IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  have hlim : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv x
    obtain ⟨s, hsx, hs⟩ := A.limit_identity v hv x
    exact ⟨s, hsx, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  have hconvex : Convex ℝ A.domain := by
    rcases A.domain_model with heq | ⟨h, heq⟩
    · rw [heq]
      exact convex_halfSpace_im_gt 0
    · rw [heq]
      exact (convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt h)
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun x : unitDisc => A.forward (x : ℂ)) := by
    have heq : (fun x : unitDisc => A.forward (x : ℂ)) = c :=
      funext A.coordinate_eq
    rw [heq]
    exact hc
  have hdescent (n : ℕ) (x : unitDisc) :
      u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection x) =
        (A.forward (G (n + A.cutoff) x : ℂ)).im := by
    rw [A.coordinate_eq]
    exact hu _ _
  obtain ⟨seedRadius, hseed0, hseed1, V, q, B, hseed, hb, ht⟩ := exists_downstairs_annulus_sequence_intrinsic_modulus_with_bounded_seeds
    (fun n => P.cover (n + A.cutoff)) (fun n => G (n + A.cutoff))
    (fun n => A.holomorphic (n + A.cutoff)) hlim H A.domain hconvex
    A.forward A.inverse A.forward_continuous A.inverse_continuous
    A.forward_maps A.inverse_maps A.left_inverse A.right_inverse A.translations
    (fun n => A.hom (n + A.cutoff)) (fun n => A.equivariant (n + A.cutoff))
    A.deck A.deck_limit (Eventually.of_forall A.deck_nonidentity)
    (fun n => (u (n + A.cutoff) : F.U (n + A.cutoff) → ℝ)) hdescent
    S hS hSc hSΩ a b l r hab hrect hlr hhol
    (fun n => (u (n + A.cutoff)).continuous)
  refine ⟨seedRadius, hseed0, hseed1, V, q, B, hseed, ?_, ht⟩
  filter_upwards [hb] with n hn
  simpa only [A.coordinate_eq, Set.preimage, Set.mem_Ioo] using hn


theorem exists_annulus_modulus_sequence
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ A.domain)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r})
    (hlr : l < r) :
    ∃ (V : ℕ → Set unitDisc) (q : ℕ → unitDisc)
      (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (∀ᶠ n in atTop, q n ∈ V n ∧
        (fun x => c (G (n + A.cutoff) x)) '' V n = interior S ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r)
          ((P.cover (n + A.cutoff)).projection (q n)) ∧
        IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨seedRadius, hseed0, hseed1, V, q, B, hseed, hb, ht⟩ :=
    A.exists_annulus_modulus_sequence_with_bounded_seeds hc u hu
      S hS hSc hSΩ a b l r hab hrect hlr
  exact ⟨V, q, B, hb, ht⟩

/-- The actual downstairs height interval supplies both endpoint values,
so no rectangle or model-domain margin is an additional hypothesis. -/
theorem exists_annulus_modulus_sequence_of_height_image_with_bounded_seeds
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set (F.U 0)) {l r : ℝ} (hlr : l < r)
    (himage : (u 0) '' K = Icc l r) :
    ∃ seedRadius : ℝ, 0 < seedRadius ∧ seedRadius < 1 ∧
    ∃ (q : ℕ → unitDisc) (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (∀ᶠ n in atTop, ‖(q n : ℂ)‖ ≤ seedRadius ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r)
          ((P.cover (n + A.cutoff)).projection (q n)) ∧
        IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  have endpoint (t : ℝ) (ht : t ∈ Icc l r) : ∃ x, (c x).im = t := by
    rw [← himage] at ht
    obtain ⟨y, hy, hyt⟩ := ht
    obtain ⟨x, rfl⟩ := (P.cover 0).surjective y
    exact ⟨G 0 x, (hu 0 x).symm.trans hyt⟩
  obtain ⟨S, hS, hSc, hSΩ, hrect⟩ := A.exists_rectangle_for_height_endpoints hlr
    (endpoint l ⟨le_rfl, hlr.le⟩) (endpoint r ⟨hlr.le, le_rfl⟩)
  obtain ⟨seedRadius, hseed0, hseed1, V, q, B, hseed, hb, ht⟩ := A.exists_annulus_modulus_sequence_with_bounded_seeds hc u hu
    S hS hSc hSΩ (-1) 1 l r (by norm_num) hrect hlr
  refine ⟨seedRadius, hseed0, hseed1, q, B, ?_, ht⟩
  filter_upwards [hb] with n hn
  exact ⟨(hseed n hn.1).le, hn.2.2⟩


theorem exists_annulus_modulus_sequence_of_height_image
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set (F.U 0)) {l r : ℝ} (hlr : l < r)
    (himage : (u 0) '' K = Icc l r) :
    ∃ (q : ℕ → unitDisc) (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (∀ᶠ n in atTop,
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r)
          ((P.cover (n + A.cutoff)).projection (q n)) ∧
        IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨seedRadius, hseed0, hseed1, q, B, hb, ht⟩ :=
    A.exists_annulus_modulus_sequence_of_height_image_with_bounded_seeds hc u hu K hlr himage
  exact ⟨q, B, hb.mono (fun n hn => hn.2), ht⟩

/-- The annulus component selected by modulus divergence has a base point
in the exact orbit saturation, at a strictly interior height of its interval. -/
theorem exists_annulus_components_meeting_exact_saturation
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (K : Set (F.U 0)) (hK : IsCompact K)
    (hleaves : ∀ᶠ n in atTop, ∀ x ∈ K,
      (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n))
    {l r : ℝ} (hlr : l < r) (himage : (u 0) '' K = Icc l r) :
    ∃ (q : ℕ → unitDisc) (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff))),
      (∀ᶠ n in atTop,
        (P.cover (n + A.cutoff)).projection (q n) ∈
          (D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K) ∧
        u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection (q n)) ∈ Ioo l r ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r)
          ((P.cover (n + A.cutoff)).projection (q n)) ∧
        IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨s, hs0, hs1, q, B, hb, hmod⟩ :=
    A.exists_annulus_modulus_sequence_of_height_image_with_bounded_seeds hc u hu K hlr himage
  have hmem := A.eventually_bounded_lifts_mem_orbit_saturation u hu hrec D K hK hleaves hs1
  refine ⟨q, B, ?_, hmod⟩
  filter_upwards [hb, (tendsto_add_atTop_nat A.cutoff).eventually hmem] with n hn hm
  have hheight : u (n + A.cutoff)
      ((P.cover (n + A.cutoff)).projection (q n)) ∈ Ioo l r := by
    change (P.cover (n + A.cutoff)).projection (q n) ∈
      (u (n + A.cutoff)) ⁻¹' Ioo l r
    apply connectedComponentIn_nonempty_iff.mp
    rw [← hn.2.1]
    exact hn.2.2.1.nonempty
  have him : u (n + A.cutoff)
      ((P.cover (n + A.cutoff)).projection (q n)) ∈ (u 0) '' K := by
    rw [himage]
    exact ⟨hheight.1.le, hheight.2.le⟩
  exact ⟨hm (q n) hn.1 him, hheight, hn.2⟩

/-- Annular-interior and modulus construction for supplied regular data,
so closed topology and coverings can use exactly the same foliation. -/
theorem annular_interiors_of_regular_orbit_bands_of_transverse_interval
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (ho : ∀ n, IsOpenMap (u n))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hconst : ∀ n x y, y ∈ (D n).leaf x → u n y = u n x)
    (hbands : ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (sInf ((u 0) '' K) < sSup ((u 0) '' K)) →
        ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)),
          (∀ᶠ n in atTop,
            IsCompact ((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) ∧
            interior ((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) = B n ∧
            (D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K) =
              closure (B n : Set (F.U (n + A.cutoff))) ∧
            ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  intro K hK hconn hwidth
  let l := sInf ((u 0) '' K)
  let r := sSup ((u 0) '' K)
  have himage : (u 0) '' K = Icc l r :=
    eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  have hlr : l < r := hwidth
  have hleaves : ∀ᶠ n in atTop, ∀ x ∈ K,
      (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) :=
    (hbands K hK).mono (fun n hn x hx => (hn.2.choose_spec.2.2.1 x hx).1)
  obtain ⟨q, B, hb, hmod⟩ := A.exists_annulus_components_meeting_exact_saturation
    hc u hu hrec D K hK hleaves hlr himage
  have hvalue (n : ℕ) (x : F.U 0) : u n (F.orbit x n) = u 0 x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [F.orbit_succ, ← hrec n]; exact ih
  refine ⟨B, ?_, hmod⟩
  filter_upwards [hb, (tendsto_add_atTop_nat A.cutoff).eventually (hbands K hK)] with n hbn hreg
  let m := n + A.cutoff
  let K' := (fun x => F.orbit x m) '' K
  obtain ⟨hcompact, W, hW, hAW, hleaf, hfibres, hregular⟩ := hreg
  have him : (u m) '' K' = Icc l r := by
    change (u m) '' ((fun x => F.orbit x m) '' K) = Icc l r
    rw [image_image]
    simpa only [hvalue] using himage
  have hleaf' : ∀ x ∈ K', (D m).leaf x = levelComponent (u m) x := by
    rintro x ⟨y, hy, rfl⟩
    exact (hleaf y hy).1
  obtain ⟨hband, hi, hcl⟩ := saturation_coordinate_band_interior_and_closure
    (D m) (u m) (u m).continuous (ho m) K' W hW hAW hcompact.isClosed hleaf' hfibres hlr him
  have hAi : (u m) '' (D m).saturation K' = Icc l r := by
    rw [(D m).image_saturation_eq (u m) K' (fun x hx y hy => hconst m x y hy)]
    exact him
  have hconnected := isConnected_interior_coordinate_band (u m) (u m).continuous (ho m)
    _ W hcompact.isClosed hW hlr hband hAi hfibres
  have hpoint : (P.cover m).projection (q n) ∈ interior ((D m).saturation K') := by
    rw [hi]
    exact ⟨hAW hbn.1, hbn.2.1⟩
  have hiB : interior ((D m).saturation K') = (B n : Set (F.U m)) := by
    rw [interior_closed_band_eq_component (u m) (u m).continuous (ho m)
      _ W hcompact.isClosed hW hlr hband hconnected.isPreconnected _ hpoint]
    exact hbn.2.2.1.symm
  have hclosure : (D m).saturation K' = closure (B n : Set (F.U m)) := by
    rw [← hiB]
    exact hcl.symm
  exact ⟨hcompact, hiB, hclosure, hbn.2.2.2.2⟩

/-- Compatibility with the earlier non-empty-interior formulation. -/
theorem annular_interiors_of_regular_orbit_bands
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (ho : ∀ n, IsOpenMap (u n))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hconst : ∀ n x y, y ∈ (D n).leaf x → u n y = u n x)
    (hbands : ∀ K : Set (F.U 0), IsCompact K → ∀ᶠ n in atTop,
        IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) ∧
        ∃ W : Set (F.U n), IsOpen W ∧
          (D n).saturation ((fun x => F.orbit x n) '' K) ⊆ W ∧
          (∀ x ∈ K, (D n).leaf (F.orbit x n) = levelComponent (u n) (F.orbit x n) ∧
            TauCeti.IsJordanCurve ((D n).leaf (F.orbit x n))) ∧
          (∀ t : ℝ, IsPreconnected ({x | u n x = t} ∩ W)) ∧
          ∀ x ∈ W,
            fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)),
          (∀ᶠ n in atTop,
            IsCompact ((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) ∧
            interior ((D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K)) = B n ∧
            (D (n + A.cutoff)).saturation ((fun x => F.orbit x (n + A.cutoff)) '' K) =
              closure (B n : Set (F.U (n + A.cutoff))) ∧
            ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  intro K hK hconn hint
  let l := sInf ((u 0) '' K)
  let r := sSup ((u 0) '' K)
  have himage : (u 0) '' K = Icc l r :=
    eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  obtain ⟨x, hx⟩ := hint
  have hxi : u 0 x ∈ interior ((u 0) '' K) :=
    (ho 0).image_interior_subset K (mem_image_of_mem (u 0) hx)
  rw [himage, interior_Icc] at hxi
  exact A.annular_interiors_of_regular_orbit_bands_of_transverse_interval hc u D hu ho hrec hconst hbands
    K hK hconn (hxi.1.trans hxi.2)

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

namespace MCWDClassification.PreferredDiscLift

/-- The actual thin system supplies exact closed leaf saturations and
conformal annulus components for their common height interval, with one
harmonic coordinate and one fixed finite-prefix cutoff. -/
theorem exists_exact_saturations_and_annulus_components
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)) (N : ℕ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∃ l r : ℝ, l < r ∧ (u 0) '' K = Icc l r ∧
        ∃ (q : ℕ → unitDisc) (B : ∀ n, TopologicalSpace.Opens (F.U (n + N))),
          (∀ᶠ n in atTop,
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            IsConnected (interior ((D (n + N)).saturation
              ((fun x => F.orbit x (n + N)) '' K))) ∧
            (∀ a ∈ interior ((D (n + N)).saturation
                ((fun x => F.orbit x (n + N)) '' K)),
              (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
                closure (connectedComponentIn ((u (n + N)) ⁻¹' Ioo l r) a)) ∧
            (B n : Set (F.U (n + N))) = connectedComponentIn
              ((u (n + N)) ⁻¹' Ioo l r) ((P.cover (n + N)).projection (q n)) ∧
            IsConnected (B n : Set (F.U (n + N))) ∧
            ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨G, H, c, u, D, ⟨A⟩, hc, hu, hh, hrec, hsaturations⟩ :=
    P.exists_compact_connected_orbit_component_closures_with_model hF hthin
  refine ⟨u, D, A.cutoff, hh, hrec, ?_⟩
  intro K hK hconn hint
  obtain ⟨l, r, hlr, himage, hs⟩ := hsaturations K hK hconn hint
  obtain ⟨q, B, hb, hmod⟩ := A.exists_annulus_modulus_sequence_of_height_image hc u hu K hlr himage
  refine ⟨l, r, hlr, himage, q, B, ?_, hmod⟩
  filter_upwards [(tendsto_add_atTop_nat A.cutoff).eventually hs, hb] with n hn hbn
  exact ⟨hn.1, hn.2.1, hn.2.2, hbn⟩

/-- The exact closed whole-leaf union in the annulus theorem has the
selected conformal annulus as its interior and is its closure. In particular,
the diverging moduli belong to the exact saturation interiors. -/
theorem exists_exact_saturations_with_annular_interiors
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)) (N : ℕ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∀ᶠ n in atTop,
          ∃ hmap : MapsTo (F.map n)
              ((D n).saturation ((fun x => F.orbit x n) '' K))
              ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K)),
            IsCoveringMap (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K))) ∧
            Surjective (fun x : (D n).saturation ((fun x => F.orbit x n) '' K) =>
              (⟨F.map n x, hmap x.property⟩ :
                (D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K)))) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + N)),
          (∀ᶠ n in atTop,
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) = B n ∧
            (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
              closure (B n : Set (F.U (n + N))) ∧
            ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨G, H, c, u, D, ⟨A⟩, hc, hu, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_model hF hthin
  refine ⟨u, D, A.cutoff, hh, hrec, ?_, ?_⟩
  · intro K hK hconn hint
    let l := sInf ((u 0) '' K)
    let r := sSup ((u 0) '' K)
    have himage : (u 0) '' K = Icc l r :=
      eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
        (hK.image (u 0).continuous)
    obtain ⟨x, hx⟩ := hint
    have hxi : u 0 x ∈ interior ((u 0) '' K) :=
      (ho 0).image_interior_subset K (mem_image_of_mem (u 0) hx)
    rw [himage, interior_Icc] at hxi
    exact compact_orbit_saturations_coverings F u D hh ho hrec hbands K hK
      l r (hxi.1.trans hxi.2) himage
  · exact A.annular_interiors_of_regular_orbit_bands hc u D hu ho hrec hconst hbands

/-- Intrinsic modulus divergence for the interior of the exact saturation
itself, with no auxiliary annulus in the limit expression. -/
theorem exists_exact_orbit_saturation_interior_modulus
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)) (N : ℕ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (interior K).Nonempty →
        (∀ᶠ n in atTop,
          IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
          (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
            closure (interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K))) ∧
          ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel
            (⟨interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)),
              isOpen_interior⟩ : TopologicalSpace.Opens (F.U (n + N))) ρ) ∧
        Tendsto (fun n => conformalAnnulusModulus
          (⟨interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)),
            isOpen_interior⟩ : TopologicalSpace.Opens (F.U (n + N)))) atTop (𝓝 ⊤) := by
  obtain ⟨u, D, N, hh, hrec, hcover, hbands⟩ :=
    P.exists_exact_saturations_with_annular_interiors hF hthin
  refine ⟨u, D, N, hh, hrec, ?_⟩
  intro K hK hconn hint
  obtain ⟨B, hb, hmod⟩ := hbands K hK hconn hint
  let I : ∀ n, TopologicalSpace.Opens (F.U (n + N)) := fun n =>
    ⟨interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)), isOpen_interior⟩
  have heq : ∀ᶠ n in atTop, I n = B n :=
    hb.mono (fun n hn => SetLike.coe_injective hn.2.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hb, heq] with n hn hI
    refine ⟨hn.1, ?_, ?_⟩
    · rw [hn.2.1]
      exact hn.2.2.1
    · change ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (I n) ρ
      rw [hI]
      exact hn.2.2.2
  · exact hmod.congr' (heq.mono (fun n hn => congrArg (fun U : TopologicalSpace.Opens (F.U (n + N)) => conformalAnnulusModulus U) hn.symm))

end MCWDClassification.PreferredDiscLift
