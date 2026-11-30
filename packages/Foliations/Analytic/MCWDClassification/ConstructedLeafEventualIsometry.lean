module
public import MCWDClassification.CoverPerpendicularLeaves
public import MCWDClassification.PreferredOrbitDistanceLimits
public import MCWDClassification.IdentityTailDeckInclusion
public import MCWDClassification.OrbitDistanceAttainment

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The eventual-isometric clause from the preceding preferred-lift,
limit-group, model-coordinate and foliation constructions. Model distance
minima and connected perpendicular levels are proved, not assumed here. -/
theorem PreferredDiscLift.eventually_constant_iff_same_model_perpendicular_leaf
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
    (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a)
    (hF : F.InfinitesimallyEventuallyIsometric) (x y : F.U 0) :
    (∃ c : ℝ, ∀ᶠ n in atTop, F.orbitDistance n x y = c) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n) := by
  have hprops : Injective φ ∧
      (∀ a b : unitDisc, (∀ c, (φ c).im = (φ b).im →
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ)) ↔ (φ a).re = (φ b).re) ∧
      (∀ a, levelComponent (fun v => (φ v).re) a = {v | (φ v).re = (φ a).re}) := by
    rcases hmodel with ⟨q, rfl⟩ | ⟨q, r, rfl⟩
    · refine ⟨?_, ?_, boundaryCayley_real_levelComponent q⟩
      · intro a b h
        apply Subtype.ext
        simpa only [boundaryCayleyInv_boundaryCayley q a.property,
          boundaryCayleyInv_boundaryCayley q b.property] using congrArg (boundaryCayleyInv q) h
      · intro a b
        simpa only [boundaryHalfPlane, Complex.ofReal_zero, sub_zero,
          UpperHalfPlane.mk_im, UpperHalfPlane.mk_re] using boundaryHalfPlane_level_minimiser_iff q 0 a b
    · refine ⟨?_, boundaryStrip_level_minimiser_iff q r, boundaryStrip_real_levelComponent q r⟩
      intro a b h
      apply Subtype.ext
      simpa only [boundaryStripInv_boundaryStrip q r a.property,
        boundaryStripInv_boundaryStrip q r b.property] using congrArg (boundaryStripInv q r) h
  obtain ⟨a, rfl⟩ := (P.cover 0).surjective x
  obtain ⟨b, rfl⟩ := (P.cover 0).surjective y
  have hdlim := P.distanceLimit_eq_discInfDist_limitOrbit (G 0) (hlim 0) H hgroups a b
  have horbit : {v | ∃ γ : H, γ.val.val (G 0 b) = v} =
      {v | (φ v).im = (φ (G 0 b)).im} := by
    ext v
    exact (imaginary_eq_iff_translation_orbit H φ hprops.1 htrans hfull (G 0 b) v).symm.trans eq_comm
  rw [horbit] at hdlim
  have hid := (P.infinitesimallyEventuallyIsometric_iff_eventually_limit_id G hlim hcompat).mp hF
  have hstab := P.eventually_liftedIterate_eq_limit_of_eventuallyIsometric G hlim hcompat hF
  have hsub := P.eventually_deckGroup_le_of_eventuallyIsometric G hlim hcompat H Ψ hequiv hF
  have hevent : ∀ᶠ n in atTop,
      (F.orbitDistance n ((P.cover 0).projection a) ((P.cover 0).projection b) =
        F.orbitDistanceLimit ((P.cover 0).projection a) ((P.cover 0).projection b) ↔
      F.orbit ((P.cover 0).projection b) n ∈ (C n).leaf (F.orbit ((P.cover 0).projection a) n)) := by
    filter_upwards [hid, hstab, hsub] with n hn hs hsn
    have hdeck (γ : discDeckGroup (P.cover n)) (v : unitDisc) :
        (φ (γ.val.val v)).im = (φ v).im := by
      obtain ⟨t, ht⟩ := htrans ⟨γ.val, hsn γ.property⟩
      have hh := ht v
      exact congrArg Complex.im hh |>.trans (by simp)
    have hp (v : unitDisc) : (P.cover n).projection (G 0 v) =
        F.orbit ((P.cover 0).projection v) n := by
      rw [← hs v]
      exact P.lifted_orbit_projects n v
    have hl : (C n).leaf ((P.cover n).projection (G 0 a)) =
        (P.cover n).projection '' levelComponent (fun v => (φ v).re) (G 0 a) := by
      simpa only [hn, id_eq] using hleaf n (G 0 a)
    have hc := coverDistance_eq_level_distance_iff_projected_perpendicular_leaf
      (P.cover n) φ hdeck hprops.2.1 hprops.2.2 (G 0 a) (G 0 b)
    rw [← hdlim, ← hl, hp a, hp b] at hc
    have hd : F.orbitDistance n ((P.cover 0).projection a) ((P.cover 0).projection b) =
        coverDistance (P.cover n) (F.orbit ((P.cover 0).projection a) n)
          (F.orbit ((P.cover 0).projection b) n) :=
      coverDistance_independent (F.discCover n) (P.cover n) _ _
    rwa [← hd] at hc
  rw [F.eventually_constant_distance_iff_eq_limit]
  constructor
  · intro h
    filter_upwards [hevent, h] with n hn hd
    exact hn.mp hd
  · intro h
    filter_upwards [hevent, h] with n hn hl
    exact hn.mpr hl

end MCWDClassification
