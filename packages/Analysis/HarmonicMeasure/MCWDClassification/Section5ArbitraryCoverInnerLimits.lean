module
public import MCWDClassification.Section5DominatedInnerTailLimits
public import MCWDClassification.Section5ProperIterateBoundary
public import MCWDClassification.PreferredLiftComparison

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- Properness gives unimodular boundary norms for finite preferred iterates
viewed through any universal covering of the starting surface. -/
theorem PreferredDiscLift.ae_radial_norm_one_of_proper_iterate_in_cover_coordinates
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (k m : ℕ)
    (p : DiscCover (F.U k)) (e : DiscAut)
    (he : ∀ x, (P.cover k).projection (e.val x) = p.projection x) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => ‖(liftedDiscIterate P.map k m
        (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r)) : ℂ)‖)
      radialApproach (𝓝 1) := by
  let : NoncompactSpace (F.U k) := F.noncompact_of_thin_noncontracting hF hthin k
  have hends := MCWDClassification.DiscCover.ae_unique_radial_end_of_hasGreenFunction
    p (F.hasGreenFunction_of_thin_noncontracting hF hthin k (F.orbit z k))
  filter_upwards [hends] with θ hθ
  obtain ⟨E, hE, _⟩ := hθ
  apply proper_lift_disc_norm_one_of_compact_escape (F.iterate k m)
    (F.iterate_isProperMap hp k m) (P.cover (k + m)).projection
    (P.cover (k + m)).holomorphic.continuous
    (fun r => p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r))
    (fun r => liftedDiscIterate P.map k m
      (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
  · intro r
    rw [← he]
    exact (P.iterate_projects k m _).symm
  · intro K hK
    filter_upwards [hE K hK] with r hr
    exact E.region_subset_compl K hK hr

/-- The actual preferred limit functions remain inner when viewed through
an arbitrary universal cover. The proper finite-prefix norm argument and the
same Ferreira near-identity-tail crossing proof supply this directly. -/
theorem PreferredDiscLift.ae_inner_limits_in_cover_coordinates
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (k : ℕ) (p : DiscCover (F.U k)) (e : DiscAut)
    (he : ∀ x, (P.cover k).projection (e.val x) = p.projection x) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto
      (fun r => G k (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ))
      radialApproach (𝓝 w) := by
  let Q : ℂ → ℂ := planeExtension (fun x : unitDisc => (e.val x : ℂ))
  have hQ : DifferentiableOn ℂ Q (ball 0 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp e.property.1)
  have hQmap : MapsTo Q (ball (0 : ℂ) 1) (ball 0 1) := by
    intro x hx
    rw [show Q x = (e.val ⟨x, hx⟩ : ℂ) from planeExtension_coe _ ⟨x, hx⟩]
    exact (e.val ⟨x, hx⟩).property
  have hshift : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    (show StrictMono (fun n : ℕ => k + n) from
      fun i j h => Nat.add_lt_add_left h k).tendsto_atTop
  have hTail' : TendstoLocallyUniformlyOn (fun n => G (k + n)) id atTop (ball (0 : ℂ) 1) := by
    intro U hU x hx
    obtain ⟨t, ht, h⟩ := hTail U hU x hx
    exact ⟨t, ht, hshift.eventually h⟩
  have hfactor (n : ℕ) (x : unitDisc) : G k (e.val x : ℂ) =
      G (k + n) (liftedDiscIterate P.map k n (e.val x) : ℂ) := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (hcompat (k + n) (liftedDiscIterate P.map k n (e.val x)))
  have h := inner_radial_limits_of_dominated_tail_factorizations
    (fun n x => liftedDiscIterate P.map k n (e.val x))
    (fun n => (P.pointed_lifted_iterate k n).1.comp e.property.1)
    e.val e.val.continuous
    (fun n x => pointed_discMap_norm_le _ (P.pointed_lifted_iterate k n).1
      (P.pointed_lifted_iterate k n).2 (e.val x))
    (fun n => P.ae_radial_norm_one_of_proper_iterate_in_cover_coordinates hF hthin hp k n p e he)
    (fun n => G (k + n)) hTail' (G k ∘ Q) ((hGhol k).comp hQ hQmap)
    (fun x hx => (mem_ball_zero_iff.mp (hGmap k (hQmap hx))).le)
    (by intro n x; rw [Function.comp_apply, show Q x = (e.val x : ℂ) from planeExtension_coe _ x]; exact hfactor n x)
  filter_upwards [h] with θ hθ
  obtain ⟨w, hw, ht⟩ := hθ
  refine ⟨w, hw, ht.congr' (Eventually.of_forall ?_)⟩
  intro r
  change G k (Q ((r : ℂ) * circleMap 0 1 θ)) = _
  rw [show Q ((r : ℂ) * circleMap 0 1 θ) =
    (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ) from
    planeExtension_coe _ (discRadiusPoint (circleMap 0 1 θ) (by simp) r)]

end MCWDClassification
