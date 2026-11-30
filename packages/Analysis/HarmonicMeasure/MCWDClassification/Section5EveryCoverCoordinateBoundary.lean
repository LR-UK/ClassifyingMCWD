module
public import MCWDClassification.Section5NormalizedHeightCases
public import MCWDClassification.Section5ArbitraryCoverInnerLimits
public import MCWDClassification.Section5InnerCoordinateBoundary

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
namespace PreferredDiscLift.AnnularCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
variable {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
variable {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
include A

/-- The actual preferred limits, viewed through EVERY universal cover,
are inner. The change of cover is produced from universal covering theory;
its origin need not be the preferred origin. -/
theorem exists_every_cover_inner_model
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (hiter : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (k : ℕ) (p : DiscCover (F.U k)) :
    ∃ (e : DiscAut) (f : ℂ → ℂ),
      (∀ x, (P.cover k).projection (e.val x) = p.projection x) ∧
      (∀ x : unitDisc, f x = (G k (e.val x) : ℂ)) ∧
      DifferentiableOn ℂ f (ball 0 1) ∧
      MapsTo f (ball (0 : ℂ) 1) (ball 0 1) ∧
      ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧ Tendsto
        (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ)) radialApproach (𝓝 w) := by
  obtain ⟨a, ha⟩ := (P.cover k).surjective (p.projection discZero)
  obtain ⟨e, _, he⟩ := exists_pointed_disc_cover_change p (P.cover k) discZero a ha.symm
  let f : ℂ → ℂ := planeExtension (fun x : unitDisc => (G k (e.val x) : ℂ))
  have hfe (x : unitDisc) : f x = (G k (e.val x) : ℂ) := planeExtension_coe _ x
  have he' (x : unitDisc) : (P.cover k).projection (e.val x) = p.projection x := congrFun he x
  obtain ⟨hhol, hmap, _, hcompat, htail⟩ := A.retained_plane_limit_data hiter
  have hinner := P.ae_inner_limits_in_cover_coordinates hF hthin hp _ hhol hmap hcompat htail k p e he'
  refine ⟨e, f, he', hfe, ?_, ?_, ?_⟩
  · exact planeExtension_differentiableOn
      ((mdifferentiable_subtype_val unitDisc).comp ((A.holomorphic k).comp e.property.1))
  · intro x hx
    rw [show f x = (G k (e.val ⟨x, hx⟩) : ℂ) from hfe ⟨x, hx⟩]
    exact (G k (e.val ⟨x, hx⟩)).property
  · filter_upwards [hinner] with θ hθ
    obtain ⟨w, hw, ht⟩ := hθ
    refine ⟨w, hw, ht.congr' (Eventually.of_forall ?_)⟩
    intro r
    change planeExtension (fun a : unitDisc => (G k a : ℂ))
      (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r) : ℂ) = _
    rw [planeExtension_coe]
    exact (hfe (discRadiusPoint (circleMap 0 1 θ) (by simp) r)).symm

/-- A normalized half-plane formula for the SAME harmonic family has
radial value zero in every universal cover. -/
theorem ae_every_cover_halfPlane_zero
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (hiter : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (u : ∀ n, F.U n → ℝ) (b : Circle) (a : ℝ)
    (hformula : ∀ n x, u n ((P.cover n).projection x) = a * (boundaryCayley b (G n x)).im)
    (k : ℕ) (p : DiscCover (F.U k)) :
    ∀ᵐ θ : ℝ, Tendsto
      (fun r => u k (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
      radialApproach (𝓝 0) := by
  obtain ⟨e, f, he, hfe, hf, hmap, hinner⟩ := A.exists_every_cover_inner_model hF hthin hp hiter k p
  have hzero := inner_disc_map_ae_halfPlane_height_zero f hf hmap hinner b
  filter_upwards [hzero] with θ hθ
  have ht := hθ.const_mul a
  apply (show Tendsto
      (fun r : Ico (0 : ℝ) 1 => a * (boundaryCayley b (f ((r : ℂ) * circleMap 0 1 θ))).im)
      radialApproach (𝓝 0) by simpa only [mul_zero] using ht).congr'
  apply Eventually.of_forall
  intro r
  dsimp only
  rw [← he, hformula]
  rw [show f ((r : ℂ) * circleMap 0 1 θ) =
    (G k (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r)) : ℂ) from
      hfe (discRadiusPoint (circleMap 0 1 θ) (by simp) r)]

/-- A normalized strip formula has only its two scalar endpoint values
in every universal cover, including either allowed affine orientation. -/
theorem ae_every_cover_strip_two_values
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (hiter : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop)
    (u : ∀ n, F.U n → ℝ) (p₁ p₂ : Circle) (hpq : p₁ ≠ p₂) (a b : ℝ)
    (hab : (b = 0 ∧ a * Real.pi = 1) ∨ (b = 1 ∧ a * Real.pi = -1))
    (hformula : ∀ n x, u n ((P.cover n).projection x) =
      a * (boundaryStrip p₁ (boundaryCayley p₁ (p₂ : ℂ)).re (G n x)).im + b)
    (k : ℕ) (p : DiscCover (F.U k)) :
    ∀ᵐ θ : ℝ, ∃ d : ℝ, (d = 0 ∨ d = 1) ∧ Tendsto
      (fun r => u k (p.projection (discRadiusPoint (circleMap 0 1 θ) (by simp) r)))
      radialApproach (𝓝 d) := by
  obtain ⟨e, f, he, hfe, hf, hmap, hinner⟩ := A.exists_every_cover_inner_model hF hthin hp hiter k p
  have hvalues := inner_disc_map_ae_strip_height_zero_or_one f hf hmap hinner p₁ p₂ hpq
  filter_upwards [hvalues] with θ hθ
  obtain ⟨d, hd, ht⟩ := hθ
  refine ⟨a * Real.pi * d + b, ?_, ?_⟩
  · rcases hab with ⟨hb, ha⟩ | ⟨hb, ha⟩ <;> rcases hd with rfl | rfl <;> simp [hb, ha]
  · have hlim := (ht.const_mul (a * Real.pi)).add_const b
    apply hlim.congr'
    apply Eventually.of_forall
    intro r
    dsimp only
    rw [← he, hformula]
    rw [show f ((r : ℂ) * circleMap 0 1 θ) =
      (G k (e.val (discRadiusPoint (circleMap 0 1 θ) (by simp) r)) : ℂ) from
        hfe (discRadiusPoint (circleMap 0 1 θ) (by simp) r)]
    field_simp

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
