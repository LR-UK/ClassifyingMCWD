module
public import MCWDClassification.Prop52RetainedHeightReflection
public import MCWDClassification.Prop52NormalizedFamilyPolarity
public import MCWDClassification.Prop52NormalizedPlaneData

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Retain exact harmonic descent while matching the SAME arbitrary public
normalized family up to POSITIVE scaling. Reversing strip ends, when needed,
is a proved retained-coordinate change; no new geometric assumption appears. -/
theorem exists_positive_match_to_normalized_family
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ)) (v : ∀ n, C(F.U n, ℝ))
    (hdesc : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (α β : ℝ) (hα : α ≠ 0) (hrel : ∀ n x, v n x = α*u n x+β)
    (hrange : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 ∨ (⋃ n, range (u n)) = Ioi (0 : ℝ)) :
    ∃ (c' : C(unitDisc, ℂ)) (v' : ∀ n, C(F.U n, ℝ))
      (A' : AnnularCoordinateData P G H c') (κ : ℝ),
      0 < κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c' ∧ A'.cutoff = A.cutoff ∧
      (∀ n a, v' n ((P.cover n).projection a) = (c' (G n a)).im) ∧
      (∀ n x, v' n x = κ*u n x) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c' (G n b)).im) a) := by
  obtain hpos | ⟨h,hh,hd,hneg,hβ⟩ := A.normalized_family_affine_polarity
    (fun n => u n) v hdesc α β hα hrel hrange
  · refine ⟨c,v,A,α,hpos.1,hc,rfl,hdesc,?_,hD⟩
    intro n x
    simpa only [hpos.2,add_zero] using hrel n x
  · let c' := reflectedHeightCoordinate c h
    let v' : ∀ n, C(F.U n, ℝ) := fun n =>
      ⟨fun x => h-v n x,continuous_const.sub (v n).continuous⟩
    let A' := A.reflectHeightData h hd
    have hheight (a : unitDisc) : (c' a).im = h-(c a).im :=
      (reflectedHeightCoordinate_holomorphic_and_height hc h).2 a
    refine ⟨c',v',A',-α,neg_pos.mpr hneg,
      (reflectedHeightCoordinate_holomorphic_and_height hc h).1,rfl,?_,?_,?_⟩
    · intro n a
      change h-v n ((P.cover n).projection a) = (c' (G n a)).im
      rw [hdesc,hheight]
    · intro n x
      change h-v n x = -α*u n x
      rw [hrel,hβ]
      ring
    · intro n a
      rw [hD]
      congr 1
      apply levelComponent_eq_of_nonzero_affine (fun b => (c (G n b)).im)
        (fun b => (c' (G n b)).im) (-1) h (by norm_num)
      intro b
      rw [hheight]
      ring
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

namespace MCWDClassification.Prop52NormalizedPlaneData
variable {F : HyperbolicSystem} {z : F.U 0}
    {u v : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- Positive scaling of the SAME harmonic family preserves precisely the
paper's normalization assumptions; physical embeddings and leaves stay fixed. -/
def positiveScaleTransfer (N : Prop52NormalizedPlaneData F z u D)
    (κ : ℝ) (hκ : 0 < κ) (hmatch : ∀ n x, v n x = κ*u n x) :
    Prop52NormalizedPlaneData F z v D where
  embedding := N.embedding
  holomorphic := N.holomorphic
  open_embedding := N.open_embedding
  base_one := N.base_one
  avoids_zero := N.avoids_zero
  base_separation := N.base_separation
  height_order := by
    intro x y hxy
    rw [hmatch,hmatch] at hxy
    exact N.height_order x y ((mul_lt_mul_iff_right₀ hκ).mp hxy)
end MCWDClassification.Prop52NormalizedPlaneData
