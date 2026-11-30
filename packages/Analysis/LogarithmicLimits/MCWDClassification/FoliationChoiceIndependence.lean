module
public import MCWDClassification.HolomorphicCoordinateAffine
public import MCWDClassification.FoliationCoordinateChanges

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Choice independence of both descended foliation families, for any two
preferred lifts, limit-map sequences, geometric limit groups, and full
holomorphic translation coordinates satisfying the preceding constructions.
The base points may differ. Equality is of actual connected leaves. -/
theorem two_foliation_sequences_choice_independent
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w)
    (G H : ℕ → unitDisc → unitDisc)
    (hG : ∀ k a, Tendsto (fun n => liftedDiscIterate P.map k n a) atTop (𝓝 (G k a)))
    (hH : ∀ k a, Tendsto (fun n => liftedDiscIterate Q.map k n a) atTop (𝓝 (H k a)))
    (A B : ClosedSubgroup DiscAut)
    (hA : EventuallyGeometricallyConverges (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) A)
    (hB : EventuallyGeometricallyConverges (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B)
    (φ ψ : unitDisc → ℂ)
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hψhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ)
    (hφinj : Injective φ) (hψinj : Injective ψ)
    (hφtrans : ∀ γ : A, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hφfull : ∀ t : ℝ, ∃ γ : A, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ))
    (hψtrans : ∀ γ : B, ∃ t : ℝ, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (hψfull : ∀ t : ℝ, ∃ γ : B, ∀ x, ψ (γ.val.val x) = ψ x + (t : ℂ))
    (C L D K : ∀ n, SingularAnalyticFoliation (F.U n))
    (hC : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).im) a)
    (hL : ∀ n a, (L n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (φ (G n b)).re) a)
    (hD : ∀ n a, (D n).leaf ((Q.cover n).projection a) =
      (Q.cover n).projection '' levelComponent (fun b => (ψ (H n b)).im) a)
    (hK : ∀ n a, (K n).leaf ((Q.cover n).projection a) =
      (Q.cover n).projection '' levelComponent (fun b => (ψ (H n b)).re) a) :
    ∀ n x, (C n).leaf x = (D n).leaf x ∧ (L n).leaf x = (K n).leaf x := by
  obtain ⟨e, E, he, hmaps, hgroups⟩ :=
    P.exists_limit_maps_and_groups_comparison Q G H hG hH A B hA hB
  obtain ⟨a, b, ha, hab⟩ := translation_coordinates_affine_under_conjugacy A B E hgroups
    φ ψ hφhol hψhol hφinj hψinj hφtrans hφfull hψtrans hψfull
  intro n x
  obtain ⟨v, rfl⟩ := (P.cover n).surjective x
  have hp (u : unitDisc) : (Q.cover n).projection ((e n).val u) =
      (P.cover n).projection u := congrFun (he n) u
  have hcoord (u : unitDisc) : ψ (H n ((e n).val u)) =
      (a : ℂ) * φ (G n u) + b := by
    rw [← hmaps n u]
    exact hab (G n u)
  have himages := projected_coordinate_leaves_eq_of_affine_cover_change
    (P.cover n).projection (Q.cover n).projection (e n).val hp
    (fun u => φ (G n u)) (fun u => ψ (H n u)) a b ha hcoord v
  constructor
  · calc
      (C n).leaf ((P.cover n).projection v) =
          (P.cover n).projection '' levelComponent (fun u => (φ (G n u)).im) v := hC n v
      _ = (Q.cover n).projection '' levelComponent (fun u => (ψ (H n u)).im) ((e n).val v) := himages.1
      _ = (D n).leaf ((Q.cover n).projection ((e n).val v)) := (hD n _).symm
      _ = (D n).leaf ((P.cover n).projection v) := congrArg (D n).leaf (hp v)
  · calc
      (L n).leaf ((P.cover n).projection v) =
          (P.cover n).projection '' levelComponent (fun u => (φ (G n u)).re) v := hL n v
      _ = (Q.cover n).projection '' levelComponent (fun u => (ψ (H n u)).re) ((e n).val v) := himages.2
      _ = (K n).leaf ((Q.cover n).projection ((e n).val v)) := (hK n _).symm
      _ = (K n).leaf ((P.cover n).projection v) := congrArg (K n).leaf (hp v)

end MCWDClassification
