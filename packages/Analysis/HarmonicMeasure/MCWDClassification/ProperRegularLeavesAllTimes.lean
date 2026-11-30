module
public import MCWDClassification.ProperRegularHarmonicConstruction
public import MCWDClassification.ProperHarmonicLeafCompactness
public import MCWDClassification.AffineLevelRegularity

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

set_option backward.isDefEq.respectTransparency false in
/-- Every regular harmonic contracting leaf is a Jordan curve at every
starting time. The harmonic coordinate is identified with the constructed
one by the contraction criterion; nonzero affine uniqueness transports
regularity. This is the regular-leaf step in Proposition 5.3. -/
theorem isJordanCurve_regular_harmonic_leaf_at_every_time
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, F.U n → ℝ)
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hnon : ∀ n, ∃ x y, u n x ≠ u n y)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0))
    (k : ℕ) (a : F.U k)
    (hr : ∀ x ∈ levelComponent (u k) a,
      fderiv ℝ ((u k) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    TauCeti.IsJordanCurve (levelComponent (u k) a) := by
  obtain ⟨v, hvprop, hv, _, _, hj⟩ := exists_proper_harmonic_sequence_with_regular_jordan_leaves
    (F.shift k) (F.shift_not_infinitesimallyContracting hF k)
    (F.shift_essentiallyThin_of_noncontracting hF hthin k) (fun n => hp (k + n))
  have he : ∀ x y : F.U k, v 0 x = v 0 y ↔ u k x = u k y := by
    intro x y
    have h := hv 0 x y
    have hd : (fun n => ((F.shift k).shift 0).orbitDistance n x y) =
        (fun n => (F.shift k).orbitDistance n x y) :=
      funext (fun n => (F.shift k).shift_zero_orbitDistance n x y)
    rw [hd] at h
    exact h.trans (hu k x y).symm
  have heq := levelComponent_eq_of_same_levels (fun x : F.U k => v 0 x) (u k) he a
  obtain ⟨c, d, hc, hcd⟩ := (surface_harmonic_levels_iff_nonzero_affine
    (F.discCover k) (u k) (fun x : F.U k => v 0 x)
    (hh k) (hvprop 0).1 (hnon k)).mp (fun x y => (he x y).symm)
  have hreg : ∀ x ∈ levelComponent (fun x : F.U k => v 0 x) a,
      fderiv ℝ ((fun x : F.U k => v 0 x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    intro x hx
    rw [heq] at hx
    exact fderiv_ne_zero_of_nonzero_affine
      ((u k) ∘ (chartAt ℂ x).symm)
      ((fun x : F.U k => v 0 x) ∘ (chartAt ℂ x).symm) c d hc
      (fun w => hcd ((chartAt ℂ x).symm w)) (chartAt ℂ x x) (hr x hx)
  exact heq ▸ hj a hreg

end MCWDClassification
