module
public import MCWDClassification.ThinSystemRegularSaturations
public import MCWDClassification.HarmonicSequenceAffineEquivalence
public import MCWDClassification.NormalizedHarmonicModels
public import MCWDClassification.PreferredLimitSequence
public import MCWDClassification.DiscLocallyUniformConvergence

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification
namespace PreferredDiscLift.AnnularCoordinateData

/-- The SAME retained coordinate has precisely the model's imaginary union
range; no pointwise-surjectivity of an individual limit map is assumed. -/
theorem retained_harmonic_union_range
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (v : ∀ n, F.U n → ℝ)
    (hdesc : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im) :
    (⋃ n, range (v n)) = Complex.im '' A.domain := by
  have hcrange : range c = A.domain := by
    apply Subset.antisymm
    · rintro w ⟨a, rfl⟩
      rw [← A.coordinate_eq a]
      exact A.forward_maps a.property
    · intro w hw
      let a : unitDisc := ⟨A.inverse w, A.inverse_maps hw⟩
      refine ⟨a, ?_⟩
      rw [← A.coordinate_eq a]
      exact A.right_inverse w hw
  have himrange : range (fun x => (c x).im) = Complex.im '' A.domain := by
    rw [← hcrange, ← range_comp]
    rfl
  have himopen : IsOpen (Complex.im '' A.domain) := by
    rcases A.domain_model with h | ⟨height, h⟩
    · rw [h, imaginary_image_halfPlane]
      exact isOpen_Ioi
    · rw [h, imaginary_image_strip]
      exact isOpen_Ioo
  exact (descended_imaginary_union_range F P.cover G
    (fun n => (A.holomorphic n).continuous) A.limit_identity c
    (himrange.symm ▸ himopen) v hdesc).trans himrange

/-- Actual retained disc limits have all the plane data needed by the
proper-inner boundary proof. Compatibility and the origin value follow from
their genuine preferred-iterate limits. -/
theorem retained_plane_limit_data
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hiter : ∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop) :
    let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun a => (G n a : ℂ))
    (∀ k, DifferentiableOn ℂ (g k) (ball 0 1)) ∧
    (∀ k, MapsTo (g k) (ball (0 : ℂ) 1) (ball 0 1)) ∧
    (∀ k, g k 0 = 0) ∧
    (∀ k (x : unitDisc), g k x = g (k + 1) (P.map k x : ℂ)) ∧
    TendstoLocallyUniformlyOn g id atTop (ball (0 : ℂ) 1) := by
  let g : ℕ → ℂ → ℂ := fun n => planeExtension (fun a => (G n a : ℂ))
  have hlim (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun a => (liftedDiscIterate P.map k n a : ℂ)))
      (g k) atTop (ball (0 : ℂ) 1) :=
    (locallyUniform_disc_iff_planeExtension _ _).mp (hiter k)
  refine ⟨?_, ?_, ?_, P.limit_sequence_compatible g hlim, ?_⟩
  · intro k
    exact planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (A.holomorphic k))
  · intro k x hx
    change g k x ∈ ball 0 1
    rw [show g k x = (G k ⟨x, hx⟩ : ℂ) from planeExtension_coe _ ⟨x, hx⟩]
    exact (G k ⟨x, hx⟩).property
  · intro k
    have hz (n : ℕ) : planeExtension (fun a => (liftedDiscIterate P.map k n a : ℂ)) 0 = 0 := by
      change planeExtension (fun a => (liftedDiscIterate P.map k n a : ℂ)) (discZero : ℂ) = 0
      rw [planeExtension_coe, (P.pointed_lifted_iterate k n).2]
      rfl
    have hconst : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (g k 0)) :=
      ((hlim k).tendsto_at (show (0 : ℂ) ∈ ball 0 1 by simp)).congr' (Eventually.of_forall hz)
    exact tendsto_nhds_unique hconst tendsto_const_nhds
  · apply ((locallyUniform_disc_iff_planeExtension G id).mp A.limit_identity).congr_right
    intro x hx
    exact planeExtension_coe (fun a : unitDisc => (a : ℂ)) ⟨x, hx⟩

end PreferredDiscLift.AnnularCoordinateData

/-- An arbitrary harmonic contraction-coordinate family, in particular the
SAME normalised family selected in5.1, has one common nonconstant affine
relation with the fully retained source construction. The relation is proved
by the manuscript's harmonic uniqueness and recursion argument. -/
theorem PreferredDiscLift.exists_retained_family_affine_to_contraction_coordinate
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (u : ∀ n, F.U n → ℝ)
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (v : ∀ n, C(F.U n, ℝ))
      (A : AnnularCoordinateData P G H c),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im) ∧
      (∀ k, TendstoLocallyUniformly (fun n => liftedDiscIterate P.map k n) (G k) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (⋃ n, range (v n)) = Complex.im '' A.domain ∧
      ∃ α β : ℝ, α ≠ 0 ∧ ∀ n x, v n x = α * u n x + β := by
  obtain ⟨G, H, c, v, D, ⟨A⟩, hc, hdesc, hcanonical, hvh, _, hvr, _, hvdist, _, _⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  obtain ⟨α, β, hα, hαβ⟩ :=
    (harmonic_sequence_levels_iff_common_nonzero_affine F P.cover u (fun n => v n)
      hh hvh hn hrec hvr).mp (fun n x y => (hdist n x y).trans (hvdist n x y).symm)
  exact ⟨G, H, c, v, A, hc, hdesc, hcanonical.1, hcanonical.2.1,
    hcanonical.2.2.2.2.1, A.retained_harmonic_union_range (fun n => v n) hdesc, α, β, hα, hαβ⟩

end MCWDClassification

