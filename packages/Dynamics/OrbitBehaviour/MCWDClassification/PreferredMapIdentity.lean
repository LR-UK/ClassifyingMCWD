module
public import MCWDClassification.PointedLimitRigidity
public import MCWDClassification.LiftedOrbitDistortion
public import MCWDClassification.InfinitesimalBasepoint

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The preferred derivative normalisation makes the Schwarz equality case
exactly the identity, as used at manuscript lines 687--691. -/
theorem map_eq_id_iff_distortion_eq_one (n : ℕ) :
    L.map n = id ↔ F.distortion n z = 1 := by
  constructor
  · intro he
    have h := L.map_discDistortion_eq n discZero
    rw [L.cover_zero] at h
    change discMapDistortion (L.map n) discZero = F.distortion n z at h
    rw [he, discMapDistortion_id] at h
    exact h.symm
  · intro hn
    let G := planeExtension (fun u => (L.map n u : ℂ))
    have hd : deriv G 0 = 1 := by
      simpa only [G, hn, Complex.ofReal_one] using L.derivative_eq n
    have hhol : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp (L.holomorphic n))
    have hmap : MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
      intro x hx
      rw [show G x = (L.map n ⟨x, hx⟩ : ℂ) from planeExtension_coe _ ⟨x, hx⟩]
      exact (L.map n ⟨x, hx⟩).property
    have hzero : G 0 = 0 := by
      rw [show G 0 = (L.map n discZero : ℂ) from planeExtension_coe _ discZero, L.map_zero]
      rfl
    have he := pointed_planeMap_eq_id_of_normalized_derivative G hhol hmap hzero
      (by rw [hd]; rfl) (by rw [hd]; norm_num) (by rw [hd]; norm_num)
    funext x
    apply Subtype.ext
    simpa only [G, planeExtension_coe, id_eq] using he x.property

/-- The eventual-isometry criterion in terms of preferred maps. -/
theorem infinitesimallyEventuallyIsometric_iff_eventually_map_id :
    F.InfinitesimallyEventuallyIsometric ↔ ∀ᶠ n in atTop, L.map n = id := by
  rw [F.infinitesimallyEventuallyIsometric_iff_at z, eventually_atTop]
  simp only [L.map_eq_id_iff_distortion_eq_one]

/-- Every iterate starting after an identity tail is itself the identity. -/
theorem iterate_eq_id_of_tail_map_id (k : ℕ)
    (h : ∀ n ≥ k, L.map n = id) (m : ℕ) : liftedDiscIterate L.map k m = id := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [liftedDiscIterate, h (k + m) (Nat.le_add_right k m), ih]
    rfl

end MCWDClassification.PreferredDiscLift
