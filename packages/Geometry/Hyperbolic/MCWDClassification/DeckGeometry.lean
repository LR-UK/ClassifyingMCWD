module
public import MCWDClassification.GeometryCompatibility

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- Two points in a fibre of a universal disc covering are related by a
holomorphic deck transformation. Both inverse identities follow from
uniqueness of covering lifts. -/
theorem exists_holomorphic_deck (p : DiscCover M) (a b : unitDisc)
    (hab : p.projection a = p.projection b) :
    ∃ e : unitDisc ≃ₜ unitDisc,
      e a = b ∧ p.projection ∘ e = p.projection ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := by
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨h, ha, hfac, hh⟩ := exists_holomorphic_lift p.holomorphic p.covering
    p.holomorphic a b hab.symm
  obtain ⟨k, kb, kfac, hk⟩ := exists_holomorphic_lift p.holomorphic p.covering
    p.holomorphic b a hab
  have hkh : k ∘ h = id := p.covering.eq_of_comp_eq (hk.continuous.comp hh.continuous)
    continuous_id (by rw [← Function.comp_assoc, kfac, hfac]; rfl) a (by simp [ha, kb])
  have hhk : h ∘ k = id := p.covering.eq_of_comp_eq (hh.continuous.comp hk.continuous)
    continuous_id (by rw [← Function.comp_assoc, hfac, kfac]; rfl) b (by simp [ha, kb])
  let e : unitDisc ≃ₜ unitDisc :=
    { toFun := h
      invFun := k
      left_inv := fun u => congrFun hkh u
      right_inv := fun u => congrFun hhk u
      continuous_toFun := hh.continuous
      continuous_invFun := hk.continuous }
  exact ⟨e, ha, hfac, hh, hk⟩

/-- Holomorphic disc automorphisms preserve hyperbolic distance. -/
theorem holomorphic_disc_homeomorph_distance (e : unitDisc ≃ₜ unitDisc)
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm) (a b : unitDisc) :
    RiemannDynamics.hyperbolicDistDisk (e a : ℂ) (e b : ℂ) =
      RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) := by
  apply le_antisymm (disc_distance_nonexpansive he a b)
  simpa only [e.symm_apply_apply] using disc_distance_nonexpansive hi (e a) (e b)

/-- A deck transformation fixing a point is the identity. This is the
fixed-point fact used in the author's Proposition 3.4 proof. -/
theorem deck_eq_id_of_fixed_point (p : DiscCover M) (e : unitDisc ≃ₜ unitDisc)
    (hdeck : p.projection ∘ e = p.projection) (a : unitDisc) (ha : e a = a) :
    (e : unitDisc → unitDisc) = id := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  exact p.covering.eq_of_comp_eq e.continuous continuous_id
    (by simpa only [Function.comp_id] using hdeck) a ha

/-- The distance between surface points can be computed with the first
covering lift fixed, varying only the lift of the second point. -/
theorem coverDistance_eq_fixed_lift_inf (p : DiscCover M) (a : unitDisc) (y : M) :
    coverDistance p (p.projection a) y =
      sInf {r : ℝ | ∃ b : unitDisc, p.projection b = y ∧
        r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)} := by
  let S : Set ℝ := {r | ∃ b : unitDisc, p.projection b = y ∧
    r = RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)}
  obtain ⟨b₀, hb₀⟩ := p.surjective y
  have hne : S.Nonempty := ⟨_, b₀, hb₀, rfl⟩
  have hbd : BddBelow S := ⟨0, by
    rintro r ⟨b, _, rfl⟩
    exact RiemannDynamics.hyperbolicDistDisk_nonneg _ _⟩
  apply le_antisymm
  · apply le_csInf hne
    rintro r ⟨b, hb, rfl⟩
    simpa only [hb] using coverDistance_le p a b
  · unfold coverDistance
    apply le_csInf (s := {r : ℝ | ∃ u v : unitDisc,
      p.projection u = p.projection a ∧ p.projection v = y ∧
      r = RiemannDynamics.hyperbolicDistDisk (u : ℂ) (v : ℂ)})
      ⟨_, a, b₀, rfl, hb₀, rfl⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    obtain ⟨e, he, hdeck, hh, hi⟩ := exists_holomorphic_deck p u a hu
    have hev : p.projection (e v) = y := (congrFun hdeck v).trans hv
    have hd := holomorphic_disc_homeomorph_distance e hh hi u v
    rw [he] at hd
    exact (csInf_le hbd ⟨e v, hev, rfl⟩).trans_eq hd

end MCWDClassification
