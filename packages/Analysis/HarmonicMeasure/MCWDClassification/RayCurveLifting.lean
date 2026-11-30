module
public import MCWDClassification.CompatibleRayLifts

@[expose] public section
open Set Function
open scoped Topology unitInterval Manifold
namespace MCWDClassification

/-- Compatible finite lifts glue to a continuous lift on the nonnegative
ray. The extension to negative parameters is continuous but unconstrained. -/
theorem exists_ray_lift_of_interval_lifting
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y)
    (hl : ∀ (β : C(I, Y)) (a : X), β 0 = f a →
      ∃ δ : C(I, X), f ∘ δ = β ∧ δ 0 = a)
    (γ : C(ℝ, Y)) (a : X) (ha : γ 0 = f a) :
    ∃ δ : C(ℝ, X), δ 0 = a ∧ ∀ t ≥ 0, f (δ t) = γ t := by
  obtain ⟨Γ, hzero, hlift, hstep⟩ := exists_compatible_ray_lifts f hl γ a ha
  have hstable (n m : ℕ) (hnm : n ≤ m) (t : ℝ) (ht : t ≤ (n : ℝ)) :
      Γ m t = Γ n t := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      exact (hstep m t (ht.trans (by exact_mod_cast hnm))).trans ih
  let S : ℕ → Set ℝ := fun n => Iio (n : ℝ)
  let φ : (n : ℕ) → C(S n, X) := fun n => (Γ n).restrict (S n)
  have hφ : ∀ i j (t : ℝ) (hi : t ∈ S i) (hj : t ∈ S j),
      φ i ⟨t, hi⟩ = φ j ⟨t, hj⟩ := by
    intro i j t hi hj
    rcases le_total i j with hij | hji
    · exact (hstable i j hij t (le_of_lt hi)).symm
    · exact hstable j i hji t (le_of_lt hj)
  have hS : ∀ t : ℝ, ∃ n, S n ∈ 𝓝 t := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, isOpen_Iio.mem_nhds hn⟩
  let δ := ContinuousMap.liftCover S φ hφ hS
  have hδ (n : ℕ) (t : ℝ) (ht : t < n) : δ t = Γ n t := by
    exact ContinuousMap.liftCover_coe (S := S) (φ := φ) (hφ := hφ) (hS := hS) ⟨t, ht⟩
  refine ⟨δ, (hδ 1 0 (by norm_num)).trans (hzero 1), ?_⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt t
  rw [hδ n t hn]
  exact hlift n t ⟨ht, hn.le⟩

/-- Ray lifting for proper open holomorphic maps, allowing critical points. -/
theorem exists_proper_surface_ray_lift
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (γ : C(ℝ, N)) (a : M) (ha : γ 0 = f a) :
    ∃ δ : C(ℝ, M), δ 0 = a ∧ ∀ t ≥ 0, f (δ t) = γ t :=
  exists_ray_lift_of_interval_lifting f
    (exists_proper_surface_interval_lift f hf ho hp) γ a ha

end MCWDClassification
