module
public import MCWDClassification.ProperLiftingNeighborhood
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
open Set Function
open scoped Topology unitInterval Manifold
namespace MCWDClassification

/-- Clamp a path to a closed subinterval before applying a real-curve lift. -/
theorem lift_interval_segment
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (V : Set Y)
    (hl : ∀ (β : C(ℝ, Y)) (t₀ : ℝ) (e : X), (∀ t, β t ∈ V) → β t₀ = f e →
      ∃ η : C(ℝ, X), η t₀ = e ∧ ∀ t, f (η t) = β t)
    (γ : C(I, Y)) (a b : I) (hab : a ≤ b) (hγ : ∀ s ∈ Icc a b, γ s ∈ V)
    (e : X) (he : γ a = f e) :
    ∃ δ : C(I, X), δ a = e ∧ ∀ s ∈ Icc a b, f (δ s) = γ s := by
  let r : ℝ → I := fun t => ⟨max (a : ℝ) (min (b : ℝ) t),
    le_trans a.property.1 (le_max_left _ _),
    max_le a.property.2 (le_trans (min_le_left _ _) b.property.2)⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    fun_prop
  have hrange (t : ℝ) : r t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hrfix (s : I) (hs : s ∈ Icc a b) : r s = s := by
    apply Subtype.ext
    change max (a : ℝ) (min (b : ℝ) s) = s
    rw [min_eq_right (show (s : ℝ) ≤ (b : ℝ) from hs.2),
      max_eq_right (show (a : ℝ) ≤ (s : ℝ) from hs.1)]
  let β : C(ℝ, Y) := ⟨γ ∘ r, γ.continuous.comp hr⟩
  obtain ⟨η, hη0, hη⟩ := hl β a e (fun t => hγ (r t) (hrange t)) (by
    change γ (r a) = f e
    rw [hrfix a ⟨le_rfl, hab⟩]
    exact he)
  refine ⟨⟨fun s => η s, η.continuous.comp continuous_subtype_val⟩, hη0, ?_⟩
  intro s hs
  change f (η s) = γ s
  rw [hη s]
  change γ (r s) = γ s
  rw [hrfix s hs]

/-- Target neighbourhoods with existence of lifts suffice for path lifting;
no uniqueness of local lifts is used. -/
theorem exists_interval_lift_of_target_neighborhoods
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y)
    (hl : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ (β : C(ℝ, Y)) (t₀ : ℝ) (e : X), (∀ t, β t ∈ V) → β t₀ = f e →
        ∃ η : C(ℝ, X), η t₀ = e ∧ ∀ t, f (η t) = β t)
    (γ : C(I, Y)) (e : X) (he : γ 0 = f e) :
    ∃ Γ : C(I, X), f ∘ Γ = γ ∧ Γ 0 = e := by
  classical
  choose V hVo hyV hVlift using hl
  obtain ⟨t, ht0, hmono, ⟨nmax, hmax⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun y => (hVo y).preimage γ.continuous)
      (fun s _ => mem_iUnion.mpr ⟨γ s, hyV (γ s)⟩)
  suffices ∀ n, ∃ Γ : I → X, ContinuousOn Γ (Icc 0 (t n)) ∧
      (Icc 0 (t n)).EqOn (f ∘ Γ) γ ∧ Γ 0 = e by
    obtain ⟨Γ, hcont, heq, hzero⟩ := this nmax
    rw [hmax _ le_rfl] at hcont heq
    refine ⟨⟨Γ, continuousOn_univ.mp ?_⟩, funext (fun s => heq ⟨bot_le, le_top⟩), hzero⟩
    convert! hcont
    rw [eq_comm, eq_univ_iff_forall]
    exact fun s => ⟨bot_le, le_top⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => e, continuous_const.continuousOn, ?_, rfl⟩
    intro s hs
    rw [ht0, Icc_self, mem_singleton_iff] at hs
    subst s
    exact he.symm
  | succ n ih =>
    obtain ⟨Γ, hcont, heq, hzero⟩ := ih
    obtain ⟨y, hy⟩ := hsub n
    have htn : f (Γ (t n)) = γ (t n) := heq ⟨bot_le, le_rfl⟩
    obtain ⟨δ, hδ0, hδ⟩ := lift_interval_segment f (V y) (hVlift y)
      γ (t n) (t (n + 1)) (hmono n.le_succ) hy (Γ (t n)) htn.symm
    refine ⟨fun s => if s ≤ t n then Γ s else δ s,
      .if (fun s hs => ?_) (hcont.mono (fun s hs => ?_))
        δ.continuous.continuousOn, ?_, ?_⟩
    · cases frontier_Iic_subset _ hs.2
      exact hδ0.symm
    · rw [closure_le_eq continuous_id' continuous_const] at hs
      exact ⟨hs.1.1, hs.2⟩
    · intro s hs
      change f (if s ≤ t n then Γ s else δ s) = γ s
      split_ifs with h
      · exact heq ⟨hs.1, h⟩
      · exact hδ s ⟨le_of_not_ge h, hs.2⟩
    · dsimp only
      rw [ite_eq_left (show (0 : I) ≤ t n from bot_le)]
      exact hzero

/-- Path lifting for proper open holomorphic maps, including branched maps. -/
theorem exists_proper_surface_interval_lift
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (γ : C(I, N)) (a : M) (ha : γ 0 = f a) :
    ∃ Γ : C(I, M), f ∘ Γ = γ ∧ Γ 0 = a :=
  exists_interval_lift_of_target_neighborhoods f
    (proper_surface_target_lifting_neighborhood f hf ho hp) γ a ha

/-- Each proper system map lifts paths from any prescribed initial preimage. -/
theorem PreferredDiscLift.proper_system_interval_lift
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n)) (γ : C(I, F.U (n + 1)))
    (a : F.U n) (ha : γ 0 = F.map n a) :
    ∃ Γ : C(I, F.U n), F.map n ∘ Γ = γ ∧ Γ 0 = a :=
  exists_proper_surface_interval_lift (F.map n) (F.holomorphic n)
    (P.system_map_isOpenMap n) hp γ a ha

end MCWDClassification
