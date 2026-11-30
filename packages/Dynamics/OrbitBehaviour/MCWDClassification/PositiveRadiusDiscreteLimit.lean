module
public import MCWDClassification.InfiniteRadiusTrivialLimit

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- An eventual lower bound for the radii passes to the displacement of
every nonidentity element of the geometric limit, as used at line 786. -/
theorem limit_displacement_ge_radius_lower_bound
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (c : ℝ≥0∞) (hr : ∀ᶠ n in atTop, c ≤ F.orbitInjectivityRadius n z)
    (A : DiscAut) (hA : A ∈ Γ) (hne : A ≠ 1) :
    c ≤ ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (A.val discZero : ℂ) / 2) := by
  obtain ⟨e, he, ht⟩ := hg.2 A hA
  have hn : ∀ᶠ n in atTop, e n ≠ 1 :=
    ht.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)
  let d : DiscAut → ℝ := fun B => RiemannDynamics.hyperbolicDistDisk 0 (B.val discZero : ℂ) / 2
  have hd : Continuous d :=
    ((disc_distance_continuous discZero).comp (continuous_discAut_eval discZero)).div_const 2
  have hb := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hd.tendsto A).comp ht)
  apply ge_of_tendsto hb
  filter_upwards [he, hn, hr] with n hen hnen hrn
  let γ : discDeckGroup (L.cover n) := ⟨e n, hen⟩
  have hγ : γ ≠ 1 := fun h => hnen (congrArg Subtype.val h)
  have h := injectivityRadius_le_half_deck_displacement (L.cover n) γ hγ discZero
  rw [L.cover_zero, injectivityRadius_independent (L.cover n) (F.discCover n)] at h
  exact hrn.trans h

/-- A positive eventual radius bound isolates the identity in the limit
group, hence makes the group discrete (original line 786). -/
theorem limit_discrete_of_radius_lower_bound
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (c : ℝ≥0∞) (hc : 0 < c)
    (hr : ∀ᶠ n in atTop, c ≤ F.orbitInjectivityRadius n z) : DiscreteTopology Γ := by
  let d : Γ → ℝ≥0∞ := fun A => ENNReal.ofReal
    (RiemannDynamics.hyperbolicDistDisk 0 (A.val.val discZero : ℂ) / 2)
  have hd : Continuous d := ENNReal.continuous_ofReal.comp
    ((((disc_distance_continuous discZero).comp (continuous_discAut_eval discZero)).comp
      continuous_subtype_val).div_const 2)
  have he : {A : Γ | d A < c} = {1} := by
    ext A
    constructor
    · intro hA
      apply Set.mem_singleton_iff.2
      by_contra hne
      have hne' : A.val ≠ 1 := fun h => hne (Subtype.ext h)
      exact (not_lt_of_ge (L.limit_displacement_ge_radius_lower_bound Γ hg c hr A.val A.property hne')) hA
    · intro hA
      rw [Set.mem_singleton_iff.1 hA]
      have hzero : d 1 = 0 := by
        change ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 0 / 2) = 0
        simp only [RiemannDynamics.hyperbolicDistDisk_self, zero_div, ENNReal.ofReal_zero]
      simpa only [mem_ofPred_eq, hzero] using hc
  let : IsTopologicalGroup Γ := inferInstanceAs (IsTopologicalGroup Γ.toSubgroup)
  apply discreteTopology_of_isOpen_singleton_one
  rw [← he]
  exact isOpen_lt hd continuous_const

end MCWDClassification.PreferredDiscLift
