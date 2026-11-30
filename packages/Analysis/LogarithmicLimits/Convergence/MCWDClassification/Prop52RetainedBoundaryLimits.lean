module
public import MCWDClassification.Prop52ActualPowerLimitSetup
public import MCWDClassification.Prop52BoundaryParameterLimits
public import MCWDClassification.CommutingDiscBoundaryFixedPoints

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Faithfulness of the retained coordinate makes its real translation
subgroup commute. This uses the SAME coordinate retained for harmonic descent. -/
theorem prop52_retained_limit_commute
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (e f : H) : Commute e.val f.val := by
  obtain ⟨s, hs⟩ := A.translations e.val e.property
  obtain ⟨t, ht⟩ := A.translations f.val f.property
  change e.val * f.val = f.val * e.val
  apply Subtype.ext
  apply Homeomorph.ext
  intro a
  apply Subtype.ext
  have heq : A.forward (e.val.val (f.val.val a) : ℂ) =
      A.forward (f.val.val (e.val.val a) : ℂ) := by
    rw [hs, ht, ht, hs]
    ring
  have hleft := A.left_inverse (e.val.val (f.val.val a)) (e.val.val (f.val.val a)).property
  have hright := A.left_inverse (f.val.val (e.val.val a)) (f.val.val (e.val.val a)).property
  exact hleft.symm.trans ((congrArg A.inverse heq).trans hright)

/-- A convergent boundary endpoint sequence of actual nonidentity small
returns lands in the common boundary fixed set of the retained geometric
limit. The proof extracts actual powers and uses the checked closed-disc
action, rather than assuming the desired strip-coordinate convergence. -/
theorem prop52_boundary_endpoint_limit_fixed_by_retained_group
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a : ℕ → ClosedDisc) {b : ClosedDisc}
    (ha : ∀ n, a n ∈ discBoundaryFixedPoints (γ n).val)
    (hb : Tendsto a atTop (𝓝 b)) :
    ∀ σ : H, σ ≠ 1 → b ∈ discBoundaryFixedPoints σ.val := by
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  obtain ⟨η, m, k, hηH, _, hηne, hk, hpow⟩ :=
    prop52_geometric_limit_power_witnesses_in_nhds J (H : Set DiscAut) hlim
      (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
      (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff))) γ hne hγ
      (show (univ : Set DiscAut) ∈ 𝓝 (1 : DiscAut) from univ_mem)
  have hbη : b ∈ discBoundaryFixedPoints η := by
    apply prop52_boundary_fixed_point_mem_limit hpow (hb.comp hk.tendsto_atTop)
    exact Eventually.of_forall (fun n => prop52_boundary_fixed_point_mem_pow
      (γ (k n)).val (ha (k n)) (m (k n)))
  intro σ hσ
  have hfree : ∀ v : unitDisc, σ.val.val v ≠ v :=
    P.limit_deck_fixed_point_free H hgeom σ.val σ.property
      (fun h => hσ (Subtype.ext h))
  exact discBoundaryFixedPoints_subset_of_commute η σ.val hηne hfree
    (A.prop52_retained_limit_commute ⟨η, hηH⟩ σ) hbη

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData
