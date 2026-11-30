module
public import MCWDClassification.Prop52HyperbolicPairSeparation

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Full boundary pairs of small generators cannot coalesce in a
hyperbolic retained-limit branch. Powers are taken before passing to the
limit, so the generators' convergence to identity loses no axis data. -/
theorem prop52_geometric_hyperbolic_pair_limits_distinct
    (J : ℕ → ClosedSubgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut))
    (hdisc : ∀ n, DiscreteTopology (J n))
    (htors : ∀ n, IsTorsionFreeSubgroup (J n).toSubgroup)
    (hstagefree : ∀ n (e : J n), e ≠ 1 → ∀ v : unitDisc, e.val.val v ≠ v)
    (hfree : ∀ σ : H, σ ≠ 1 → ∀ v : unitDisc, σ.val.val v ≠ v)
    (hcomm : ∀ σ τ : H, Commute σ.val τ.val)
    (σ : H) (hσ : σ ≠ 1) (x y : ClosedDisc) (hxy : x ≠ y)
    (hx : x ∈ discBoundaryFixedPoints σ.val) (hy : y ∈ discBoundaryFixedPoints σ.val)
    (γ : ∀ n, J n) (hne : ∀ n, γ n ≠ 1)
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a b : ℕ → ClosedDisc)
    (hpair : ∀ n, discBoundaryFixedPoints (γ n).val = {a n, b n})
    {p q : ClosedDisc} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) :
    p ≠ q := by
  obtain ⟨η, m, k, hηH, _, hηne, hk, hpow⟩ :=
    prop52_geometric_limit_power_witnesses_in_nhds J (H : Set DiscAut) hlim
      hdisc htors γ hne hγ
      (show (univ : Set DiscAut) ∈ 𝓝 (1 : DiscAut) from univ_mem)
  have hsf (n : ℕ) : conj (((γ (k n)).val ^ m (k n)).val.symm discZero : ℂ) *
      ((a (k n) : ℂ) + (b (k n) : ℂ)) +
      ((discAutCircle ((γ (k n)).val ^ m (k n)) : ℂ) - 1) = 0 := by
    change conj (((γ (k n) ^ m (k n)).val).val.symm discZero : ℂ) *
      ((a (k n) : ℂ) + (b (k n) : ℂ)) +
      ((discAutCircle (γ (k n) ^ m (k n)).val : ℂ) - 1) = 0
    exact prop52_free_subgroup_power_boundary_pair_sum (J (k n)).toSubgroup
      (hstagefree (k n)) (γ (k n)) (hne (k n)) (a (k n)) (b (k n))
      (hpair (k n)) (m (k n))
  have hsη := prop52_boundary_pair_sum_passes_to_limit hpow
    (ha.comp hk.tendsto_atTop) (hb.comp hk.tendsto_atTop) hsf
  have hpη : p ∈ discBoundaryFixedPoints η := by
    apply prop52_boundary_fixed_point_mem_limit hpow (ha.comp hk.tendsto_atTop)
    apply Eventually.of_forall
    intro n
    apply prop52_boundary_fixed_point_mem_pow (γ (k n)).val _ (m (k n))
    rw [hpair (k n)]
    exact mem_insert _ _
  let ηH : H := ⟨η, hηH⟩
  have hηHne : ηH ≠ 1 := fun h => hηne (congrArg Subtype.val h)
  have hηfree := hfree ηH hηHne
  have hset : discBoundaryFixedPoints η = discBoundaryFixedPoints σ.val :=
    discBoundaryFixedPoints_eq_of_commute η σ.val hηfree (hfree σ hσ) (hcomm ηH σ)
  exact prop52_hyperbolic_boundary_pair_distinct_of_sum η hηfree x y hxy
    (by rw [hset]; exact hx) (by rw [hset]; exact hy) p q hpη hsη

namespace PreferredDiscLift.AnnularCoordinateData

/-- The actual retained limit with two endpoints prevents collapse of
full endpoint pairs of any nonidentity small actual deck returns. -/
theorem prop52_actual_hyperbolic_pair_limits_distinct
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (x y : ClosedDisc) (hxy : x ≠ y)
    (hx : x ∈ discBoundaryFixedPoints σ.val) (hy : y ∈ discBoundaryFixedPoints σ.val)
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a b : ℕ → ClosedDisc)
    (hpair : ∀ n, discBoundaryFixedPoints (γ n).val = {a n, b n})
    {p q : ClosedDisc} (ha : Tendsto a atTop (𝓝 p)) (hb : Tendsto b atTop (𝓝 q)) :
    p ≠ q := by
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  exact prop52_geometric_hyperbolic_pair_limits_distinct J H hlim
    (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)))
    (fun τ hτ => P.limit_deck_fixed_point_free H hgeom τ.val τ.property
      (fun h => hτ (Subtype.ext h))) A.prop52_retained_limit_commute
    σ hσ x y hxy hx hy γ hne hγ a b hpair ha hb

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
