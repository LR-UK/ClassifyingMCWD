module
public import MCWDClassification.Prop52RetainedBoundaryLimits

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A limit of boundary endpoints of small discrete generators is fixed
by every nonidentity element of the same commuting free geometric limit.
This form also applies after passing to any subsequence of stage groups. -/
theorem prop52_boundary_endpoint_limit_fixed_by_geometric_group
    (J : ℕ → ClosedSubgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut))
    (hdisc : ∀ n, DiscreteTopology (J n))
    (htors : ∀ n, IsTorsionFreeSubgroup (J n).toSubgroup)
    (hfree : ∀ σ : H, σ ≠ 1 → ∀ v : unitDisc, σ.val.val v ≠ v)
    (hcomm : ∀ σ τ : H, Commute σ.val τ.val)
    (γ : ∀ n, J n) (hne : ∀ n, γ n ≠ 1)
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a : ℕ → ClosedDisc) {b : ClosedDisc}
    (ha : ∀ n, a n ∈ discBoundaryFixedPoints (γ n).val)
    (hb : Tendsto a atTop (𝓝 b)) :
    ∀ σ : H, σ ≠ 1 → b ∈ discBoundaryFixedPoints σ.val := by
  obtain ⟨η, m, k, hηH, _, hηne, hk, hpow⟩ :=
    prop52_geometric_limit_power_witnesses_in_nhds J (H : Set DiscAut) hlim
      hdisc htors γ hne hγ
      (show (univ : Set DiscAut) ∈ 𝓝 (1 : DiscAut) from univ_mem)
  have hbη : b ∈ discBoundaryFixedPoints η := by
    apply prop52_boundary_fixed_point_mem_limit hpow (hb.comp hk.tendsto_atTop)
    exact Eventually.of_forall (fun n => prop52_boundary_fixed_point_mem_pow
      (γ (k n)).val (ha (k n)) (m (k n)))
  intro σ hσ
  exact discBoundaryFixedPoints_subset_of_commute η σ.val hηne (hfree σ hσ)
    (hcomm ⟨η, hηH⟩ σ) hbη

/-- In the one-fixed-point limit branch, EVERY choice of boundary endpoint
of the small generators converges to that endpoint. Compactness and the
actual power-limit argument establish convergence; it is not an input. -/
theorem prop52_boundary_endpoints_tendsto_singleton
    (J : ℕ → ClosedSubgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut))
    (hdisc : ∀ n, DiscreteTopology (J n))
    (htors : ∀ n, IsTorsionFreeSubgroup (J n).toSubgroup)
    (hfree : ∀ σ : H, σ ≠ 1 → ∀ v : unitDisc, σ.val.val v ≠ v)
    (hcomm : ∀ σ τ : H, Commute σ.val τ.val)
    (σ : H) (hσ : σ ≠ 1) (p : ClosedDisc)
    (hp : discBoundaryFixedPoints σ.val = {p})
    (γ : ∀ n, J n) (hne : ∀ n, γ n ≠ 1)
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a : ℕ → ClosedDisc) (ha : ∀ n, a n ∈ discBoundaryFixedPoints (γ n).val) :
    Tendsto a atTop (𝓝 p) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro b hb
  obtain ⟨k, hk, hbk⟩ := hb.tendsto_subseq
  have hfixed := prop52_boundary_endpoint_limit_fixed_by_geometric_group
    (fun n => J (k n)) H (hlim.subsequence hk)
    (fun n => hdisc (k n)) (fun n => htors (k n)) hfree hcomm
    (fun n => γ (k n)) (fun n => hne (k n)) (hγ.comp hk.tendsto_atTop)
    (a ∘ k) (fun n => ha (k n)) hbk σ hσ
  simpa only [hp, mem_singleton_iff] using hfixed

namespace PreferredDiscLift.AnnularCoordinateData

/-- The actual retained thin-system limit therefore forces the full-disc
boundary parameters to converge in its parabolic branch, independently of
which endpoints were selected at the finite stages. -/
theorem prop52_actual_parabolic_boundary_endpoints_tendsto
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p : ClosedDisc)
    (hp : discBoundaryFixedPoints σ.val = {p})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a : ℕ → ClosedDisc) (ha : ∀ n, a n ∈ discBoundaryFixedPoints (γ n).val) :
    Tendsto a atTop (𝓝 p) := by
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  apply prop52_boundary_endpoints_tendsto_singleton J H hlim
    (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff)))
    (fun τ hτ => P.limit_deck_fixed_point_free H hgeom τ.val τ.property
      (fun h => hτ (Subtype.ext h))) A.prop52_retained_limit_commute σ hσ p hp γ hne hγ a ha

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
