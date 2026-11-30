module
public import MCWDClassification.Prop52ActualHyperbolicEndpointLimits

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Label full endpoint pairs by proximity to one retained endpoint.
Both labels then converge in the hyperbolic geometric-limit branch. -/
theorem prop52_hyperbolic_labelled_endpoints_tendsto
    (J : ℕ → ClosedSubgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut))
    (hdisc : ∀ n, DiscreteTopology (J n))
    (htors : ∀ n, IsTorsionFreeSubgroup (J n).toSubgroup)
    (hstagefree : ∀ n (e : J n), e ≠ 1 → ∀ v : unitDisc, e.val.val v ≠ v)
    (hfree : ∀ σ : H, σ ≠ 1 → ∀ v : unitDisc, σ.val.val v ≠ v)
    (hcomm : ∀ σ τ : H, Commute σ.val τ.val)
    (σ : H) (hσ : σ ≠ 1) (p q : ClosedDisc) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {p, q})
    (γ : ∀ n, J n) (hne : ∀ n, γ n ≠ 1)
    (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1))
    (a b : ℕ → ClosedDisc)
    (hpair : ∀ n, discBoundaryFixedPoints (γ n).val = {a n, b n})
    (hnear : ∀ n, dist (a n) p ≤ dist (b n) p) :
    Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 q) := by
  have hp : p ∈ discBoundaryFixedPoints σ.val := by rw [hfixed]; exact mem_insert _ _
  have hq : q ∈ discBoundaryFixedPoints σ.val := by rw [hfixed]; exact mem_insert_of_mem _ (mem_singleton q)
  have hA : Tendsto a atTop (𝓝 p) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro r hr
    obtain ⟨k, hk, hka⟩ := hr.tendsto_subseq
    obtain ⟨s, j, hj, hjb⟩ := CompactSpace.tendsto_subseq (b ∘ k)
    let l : ℕ → ℕ := k ∘ j
    have hl : StrictMono l := hk.comp hj
    have hla : Tendsto (a ∘ l) atTop (𝓝 r) := hka.comp hj.tendsto_atTop
    have hlb : Tendsto (b ∘ l) atTop (𝓝 s) := hjb
    have hrs : r ≠ s := prop52_geometric_hyperbolic_pair_limits_distinct
      (fun n => J (l n)) H (hlim.subsequence hl)
      (fun n => hdisc (l n)) (fun n => htors (l n)) (fun n => hstagefree (l n))
      hfree hcomm σ hσ p q hpq hp hq
      (fun n => γ (l n)) (fun n => hne (l n)) (hγ.comp hl.tendsto_atTop)
      (a ∘ l) (b ∘ l) (fun n => hpair (l n)) hla hlb
    have hrfix := prop52_boundary_endpoint_limit_fixed_by_geometric_group
      (fun n => J (l n)) H (hlim.subsequence hl)
      (fun n => hdisc (l n)) (fun n => htors (l n)) hfree hcomm
      (fun n => γ (l n)) (fun n => hne (l n)) (hγ.comp hl.tendsto_atTop)
      (a ∘ l) (fun n => by rw [hpair (l n)]; exact mem_insert _ _) hla σ hσ
    have hsfix := prop52_boundary_endpoint_limit_fixed_by_geometric_group
      (fun n => J (l n)) H (hlim.subsequence hl)
      (fun n => hdisc (l n)) (fun n => htors (l n)) hfree hcomm
      (fun n => γ (l n)) (fun n => hne (l n)) (hγ.comp hl.tendsto_atTop)
      (b ∘ l) (fun n => by rw [hpair (l n)]; exact mem_insert_of_mem _ (mem_singleton _)) hlb σ hσ
    rw [hfixed] at hrfix hsfix
    rcases mem_insert_iff.mp hrfix with hrp | hrq
    · exact hrp
    · have hrq' : r = q := mem_singleton_iff.mp hrq
      have hsp : s = p := by
        rcases mem_insert_iff.mp hsfix with hsp | hsq
        · exact hsp
        · exact False.elim (hrs (hrq'.trans (mem_singleton_iff.mp hsq).symm))
      have hdist : dist r p ≤ dist s p := le_of_tendsto_of_tendsto'
        (hla.dist tendsto_const_nhds) (hlb.dist tendsto_const_nhds) (fun n => hnear (l n))
      rw [hrq', hsp, dist_self] at hdist
      exact False.elim (hpq (dist_eq_zero.mp (le_antisymm (by simpa only [dist_comm] using hdist) dist_nonneg)))
  refine ⟨hA, ?_⟩
  apply tendsto_nhds_of_unique_mapClusterPt
  intro r hr
  obtain ⟨k, hk, hkb⟩ := hr.tendsto_subseq
  have hka := hA.comp hk.tendsto_atTop
  have hpr : p ≠ r := prop52_geometric_hyperbolic_pair_limits_distinct
    (fun n => J (k n)) H (hlim.subsequence hk)
    (fun n => hdisc (k n)) (fun n => htors (k n)) (fun n => hstagefree (k n))
    hfree hcomm σ hσ p q hpq hp hq
    (fun n => γ (k n)) (fun n => hne (k n)) (hγ.comp hk.tendsto_atTop)
    (a ∘ k) (b ∘ k) (fun n => hpair (k n)) hka hkb
  have hrfix := prop52_boundary_endpoint_limit_fixed_by_geometric_group
    (fun n => J (k n)) H (hlim.subsequence hk)
    (fun n => hdisc (k n)) (fun n => htors (k n)) hfree hcomm
    (fun n => γ (k n)) (fun n => hne (k n)) (hγ.comp hk.tendsto_atTop)
    (b ∘ k) (fun n => by rw [hpair (k n)]; exact mem_insert_of_mem _ (mem_singleton _)) hkb σ hσ
  rw [hfixed] at hrfix
  rcases mem_insert_iff.mp hrfix with hrp | hrq
  · exact False.elim (hpr hrp.symm)
  · exact mem_singleton_iff.mp hrq

namespace PreferredDiscLift.AnnularCoordinateData

/-- Consistently labelled endpoint pairs for the actual small deck
returns are constructed, not assumed convergent. In particular the finite
stages are eventually hyperbolic in the hyperbolic retained-limit branch. -/
theorem prop52_exists_actual_hyperbolic_labelled_endpoints
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hgeom : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut))
    (σ : H) (hσ : σ ≠ 1) (p q : ClosedDisc) (hpq : p ≠ q)
    (hfixed : discBoundaryFixedPoints σ.val = {p, q})
    (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff)))
    (hne : ∀ n, γ n ≠ 1) (hγ : Tendsto (fun n => (γ n).val) atTop (𝓝 1)) :
    ∃ a b : ℕ → ClosedDisc,
      (∀ n, discBoundaryFixedPoints (γ n).val = {a n, b n}) ∧
      Tendsto a atTop (𝓝 p) ∧ Tendsto b atTop (𝓝 q) ∧
      ∀ᶠ n in atTop, a n ≠ b n := by
  classical
  choose x y hx hy hpair hsum using fun n => prop52_free_discAut_boundary_pair_data
    (γ n).val (discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (γ n) (hne n))
  let a (n : ℕ) : ClosedDisc := if dist (x n) p ≤ dist (y n) p then x n else y n
  let b (n : ℕ) : ClosedDisc := if dist (x n) p ≤ dist (y n) p then y n else x n
  have hab (n : ℕ) : discBoundaryFixedPoints (γ n).val = {a n, b n} := by
    dsimp [a, b]
    split_ifs with hn
    · exact hpair n
    · simpa only [pair_comm] using hpair n
  have hnear (n : ℕ) : dist (a n) p ≤ dist (b n) p := by
    dsimp [a, b]
    split_ifs with hn
    · exact hn
    · exact le_of_lt (lt_of_not_ge hn)
  let J (n : ℕ) : ClosedSubgroup DiscAut := discDeckClosedSubgroup (P.cover (n + A.cutoff))
  have hmono : StrictMono (fun n : ℕ => n + A.cutoff) :=
    fun i j hij => Nat.add_lt_add_right hij A.cutoff
  have hlim : GeometricallyConverges (fun n => (J n : Set DiscAut)) (H : Set DiscAut) :=
    (eventuallyGeometricallyConverges_subgroups_iff _ _).1 (hgeom.subsequence hmono)
  obtain ⟨ha, hb⟩ := prop52_hyperbolic_labelled_endpoints_tendsto J H hlim
    (fun n => discDeckGroup_discrete (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_torsionFree (P.cover (n + A.cutoff)))
    (fun n => discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)))
    (fun τ hτ => P.limit_deck_fixed_point_free H hgeom τ.val τ.property
      (fun h => hτ (Subtype.ext h))) A.prop52_retained_limit_commute
    σ hσ p q hpq hfixed γ hne hγ a b hab hnear
  refine ⟨a, b, hab, ha, hb, ?_⟩
  have hd := (ha.dist hb).eventually (isOpen_Ioi.mem_nhds (dist_pos.mpr hpq))
  filter_upwards [hd] with n hn
  exact dist_pos.mp hn

end PreferredDiscLift.AnnularCoordinateData
end MCWDClassification
