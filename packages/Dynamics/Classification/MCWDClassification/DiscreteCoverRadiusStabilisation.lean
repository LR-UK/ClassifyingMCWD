module
public import MCWDClassification.DiscreteGeometricExhaustion
public import MCWDClassification.MinimisingDeckDisplacement
public import MCWDClassification.InjectivityDisplacement

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- A nontrivial closed discrete disc group has a shortest nonidentity
zero displacement: minimise over the finite set bounded by any candidate.
This is the minimum used in the author's revised Theorem 6.1 proof. -/
theorem exists_minimum_nonidentity_displacement
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hne : ∃ e : H, e.val ≠ 1) :
    ∃ e : H, e.val ≠ 1 ∧ ∀ g : H, g.val ≠ 1 →
      RiemannDynamics.hyperbolicDistDisk 0 (e.val.val discZero : ℂ) ≤
      RiemannDynamics.hyperbolicDistDisk 0 (g.val.val discZero : ℂ) := by
  obtain ⟨e₀, he₀⟩ := hne
  let d : H → ℝ := fun e => RiemannDynamics.hyperbolicDistDisk 0 (e.val.val discZero : ℂ)
  let S : Set H := {e | e.val ≠ 1 ∧ d e ≤ d e₀}
  have hS : S.Finite :=
    (finite_subgroup_elements_in_compact H
      (isCompact_discAut_zero_displacement (d e₀))).subset (fun e he => he.2)
  obtain ⟨e, he, hm⟩ := Set.exists_min_image S d hS ⟨e₀, he₀, le_rfl⟩
  refine ⟨e, he.1, fun g hg => ?_⟩
  by_cases hle : d g ≤ d e₀
  · exact hm g ⟨hg, hle⟩
  · exact he.2.trans (le_of_not_ge hle)

/-- Discrete geometric exhaustion stabilises the zero-fibre injectivity
radius. This includes the trivial-group case, where the radius is infinite.
No connectivity conclusion is asserted. -/
theorem cover_radii_stabilise_of_discrete_geometric_limit
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, T2Space (M n)]
    [∀ n, ConnectedSpace (M n)] [∀ n, ChartedSpace ℂ (M n)]
    [∀ n, IsManifold 𝓘(ℂ) 1 (M n)] (p : ∀ n, DiscCover (M n))
    (H : ClosedSubgroup DiscAut) [DiscreteTopology H]
    (hsub : ∀ n, discDeckGroup (p n) ≤ H.toSubgroup)
    (hlim : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (p n) : Set DiscAut)) (H : Set DiscAut)) :
    ∃ N : ℕ, ∀ n ≥ N,
      injectivityRadius (p n) ((p n).projection discZero) =
      injectivityRadius (p N) ((p N).projection discZero) := by
  by_cases hne : ∃ e : H, e.val ≠ 1
  · obtain ⟨e, he, hm⟩ := exists_minimum_nonidentity_displacement H hne
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_mem_of_discrete_geometric_limit H _ hsub hlim e)
    have heq (n : ℕ) (hn : N ≤ n) :
        injectivityRadius (p n) ((p n).projection discZero) =
        ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (e.val.val discZero : ℂ) / 2) := by
      apply le_antisymm
      · exact injectivityRadius_le_half_deck_displacement (p n) ⟨e.val, hN n hn⟩
          (fun h => he (congrArg Subtype.val h)) discZero
      · rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num only [ENNReal.ofReal_ofNat]
        apply half_fibre_minimum_le_injectivityRadius (p n) discZero
        intro b hb hb0
        obtain ⟨g, hg⟩ := exists_discDeckGroup_element (p n) discZero b hb.symm
        have hg1 : g.val ≠ 1 := by
          intro h
          apply hb0
          rw [← hg, h]
          rfl
        have h := hm ⟨g.val, hsub n g.property⟩ hg1
        change RiemannDynamics.hyperbolicDistDisk 0 (e.val.val discZero : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk 0 (g.val.val discZero : ℂ) at h
        rw [hg] at h
        simpa only [discZero] using h
    exact ⟨N, fun n hn => (heq n hn).trans (heq N le_rfl).symm⟩
  · have htop (n : ℕ) : injectivityRadius (p n) ((p n).projection discZero) = ⊤ := by
      have hsc : SimplyConnectedSpace (M n) := by
        by_contra hnot
        obtain ⟨g, hg, _⟩ := exists_minimising_deck_displacement (p n) hnot
        apply hne
        refine ⟨⟨g.val, hsub n g.property⟩, ?_⟩
        intro h
        exact hg (Subtype.ext h)
      let := hsc
      exact injectivityRadius_eq_top_of_simplyConnected (p n) _
    exact ⟨0, fun n _ => (htop n).trans (htop 0).symm⟩

end MCWDClassification
