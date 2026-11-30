module
public import MCWDClassification.DiscBoundaryFixedPoints
public import MCWDClassification.DiscAutomorphismParameterTopology

@[expose] public section
open Set Function Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A boundary fixed point remains fixed by every nonnegative power. -/
theorem prop52_boundary_fixed_point_mem_pow (e : DiscAut) {a : ClosedDisc}
    (ha : a ∈ discBoundaryFixedPoints e) (m : ℕ) :
    a ∈ discBoundaryFixedPoints (e ^ m) := by
  refine ⟨ha.1, ?_⟩
  induction m with
  | zero => exact discAutClosedSelfMap_one a
  | succ m hm => rw [pow_succ, discAutClosedSelfMap_mul, ha.2, hm]

/-- Joint continuity of the already constructed closed-disc extension
keeps boundary fixed points fixed under converging automorphisms and points. -/
theorem prop52_boundary_fixed_point_mem_limit
    {ι : Type*} {l : Filter ι} [NeBot l]
    {e : ι → DiscAut} {f : DiscAut} {a : ι → ClosedDisc} {b : ClosedDisc}
    (he : Tendsto e l (𝓝 f)) (ha : Tendsto a l (𝓝 b))
    (hf : ∀ᶠ i in l, a i ∈ discBoundaryFixedPoints (e i)) :
    b ∈ discBoundaryFixedPoints f := by
  have hnorm : Tendsto (fun i => ‖(a i : ℂ)‖) l (𝓝 ‖(b : ℂ)‖) :=
    (continuous_norm.comp continuous_subtype_val).continuousAt.tendsto.comp ha
  have hnormone : Tendsto (fun i => ‖(a i : ℂ)‖) l (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (hf.mono (fun i hi => hi.1.symm))
  refine ⟨tendsto_nhds_unique hnorm hnormone, ?_⟩
  apply Subtype.ext
  have hformula : Tendsto (fun i => discAutClosedFormula (e i) (a i)) l
      (𝓝 (discAutClosedFormula f b)) :=
    continuous_discAutClosedFormula.continuousAt.tendsto.comp (he.prodMk_nhds ha)
  have hpoint : Tendsto (fun i => discAutClosedFormula (e i) (a i)) l (𝓝 (b : ℂ)) := by
    have hc := continuous_subtype_val.continuousAt.tendsto.comp ha
    apply hc.congr'
    filter_upwards [hf] with i hi
    exact (congrArg Subtype.val hi.2).symm
  exact tendsto_nhds_unique hformula hpoint

/-- Every sequence of boundary fixed points of small generators has a
subsequence converging to a fixed point of any nonidentity power limit.
This controls the boundary parameters needed for varying strip coordinates
without assuming convergence of those coordinates. -/
theorem prop52_boundary_fixed_points_subsequence_of_power_limit
    (e : ℕ → DiscAut) (m : ℕ → ℕ) {f : DiscAut}
    (he : Tendsto (fun n => e n ^ m n) atTop (𝓝 f))
    (a : ℕ → ClosedDisc) (ha : ∀ n, a n ∈ discBoundaryFixedPoints (e n)) :
    ∃ (b : ClosedDisc) (k : ℕ → ℕ), b ∈ discBoundaryFixedPoints f ∧
      StrictMono k ∧ Tendsto (a ∘ k) atTop (𝓝 b) := by
  obtain ⟨b, _, k, hk, hb⟩ := isCompact_univ.tendsto_subseq
    (fun n => show a n ∈ (univ : Set ClosedDisc) from mem_univ _)
  refine ⟨b, k, ?_, hk, hb⟩
  apply prop52_boundary_fixed_point_mem_limit (he.comp hk.tendsto_atTop) hb
  exact Eventually.of_forall (fun n => prop52_boundary_fixed_point_mem_pow
    (e (k n)) (ha (k n)) (m (k n)))

end MCWDClassification
