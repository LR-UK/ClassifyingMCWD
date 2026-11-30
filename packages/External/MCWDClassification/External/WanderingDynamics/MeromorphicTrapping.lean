module
public import MCWDClassification.External.WanderingDynamics.MeromorphicDynamics
public import MCWDClassification.External.WanderingDynamics.PreimageTailClosure

@[expose] public section

open Set Filter Function
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Constant non-autonomous systems give ordinary iterates. -/
theorem finiteComposition_constant {E : Type*} (f : E → E) (n : ℕ) :
    FunctionTheory.finiteComposition (fun _ => f) n = f^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [FunctionTheory.finiteComposition, ih, Function.iterate_succ']

namespace PlaneMeromorphicMap

/-- A valid finite orbit entering a regular invariant trapping set remains
valid and trapped for all later times. -/
theorem valid_and_trapped_of_finite_prefix
    (f : PlaneMeromorphicMap) {B : Set ℂ} (hB : B ⊆ f.regularSet)
    (hmap : MapsTo f.representative B B)
    {z : ℂ} {n : ℕ}
    (hprefix : ∀ k < n, (f.representative^[k]) z ∈ f.regularSet)
    (hend : (f.representative^[n]) z ∈ B) :
    z ∈ f.validOrbitSet ∩ ComplexDynamics.trappedSet f.representative B := by
  refine ⟨?_, ComplexDynamics.mem_trappedSet_of_iterate_mem hmap hend⟩
  intro k
  by_cases hk : k < n
  · exact hprefix k hk
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hB ((hmap.iterate i) hend)

/-- Every domain-valid preimage of a regular barrier has a valid orbit
eventually trapped in the same compact disc. -/
theorem finitePreimage_subset_valid_trapped
    (f : PlaneMeromorphicMap) {Φ : MarkedHolomorphicSystem} (T : InfiniteTriangle Φ)
    (hU : ∀ m, (T.neighborhood m).carrier ⊆ f.regularSet)
    {B P : Set ℂ} (hB : B ⊆ f.regularSet) (hBB : MapsTo f.representative B B)
    (hP : P ⊆ f.regularSet) (hPB : MapsTo f.representative P B)
    (n j : ℕ) :
    finitePreimageOnDomains T (fun _ => f.representative) n j P ⊆
      f.validOrbitSet ∩ ComplexDynamics.trappedSet f.representative B := by
  rintro z ⟨hvalid, hend⟩
  have hcomp : ∀ l, FunctionTheory.finiteComposition
      (fun k => (fun _ => f.representative) (n + k)) l = f.representative^[l] :=
    fun l => finiteComposition_constant f.representative l
  simp only [hcomp] at hvalid hend
  apply f.valid_and_trapped_of_finite_prefix hB hBB (n := j - n + 1)
  · intro k hk
    by_cases hkn : k < j - n
    · exact hU (n + k) (hvalid k hkn)
    · have he : k = j - n := by omega
      subst k
      exact hP hend
  · rw [Function.iterate_succ_apply']
    exact hPB hend

end PlaneMeromorphicMap
end WanderingDynamics
