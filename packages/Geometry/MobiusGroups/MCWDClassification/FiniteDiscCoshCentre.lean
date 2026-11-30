module
public import MCWDClassification.FiniteDiscCoshEnergy
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

theorem continuous_discFiniteCoshEnergy (p : ℕ → unitDisc) (n : ℕ) :
    Continuous (discFiniteCoshEnergy p n) := by
  apply continuous_finsetSum
  intro j hj
  simpa only [Function.comp_def, RiemannDynamics.hyperbolicDistDisk_comm] using
    Real.continuous_cosh.comp (disc_distance_continuous (p j))

/-- Proper hyperbolic balls provide a minimizer of every nonempty finite
cosine-distance energy. -/
theorem exists_minimizer_discFiniteCoshEnergy (p : ℕ → unitDisc) (n : ℕ) (hn : 0 < n) :
    ∃ a : unitDisc, ∀ x, discFiniteCoshEnergy p n a ≤ discFiniteCoshEnergy p n x := by
  let E := discFiniteCoshEnergy p n
  have hnonneg (x : unitDisc) : 0 ≤ E x :=
    Finset.sum_nonneg (fun j _ => (Real.cosh_pos _).le)
  have hbound (x : unitDisc) :
      Real.cosh (RiemannDynamics.hyperbolicDistDisk (p 0 : ℂ) (x : ℂ)) ≤ E x := by
    have h : Real.cosh (RiemannDynamics.hyperbolicDistDisk (x : ℂ) (p 0 : ℂ)) ≤ E x :=
      Finset.single_le_sum
      (s := Finset.range n)
      (f := fun j => Real.cosh (RiemannDynamics.hyperbolicDistDisk (x : ℂ) (p j : ℂ)))
      (fun j _ => (Real.cosh_pos _).le) (Finset.mem_range.2 hn)
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using h
  let R := Real.arcosh (E (p 0) + 1)
  have hR : 0 ≤ R := Real.arcosh_nonneg (by linarith [hnonneg (p 0)])
  have hcosh : Real.cosh R = E (p 0) + 1 :=
    Real.cosh_arcosh (by linarith [hnonneg (p 0)])
  let K : Set unitDisc := {x | RiemannDynamics.hyperbolicDistDisk (p 0 : ℂ) (x : ℂ) ≤ R}
  have hK : IsCompact K := disc_sublevel_isCompact (p 0) R
  have hp : p 0 ∈ K := by
    change RiemannDynamics.hyperbolicDistDisk (p 0 : ℂ) (p 0 : ℂ) ≤ R
    simpa only [RiemannDynamics.hyperbolicDistDisk_self] using hR
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn ⟨p 0, hp⟩
    (continuous_discFiniteCoshEnergy p n).continuousOn
  refine ⟨a, fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact hmin hx
  · have hxR : R < RiemannDynamics.hyperbolicDistDisk (p 0 : ℂ) (x : ℂ) := lt_of_not_ge hx
    have hc : Real.cosh R < Real.cosh
        (RiemannDynamics.hyperbolicDistDisk (p 0 : ℂ) (x : ℂ)) := by
      apply Real.cosh_lt_cosh.mpr
      simpa only [abs_of_nonneg hR, abs_of_nonneg
        (RiemannDynamics.hyperbolicDistDisk_nonneg _ _)] using hxR
    have hEa : E a ≤ E (p 0) := hmin hp
    have hEx := hbound x
    change E a ≤ E x
    linarith

end MCWDClassification
