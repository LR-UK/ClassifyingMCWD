module
public import MCWDClassification.ContinuousCurveRoots

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Every continuous complex-valued real curve has a continuous n-th root
for n positive, including at zeroes. Branches are chosen separately on the
nonzero components; their moduli guarantee continuity at all zeroes. -/
theorem exists_continuous_root_real_curve
    (g : C(ℝ, ℂ)) (n : ℕ) (hn : n ≠ 0) :
    ∃ h : C(ℝ, ℂ), ∀ x, h x ^ n = g x := by
  classical
  let S : Set ℝ := {x | g x ≠ 0}
  have hSo : IsOpen S := (isClosed_eq g.continuous continuous_const).isOpen_compl
  let good : Set ℝ → Prop := fun U => IsConnected U ∧ IsOpen U ∧ U ⊆ S
  have hex (U : Set ℝ) (hU : good U) :
      ∃ h : ℝ → ℂ, ContinuousOn h U ∧ ∀ x, h x ^ n = g x :=
    exists_continuous_root_on_real_component g g.continuous n hn U hU.1 hU.2.1 hU.2.2
  let branch : Set ℝ → ℝ → ℂ := fun U => if hU : good U then (hex U hU).choose else fun _ => 0
  have hb (U : Set ℝ) (hU : good U) :
      ContinuousOn (branch U) U ∧ ∀ x, branch U x ^ n = g x := by
    simpa only [branch, dite_eq_left hU] using (hex U hU).choose_spec
  have hgood (x : ℝ) (hx : x ∈ S) : good (connectedComponentIn S x) :=
    ⟨isConnected_connectedComponentIn_iff.mpr hx, hSo.connectedComponentIn,
      connectedComponentIn_subset _ _⟩
  let h : ℝ → ℂ := fun x => if g x = 0 then 0 else branch (connectedComponentIn S x) x
  have hpow (x : ℝ) : h x ^ n = g x := by
    by_cases hx : g x = 0
    · simp [h, hx, hn]
    · simpa only [h, ite_eq_right hx] using (hb _ (hgood x hx)).2 x
  have hcont : Continuous h := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : g x = 0
    · exact continuousAt_root_of_zero g h n hpow x g.continuous.continuousAt hx
    · have hmem : x ∈ connectedComponentIn S x := mem_connectedComponentIn hx
      have hnhds := hSo.connectedComponentIn.mem_nhds hmem
      have heq : h =ᶠ[𝓝 x] branch (connectedComponentIn S x) := by
        filter_upwards [hnhds] with y hy
        have hyS : g y ≠ 0 := connectedComponentIn_subset S x hy
        have he : connectedComponentIn S y = connectedComponentIn S x :=
          (connectedComponentIn_eq hy).symm
        simp only [h, ite_eq_right hyS, he]
      exact ((hb _ (hgood x hx)).1.continuousAt hnhds).congr heq.symm
  exact ⟨⟨h, hcont⟩, hpow⟩

end MCWDClassification
