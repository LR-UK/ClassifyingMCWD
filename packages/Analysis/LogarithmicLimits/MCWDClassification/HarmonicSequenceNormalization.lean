module
public import MCWDClassification.HarmonicSequenceWithRange
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Constant division preserves the reused chart-local notion of harmonicity. -/
theorem mharmonicOn_div_const {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (S : Set M) (hu : RiemannDynamics.MHarmonicOn u S) (c : ℝ) :
    RiemannDynamics.MHarmonicOn (fun x => u x / c) S := by
  intro x hx
  have hh := (hu x hx).const_smul (c := c⁻¹)
  change InnerProductSpace.HarmonicAt (fun y => c⁻¹ * u ((chartAt ℂ x).symm y)) _ at hh
  simpa only [RiemannDynamics.MHarmonicAt, comp_def, Pi.smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

/-- Nonzero constant division preserves each connected level component exactly. -/
theorem levelComponent_div_const {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) (c : ℝ) (hc : c ≠ 0) (x : X) :
    levelComponent (fun y => u y / c) x = levelComponent u x := by
  unfold levelComponent
  congr 1
  ext y
  exact div_left_inj' hc

/-- Normalize the same positive harmonic sequence, retaining its recursion
and connected leaves as well as its exact union range. -/
theorem normalize_positive_harmonic_sequence (F : HyperbolicSystem)
    (u : ∀ n, C(F.U n, ℝ)) (height : ℝ) (hh : 0 < height)
    (hu : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hp : ∀ n x, 0 < u n x)
    (hr : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hU : (⋃ n, range (u n)) = Ioo 0 height) :
    ∃ v : ∀ n, C(F.U n, ℝ),
      (∀ n x, v n x = u n x / height) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (v n) univ ∧
        (∀ x, 0 < v n x) ∧
        (∀ x, v n x = v (n + 1) (F.map n x)) ∧
        (∀ x y, v n x = v n y ↔ u n x = u n y) ∧
        ∀ x, levelComponent (v n : F.U n → ℝ) x = levelComponent (u n : F.U n → ℝ) x) ∧
      (⋃ n, range (v n)) = Ioo (0 : ℝ) 1 := by
  let v : ∀ n, C(F.U n, ℝ) := fun n =>
    ⟨fun x => u n x / height, (u n).continuous.div_const height⟩
  refine ⟨v, fun _ _ => rfl, ?_, ?_⟩
  · intro n
    refine ⟨mharmonicOn_div_const (u n) univ (hu n) height,
      (fun x => div_pos (hp n x) hh), ?_, ?_, ?_⟩
    · intro x
      exact congrArg (fun t : ℝ => t / height) (hr n x)
    · intro x y
      exact div_left_inj' (ne_of_gt hh)
    · intro x
      exact levelComponent_div_const (u n) height (ne_of_gt hh) x
  · exact iUnion_range_div_height F.U (fun n => u n) height hh hU

end MCWDClassification

