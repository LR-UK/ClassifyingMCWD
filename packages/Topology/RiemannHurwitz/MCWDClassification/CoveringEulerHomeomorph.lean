module
public import MCWDClassification.CoveringHomologicalEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- Transfer covering Euler multiplicativity along an actual target
triangulation. Both Euler characteristics refer to the original spaces. -/
theorem finite_covering_euler_of_base_homeomorph
    (k : Type) [Field k] {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [TopologicalSpace Y]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (e : K.space ≃ₜ Y)
    (p : X → Y) (hp : IsCoveringMap p)
    (hfin : ∀ y : Y, (p ⁻¹' {y}).Finite)
    (d : ℕ) (hdegree : ∀ y : Y, Nat.card {x : X // p x = y} = d) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) = (d : ℤ) * eulerChar k (TopCat.of Y) := by
  let q : X → K.space := e.symm ∘ p
  have hq : IsCoveringMap q := hp.homeomorph_comp e.symm
  have hiff (y : K.space) (x : X) : q x = y ↔ p x = e y := by
    constructor
    · intro h
      exact (e.apply_symm_apply (p x)).symm.trans (congrArg e h)
    · intro h
      change e.symm (p x) = y
      rw [h, e.symm_apply_apply]
  have hqfin (y : K.space) : (q ⁻¹' {y}).Finite := by
    have heq : q ⁻¹' {y} = p ⁻¹' {e y} := Set.ext (fun x => hiff y x)
    rw [heq]
    exact hfin (e y)
  have hqdegree (y : K.space) : Nat.card {x : X // q x = y} = d :=
    (Nat.card_congr (Equiv.subtypeEquivRight (hiff y))).trans (hdegree (e y))
  obtain ⟨hH, hχ⟩ := finite_covering_euler_characteristic k K q hq hqfin d hqdegree
  refine ⟨hH, hχ.trans ?_⟩
  rw [eulerChar_eq_of_homeomorph k (X := TopCat.of K.space)
    (Y := TopCat.of Y) e]

end MCWDClassification
