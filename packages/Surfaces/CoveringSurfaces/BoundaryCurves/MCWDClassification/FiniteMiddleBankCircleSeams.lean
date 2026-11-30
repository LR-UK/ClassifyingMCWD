module
public import MCWDClassification.FiniteClosedPieceArcAssignment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The seams of the ORIGINAL middle banks and original vertex circles
are derived from their endpoint data. All bank-bank and circle-circle
intersections are excluded; a bank-circle intersection is one of that
bank's two retained endpoints. Both bank labels remain distinct. -/
theorem finite_middle_bank_circle_seams
    {ι κ : Type*} [Finite ι] [Finite κ]
    (γ : ι → ℝ → ℂ) (l r : ι → ℝ) (c : κ → ℂ) (ρ : ℝ)
    (hc : ∀ i,ContinuousOn (γ i) (Icc (l i) (r i)))
    (hbank : Pairwise (Disjoint on fun i => γ i '' Icc (l i) (r i)))
    (hdisk : Pairwise (Disjoint on fun j => closedBall (c j) ρ))
    (hends : ∀ i j,∀ z ∈ γ i '' Icc (l i) (r i),z ∈ sphere (c j) ρ →
      z = γ i (l i) ∨ z = γ i (r i)) :
    let P : Sum ι κ → Set ℂ := Sum.elim (fun i => γ i '' Icc (l i) (r i)) (fun j => sphere (c j) ρ)
    let M : Set ℂ := (range fun i => γ i (l i)) ∪ (range fun i => γ i (r i))
    M.Finite ∧ (∀ i,IsCompact (P i)) ∧
      (∀ i j,i ≠ j → P i ∩ P j ⊆ M) := by
  dsimp only
  refine ⟨Set.finite_range _ |>.union (Set.finite_range _),?_,?_⟩
  · intro i
    cases i with
    | inl i => exact isCompact_Icc.image_of_continuousOn (hc i)
    | inr j => exact isCompact_sphere (c j) ρ
  · intro i j hij z hz
    cases i with
    | inl i =>
      cases j with
      | inl j => exact False.elim (disjoint_left.mp (hbank (fun heq => hij (congrArg Sum.inl heq))) hz.1 hz.2)
      | inr j =>
        rcases hends i j z hz.1 hz.2 with heq | heq
        · exact Or.inl ⟨i,heq.symm⟩
        · exact Or.inr ⟨i,heq.symm⟩
    | inr i =>
      cases j with
      | inl j =>
        rcases hends j i z hz.2 hz.1 with heq | heq
        · exact Or.inl ⟨j,heq.symm⟩
        · exact Or.inr ⟨j,heq.symm⟩
      | inr j => exact False.elim (disjoint_left.mp (hdisk (fun heq => hij (congrArg Sum.inr heq)))
          (sphere_subset_closedBall hz.1) (sphere_subset_closedBall hz.2))
end MCWDClassification
