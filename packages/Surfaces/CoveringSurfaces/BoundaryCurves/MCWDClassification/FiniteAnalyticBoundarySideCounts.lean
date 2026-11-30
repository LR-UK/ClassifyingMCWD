module
public import MCWDClassification.FiniteBoundarySheetCoordinates
public import MCWDClassification.NoncriticalInfiniteFibreMultiplicity
public import Mathlib.Data.Set.Card.Arithmetic
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification
/-- Actual disjoint inverse branches add as NAMED branches. Two branches
with identical or opposite target sides are not identified. -/
theorem fibreMultiplicity_disjoint_branch_sum {β : Type*} [Fintype β]
    (f : ℂ → ℂ) (C : Set ℂ) (q : β → OpenPartialHomeomorph ℂ ℂ)
    (hq : ∀ p,(q p : ℂ → ℂ) = f)
    (ha : ∀ p,AnalyticOnNhd ℂ (q p) (q p).source)
    (hdis : Pairwise (fun p j => Disjoint (q p).source (q j).source)) (y : ℂ) :
    fibreMultiplicity f (C ∩ ⋃ p,(q p).source) y =
      ∑ p : β,fibreMultiplicity f (C ∩ (q p).source) y := by
  classical
  have hf (p : β) : AnalyticOnNhd ℂ f (q p).source := by simpa only [hq p] using ha p
  have hi (p : β) : InjOn f (q p).source := by simpa only [hq p] using (q p).injOn
  have hd (p : β) {z : ℂ} (hz : z ∈ (q p).source) : deriv f z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn (hf p).differentiableOn (q p).open_source (hi p) hz
  have hfu : AnalyticOnNhd ℂ f (C ∩ ⋃ p,(q p).source) := by
    intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz.2
    exact hf p z hp
  have hdu : ∀ z ∈ (C ∩ ⋃ p,(q p).source) ∩ f ⁻¹' {y},deriv f z ≠ 0 := by
    intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz.1.2
    exact hd p hp
  rw [fibreMultiplicity_eq_encard_of_noncritical_fibre hfu hdu]
  have heq : (C ∩ ⋃ p,(q p).source) ∩ f ⁻¹' {y} =
      ⋃ p : β,(C ∩ (q p).source) ∩ f ⁻¹' {y} := by
    ext z
    simp only [mem_inter_iff,mem_iUnion]
    aesop
  have hparts : Pairwise (fun p j : β => Disjoint
      ((C ∩ (q p).source) ∩ f ⁻¹' {y}) ((C ∩ (q j).source) ∩ f ⁻¹' {y})) := by
    intro p j hpj
    exact (hdis hpj).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  rw [heq,encard_iUnion_of_finite hparts,finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro p _
  exact (fibreMultiplicity_eq_encard_of_noncritical_fibre
    ((hf p).mono inter_subset_right) (fun z hz => hd p hz.1.2)).symm

/-- The actual finite boundary branch family has a derived finite side
count on a common target neighbourhood. The local source and side charts,
disjointness and count identities are outputs, not layer certificates. -/
theorem exists_finite_boundary_side_counts {f : ℂ → ℂ} {C B : Set ℂ}
    (hC : IsOpen C) (hCc : IsConnected C)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A) (hB : B.Finite)
    (hBfront : B ⊆ frontier C) (hf : AnalyticOnNhd ℂ f B)
    (hd : ∀ p ∈ B,deriv f p ≠ 0) (y₀ : ℂ) (hval : ∀ p ∈ B,f p = y₀) :
    letI := hB.fintype
    ∃ (O : Set ℂ) (q t : B → OpenPartialHomeomorph ℂ ℂ),
      IsOpen O ∧ y₀ ∈ O ∧ Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
      (∀ p : B,p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target ∧
        (t p).source = (q p).target ∧ t p y₀ = 0 ∧ O ⊆ (q p).target ∧
        ∀ y ∈ O,fibreMultiplicity f (C ∩ (q p).source) y = if (t p y).re < 0 then 1 else 0) ∧
      ∀ y ∈ O,fibreMultiplicity f (C ∩ ⋃ p,(q p).source) y =
        ∑ p : B,(if (t p y).re < 0 then (1 : ℕ∞) else 0) := by
  classical
  let := hB.fintype
  obtain ⟨O,q,t,hO,hyO,hpair,hbranches⟩ :=
    exists_finite_boundary_sheet_coordinates hC hCc J hJ hdis hfront hB hBfront hf hd y₀ hval
  refine ⟨O,q,t,hO,hyO,hpair,hbranches,?_⟩
  intro y hy
  rw [fibreMultiplicity_disjoint_branch_sum f C q
    (fun p => (hbranches p).2.1) (fun p => (hbranches p).2.2.1) hpair]
  exact Finset.sum_congr rfl (fun p _ => (hbranches p).2.2.2.2.2.2.2 y hy)
end MCWDClassification
