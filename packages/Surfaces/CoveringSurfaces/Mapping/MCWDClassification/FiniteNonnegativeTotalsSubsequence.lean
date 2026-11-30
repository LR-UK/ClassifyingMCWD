module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology BigOperators
namespace MCWDClassification

/-- Finite nonnegative perimeter totals with one asymptotic TOTAL budget
have a common cofinal subsequence of coordinate limits whose sum respects
that SAME budget. Reuses Mathlib compact intervals and sequential
compactness. No convergence, subsequence or limit budget is an input;
the empty finite family is included. -/
theorem exists_strictMono_subseq_nonnegative_finite_totals
    {N : ℕ} (L : ℕ → Fin N → ℝ) (B : ℝ)
    (hNonneg : ∀ n j,0 ≤ L n j)
    (hBudget : ∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,(∑ j : Fin N,L n j) ≤ B+ε) :
    ∃ (ell : Fin N → ℝ) (phi : ℕ → ℕ),StrictMono phi ∧
      (∀ j,Tendsto (fun n => L (phi n) j) atTop (𝓝 (ell j))) ∧
      (∀ j,0 ≤ ell j) ∧ (∑ j : Fin N,ell j) ≤ B := by
  classical
  have hBox : ∀ᶠ n in atTop,L n ∈ Icc (0 : Fin N → ℝ) (fun _ => B+1) := by
    filter_upwards [hBudget 1 (by norm_num)] with n hn
    refine ⟨fun j => hNonneg n j,?_⟩
    intro j
    have hle : L n j ≤ ∑ k : Fin N,L n k :=
      Finset.single_le_sum (fun k _ => hNonneg n k) (Finset.mem_univ j)
    exact hle.trans hn
  obtain ⟨ell,hEll,phi,hPhi,hConv⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : Fin N → ℝ) (fun _ => B+1))).tendsto_subseq' hBox.frequently
  have hCoord (j : Fin N) : Tendsto (fun n => L (phi n) j) atTop (𝓝 (ell j)) := by
    simpa only [Function.comp_def] using (tendsto_pi_nhds.mp hConv) j
  refine ⟨ell,phi,hPhi,hCoord,(fun j => hEll.1 j),?_⟩
  have hSum : Tendsto (fun n => ∑ j : Fin N,L (phi n) j) atTop (𝓝 (∑ j : Fin N,ell j)) :=
    tendsto_finsetSum _ (fun j _ => hCoord j)
  apply le_of_forall_pos_le_add
  intro ε hε
  exact le_of_tendsto hSum (hPhi.tendsto_atTop.eventually (hBudget ε hε))
end MCWDClassification
