module
public import Schoenflies.Graph.Degree
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open scoped BigOperators Graph
namespace MCWDClassification

/-- The double-counting inequality in Ahlfors (1935), p.172, (7)--(8),
for the actual remaining named-edge dual graph after leaf removal. High vertices
have degree at least q; all other vertices have degree at least two. Loops and
parallel edges are retained. This is a graph count, not an assumption identifying
that count with the Euler characteristic of an analytic cut. -/
theorem ahlfors_finite_graph_high_degree_bound
    {α β : Type*} (G : Graph α β) [G.Finite]
    (H : α → Prop) [DecidablePred H] (q : ℝ) (hq : 2 ≤ q)
    (hmin : ∀ x ∈ G.vertexSet, 2 ≤ G.degree x)
    (hhigh : ∀ x ∈ G.vertexSet, H x → q ≤ (G.degree x : ℝ)) :
    (q - 2) * (∑ x ∈ G.vertexFinset.filter H, (G.degree x : ℝ)) ≤
      2 * q * ((G.edgeFinset.card : ℝ) - G.vertexFinset.card) := by
  classical
  have hsum : (∑ x ∈ G.vertexFinset, (G.degree x : ℝ)) =
      2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degree_eq_two_mul_card_edgeFinset
  calc
    (q - 2) * (∑ x ∈ G.vertexFinset.filter H, (G.degree x : ℝ)) =
        ∑ x ∈ G.vertexFinset, if H x then (q - 2) * (G.degree x : ℝ) else 0 := by
      rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ x ∈ G.vertexFinset, q * ((G.degree x : ℝ) - 2) := by
      apply Finset.sum_le_sum
      intro x hx
      have hxV := Graph.mem_vertexFinset.mp hx
      by_cases hh : H x
      · simp only [ite_eq_left hh]
        have hhq := hhigh x hxV hh
        nlinarith
      · simp only [ite_eq_right hh]
        have hd : (2 : ℝ) ≤ G.degree x := by exact_mod_cast hmin x hxV
        exact mul_nonneg (by linarith) (by linarith)
    _ = 2 * q * ((G.edgeFinset.card : ℝ) - G.vertexFinset.card) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Ahlfors' remaining graph has nonnegative edge-minus-vertex count. -/
theorem ahlfors_finite_graph_nonnegative_defect
    {α β : Type*} (G : Graph α β) [G.Finite]
    (hmin : ∀ x ∈ G.vertexSet, 2 ≤ G.degree x) :
    (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) - G.vertexFinset.card := by
  have h := ahlfors_finite_graph_high_degree_bound G (fun _ => False) 2 le_rfl
    hmin (by simp)
  simp only [sub_self, zero_mul] at h
  nlinarith

end MCWDClassification
