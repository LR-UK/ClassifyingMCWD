module
public import MCWDClassification.AhlforsOriginalMeanMassBound
@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- Assemble the proved original weighted graph mass estimate with its
ordinary area dictionary, Euler defect and original free-length budget.
No pruning charge or principal inequality is assumed. The local per-label
mean comparisons remain explicit analytic input at this assembly level. -/
theorem ahlfors_original_principal_bound_of_label_means
    {α β ι : Type*} [Fintype ι] (G : Graph α β) [G.Finite] (hG : G.Connected)
    (label : β → ι) (w : β → ℝ) (hw0 : ∀ e ∈ E(G),0 ≤ w e)
    (hw1 : ∀ e ∈ E(G),w e ≤ 1) (ℓ : α → ℝ) (hℓ : ∀ x ∈ V(G),0 ≤ ℓ x)
    (M : α → ℝ) (h : ℝ) (hh : 0 ≤ h) (hq : 2 < Fintype.card ι)
    (hcompare : ∀ x ∈ V(G),∀ i,
      |M x-(∑ e ∈ G.edgeFinset.filter (fun e => G.Inc e x ∧ label e = i),w e)| ≤ h*ℓ x)
    (I A c L : ℝ) (hA : 0 ≤ A)
    (harea : I ≤ A*(∑ x ∈ G.vertexFinset,M x))
    (hdefect : max ((E(G).ncard : ℝ)-V(G).ncard) 0 ≤ c)
    (hlength : (∑ x ∈ G.vertexFinset,ℓ x) ≤ L) :
    I ≤ 12*A*c+
      A*(4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*L := by
  have hmass := ahlfors_actual_connected_graph_normalized_mass_bound G hG label w hw0 hw1 ℓ hℓ M h hh hq hcompare
  have hqR : (2 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hq
  have hcoef : 0 ≤ 4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1 := by
    have hnum : 0 ≤ (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg hnum (by linarith))) (by norm_num)
  calc
    I ≤ A*(∑ x ∈ G.vertexFinset,M x) := harea
    _ ≤ A*(12*max ((E(G).ncard : ℝ)-V(G).ncard) 0+
        (4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*
          (∑ x ∈ G.vertexFinset,ℓ x)) := mul_le_mul_of_nonneg_left hmass hA
    _ ≤ A*(12*c+(4*((Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)-1)/((Fintype.card ι : ℝ)-2))+1)*h*L) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact add_le_add (mul_le_mul_of_nonneg_left hdefect (by norm_num))
        (mul_le_mul_of_nonneg_left hlength (mul_nonneg hcoef hh))
    _ = _ := by ring

/-- A fixed total spherical target-area upper bound gives a constant
independent of the target exhaustion stage. Only the error coefficient
retains the actual target area; it is chosen before the source radius. -/
theorem ahlfors_original_principal_bound_uniform_target_constant
    {I A B c h L : ℝ} {q : ℕ} (hA : A ≤ B) (hc : 0 ≤ c)
    (hprincipal : I ≤ 12*A*c+A*(4*((q : ℝ)*((q : ℝ)-1)/((q : ℝ)-2))+1)*h*L) :
    I ≤ 12*B*c+A*(4*((q : ℝ)*((q : ℝ)-1)/((q : ℝ)-2))+1)*h*L := by
  exact hprincipal.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hc) le_rfl)
end MCWDClassification
