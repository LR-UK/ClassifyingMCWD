module
public import MCWDClassification.KernelNormalClosureConvergence
public import Mathlib.GroupTheory.Finiteness

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification

/-- Finite stages obtained by retaining prior elements and conjugating by
chosen generators. Exhaustion of the entire normal closure is a separate step. -/
def finiteConjugateStage {A : Type*} [Group A] [DecidableEq A]
    (S : Finset A) (w : A) : ℕ → Finset A
  | 0 => {w}
  | n + 1 => finiteConjugateStage S w n ∪
      S.biUnion (fun a => (finiteConjugateStage S w n).image (fun x => a * x * a⁻¹))

section
variable {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)

/-- The finite stages are increasing. -/
theorem finiteConjugateStage_subset_succ (n : ℕ) :
    finiteConjugateStage S w n ⊆ finiteConjugateStage S w (n + 1) :=
  Finset.subset_union_left

/-- Every chosen-generator conjugate occurs in the next finite stage. -/
theorem finiteConjugateStage_conj_mem (n : ℕ) (a : A) (ha : a ∈ S)
    (x : A) (hx : x ∈ finiteConjugateStage S w n) :
    a * x * a⁻¹ ∈ finiteConjugateStage S w (n + 1) := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨a, ha, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- All elements constructed in the finite stages lie in the normal closure. -/
theorem finiteConjugateStage_mem_normalClosure (n : ℕ) :
    ∀ x ∈ finiteConjugateStage S w n, x ∈ Subgroup.normalClosure ({w} : Set A) := by
  induction n with
  | zero =>
      intro x hx
      have hxw : x = w := Finset.mem_singleton.mp hx
      subst x
      exact Subgroup.subset_normalClosure (by simp)
  | succ n ih =>
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ih x hx
      · obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨y, hyStage, rfl⟩ := Finset.mem_image.mp hy
        exact (inferInstance : (Subgroup.normalClosure ({w} : Set A)).Normal).conj_mem y (ih y hyStage) a

/-- Each finite stage generates a finitely generated subgroup. -/
theorem finiteConjugateStage_group_fg (n : ℕ) :
    Group.FG (Subgroup.closure (finiteConjugateStage S w n : Set A)) := inferInstance

/-- A fixed finite conjugate stage eventually maps into any identity neighbourhood. -/
theorem finiteConjugateStage_eventually_mem {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : ℕ → A →* G) (ρLimit : A →* G)
    (hlim : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (ρLimit x)))
    (hw : ρLimit w = 1) (k : ℕ) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∀ᶠ n in atTop, ∀ x ∈ finiteConjugateStage S w k, ρ n x ∈ U :=
  finite_normalClosure_eventually_mem ρ ρLimit hlim w hw (finiteConjugateStage S w k)
    (finiteConjugateStage_mem_normalClosure S w k) U hU

end
end MCWDClassification
