module
public import MCWDClassification.EventualGeometricLimits
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Convergence on free generators gives algebraic convergence of the representations. -/
theorem freeGroup_lift_tendsto {G α : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (f : ℕ → α → G) (fLimit : α → G)
    (hf : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (fLimit a))) (w : FreeGroup α) :
    Tendsto (fun n => FreeGroup.lift (f n) w) atTop (𝓝 (FreeGroup.lift fLimit w)) := by
  induction w using FreeGroup.induction_on with
  | one => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : G)) atTop (𝓝 1))
  | of a => simpa using hf a
  | inv_of a ih => simpa using ih.inv
  | mul u v hu hv => simpa using hu.mul hv

/-- Three-generator algebraic approximations for the small element and two
arbitrary elements of a geometric limit. The first generator is nontrivial
in every approximating representation but belongs to the limit kernel.
This is the interface needed to specialize Kapovich's Lemma 4.2. -/
theorem geometric_limit_three_generator_representations
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : ℕ → Subgroup G) (D : Set G)
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set G)) D)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : G)) atTop (𝓝 1))
    (a b : G) (ha : a ∈ D) (hb : b ∈ D) :
    ∃ (ρ : ℕ → FreeGroup (Fin 3) →* G) (ρLimit : FreeGroup (Fin 3) →* G),
      (∀ w, Tendsto (fun n => ρ n w) atTop (𝓝 (ρLimit w))) ∧
      (∀ n, (ρ n).range ≤ H n) ∧
      (∀ n, ρ n (FreeGroup.of 0) = (g n : G)) ∧
      (∀ n, ρ n (FreeGroup.of 0) ≠ 1) ∧
      ρLimit (FreeGroup.of 0) = 1 ∧ ρLimit (FreeGroup.of 1) = a ∧ ρLimit (FreeGroup.of 2) = b := by
  have hh := (eventuallyGeometricallyConverges_subgroups_iff H D).mp hlim
  obtain ⟨u, hu, htu⟩ := hh.2 a ha
  obtain ⟨v, hv, htv⟩ := hh.2 b hb
  let f : ℕ → Fin 3 → G := fun n => ![(g n : G), u n, v n]
  let fLimit : Fin 3 → G := ![1, a, b]
  refine ⟨fun n => FreeGroup.lift (f n), FreeGroup.lift fLimit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply freeGroup_lift_tendsto
    intro i
    fin_cases i
    · exact ht
    · exact htu
    · exact htv
  · intro n
    apply FreeGroup.range_lift_le
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (g n).property
    · exact hu n
    · exact hv n
  · intro n
    simp [f]
  · intro n
    simpa [f] using (show (g n : G) ≠ 1 from fun he => hg n (Subtype.ext he))
  · simp [fLimit]
  · simp [fLimit]
  · simp [fLimit]

end MCWDClassification

