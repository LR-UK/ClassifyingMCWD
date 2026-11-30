/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import MCWDClassification.Prop52NormalFamilySelection

/-! Compact-target selection for the expanding-annulus normal-family proof.
The two private compact-open adapters below are reused from TauCeti's
Conformal/Montel/Precompact.lean, with its licence and provenance retained.
The public conclusions are applications of Mathlib Arzela--Ascoli. -/
@[expose] public section
open Set Filter Function Topology
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

private theorem selection_closedEmbedding {X Y : Type*} [TopologicalSpace X]
    [CompactlyCoherentSpace X] [UniformSpace Y] :
    IsClosedEmbedding (⇑(UniformOnFun.ofFun {K : Set X | IsCompact K}) ∘
      (DFunLike.coe : C(X, Y) → (X → Y))) := by
  refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
  rw [show (⇑(UniformOnFun.ofFun {K : Set X | IsCompact K}) ∘
      (DFunLike.coe : C(X, Y) → (X → Y))) = ContinuousMap.toUniformOnFunIsCompact from rfl,
    ContinuousMap.range_toUniformOnFunIsCompact]
  exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith

private theorem selection_equicontinuous_range {X Y ι : Type*} [TopologicalSpace X]
    [UniformSpace Y] {g : ι → C(X, Y)} (h : Equicontinuous fun i => (g i : X → Y)) :
    Equicontinuous ((DFunLike.coe : C(X, Y) → (X → Y)) ∘
      (Subtype.val : ↥(Set.range g) → C(X, Y))) := by
  classical
  choose σ hσ using fun x : ↥(Set.range g) => x.2
  have heq : ((DFunLike.coe : C(X, Y) → (X → Y)) ∘ (Subtype.val : ↥(Set.range g) → C(X, Y)))
      = (fun i => (g i : X → Y)) ∘ σ := funext fun x => by
    rw [Function.comp_apply, Function.comp_apply, hσ x]
  rw [heq]
  exact h.comp σ

/-- Equicontinuous maps into a compact target have compact closure in the
actual compact-open function space. -/
theorem isCompact_closure_range_compact_target {X Y ι : Type*}
    [TopologicalSpace X] [CompactlyCoherentSpace X] [UniformSpace Y]
    [T2Space Y] [CompactSpace Y] {F : ι → C(X, Y)}
    (heq : Equicontinuous fun i => (F i : X → Y)) :
    IsCompact (closure (range F)) := by
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK)
    selection_closedEmbedding
    (fun K _ => (selection_equicontinuous_range heq).equicontinuousOn K) ?_
  exact fun _ _ _ _ => ⟨univ, isCompact_univ, fun _ _ => mem_univ _⟩

/-- Local normality of a continuous sequence gives its actual
compact-open relative compactness when the target is compact. -/
theorem isCompact_closure_range_of_local_normality {X Y : Type*}
    [MetricSpace X] [CompactlyCoherentSpace X] [MetricSpace Y] [CompactSpace Y]
    {F : ℕ → C(X, Y)}
    (hN : ∀ x, IsNormalAt (range (fun n => (F n : X → Y))) x) :
    IsCompact (closure (range F)) := by
  apply isCompact_closure_range_compact_target
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (hN x).equicontinuousAt
    (by rintro _ ⟨n, rfl⟩; exact (F n).continuous) ε hε
  exact ⟨δ, hδ, fun y hy n => by simpa only [dist_comm] using hd _ ⟨n, rfl⟩ y hy⟩

/-- A locally normal continuous sequence has a locally uniformly
convergent subsequence, with its limit still a continuous map. -/
theorem exists_locallyUniform_subsequence_of_local_normality {X Y : Type*}
    [MetricSpace X] [CompactlyCoherentSpace X] [MetricSpace Y] [CompactSpace Y]
    [LocallyCompactSpace X] [FirstCountableTopology C(X, Y)] {F : ℕ → C(X, Y)}
    (hN : ∀ x, IsNormalAt (range (fun n => (F n : X → Y))) x) :
    ∃ (φ : ℕ → ℕ) (g : C(X, Y)), StrictMono φ ∧
      TendstoLocallyUniformly (fun n => (F (φ n) : X → Y)) g atTop := by
  obtain ⟨g, _, φ, hφ, hg⟩ :=
    (isCompact_closure_range_of_local_normality hN).tendsto_subseq
      (x := F) fun n => subset_closure ⟨n, rfl⟩
  exact ⟨φ, g, hφ, ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg⟩

end MCWDClassification

