module
/- Retained WanderingDynamics proof: Section07BakerWandering.lean, Apache-2.0.
The source transcendental hypothesis is replaced by exactly its used consequences:
entire differentiability and nonconstancy. No final wandering theorem assumes them beyond its actual map data.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import MCWDClassification.EntireFatouSimpleConnectivity
public import MCWDClassification.External.WanderingDynamics.Sections.Section07BakerFilling

@[expose] public section
set_option backward.isDefEq.respectTransparency false

/-! # Baker's boundedness implication for a wandering component sequence

The proof uses bounded complementary components of compact continua and
two omitted values. It only asserts the boundedness implication needed
for a sequence of distinct Fatou components.
-/

open Set Metric Bornology WanderingDynamics WanderingDynamics.Paper
namespace MCWDClassification.EntireFatou
set_option autoImplicit false

theorem fatou_component_simplyConnected_of_tail_avoids_unbounded
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    {U V : Set ℂ} (hU : ComplexDynamics.IsFatouComponent f U)
    (hV : IsConnected V) (hu : ¬ IsBounded V) (N : ℕ)
    (havoid : ∀ n z, z ∈ U → (f^[n + N]) z ∉ V) :
    IsSimplyConnected U := by
  classical
  have hUfatou : U ⊆ ComplexDynamics.fatouSet f := by
    obtain ⟨a, ha, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hUc : IsConnected U := by
    obtain ⟨a, ha, rfl⟩ := hU
    exact isConnected_connectedComponentIn_iff.mpr ha
  have hopen : ∀ n, IsOpenMap (f^[n]) := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hs
    | succ n ih =>
      simpa only [Function.iterate_succ'] using
        (entire_nonconstant_isOpenMap hf hn).comp ih
  obtain ⟨a, ha⟩ := hV.nonempty
  have hbex : ∃ b ∈ V, b ≠ a := by
    by_contra hn
    push Not at hn
    apply hu
    exact isBounded_singleton.subset (fun x hx => mem_singleton_iff.mpr (hn x hx))
  obtain ⟨b, hb, hba⟩ := hbex
  apply FunctionTheory.isSimplyConnected_of_compact_connected_subsets
    (fatou_component_isOpen f U hU) hUc
  intro K hK hKc hKU
  have hfillFatou : ComplexApproximation.fill K ⊆ ComplexDynamics.fatouSet f := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact hUfatou (hKU hzK)
    let D := connectedComponentIn Kᶜ z
    have hDo : IsOpen D := hK.isClosed.isOpen_compl.connectedComponentIn
    have hDb : IsBounded D := hz
    have hboundary : frontier D ⊆ K := by
      simpa only [compl_compl] using
        ComplexApproximation.frontier_component_subset_compl
          hK.isClosed.isOpen_compl hzK
    have homit : ∀ n w, w ∈ D → (f^[n + N]) w ∉ V := by
      intro n
      exact bounded_open_image_avoids_unbounded_of_frontier
        (f^[n + N]) (hf.iterate (n + N)).continuous (hopen (n + N))
        hDo hDb hV.isPreconnected hu
        (fun w hw => havoid n w (hKU (hboundary hw)))
    apply open_subset_fatou_of_tail_omits_two f hf hDo N hba.symm
      (fun n w hw heq => homit n w hw (heq ▸ ha))
      (fun n w hw heq => homit n w hw (heq ▸ hb))
    exact mem_connectedComponentIn hzK
  have hfillU : ComplexApproximation.fill K ⊆ U := by
    obtain ⟨a₀, ha₀⟩ := hKc.nonempty
    have hcomp : U = connectedComponentIn (ComplexDynamics.fatouSet f) a₀ := by
      obtain ⟨c, hc, heq⟩ := hU
      rw [heq] at hKU ⊢
      exact connectedComponentIn_eq (hKU ha₀)
    rw [hcomp]
    exact (ComplexApproximation.isConnected_fill hK.isClosed hKc).isPreconnected.subset_connectedComponentIn
      (ComplexApproximation.subset_fill K ha₀) hfillFatou
  obtain ⟨L, _, _, hL⟩ :=
    EremenkosConjecture.exists_nested_jordan_neighbourhoods_within
      (ComplexApproximation.fill K) U (ComplexApproximation.isCompact_fill hK)
      (ComplexApproximation.isConnected_fill hK.isClosed hKc)
      (ComplexApproximation.isConnected_compl_fill hK)
      (fatou_component_isOpen f U hU) hfillU
  exact ⟨interior (L 0).carrier, (L 0).simplyConnectedInterior,
    (ComplexApproximation.subset_fill K).trans (L 0).contains,
    interior_subset.trans hL⟩

theorem fatou_components_disjoint_of_ne
    (f : ℂ → ℂ) {U V : Set ℂ}
    (hU : ComplexDynamics.IsFatouComponent f U)
    (hV : ComplexDynamics.IsFatouComponent f V) (hne : U ≠ V) :
    Disjoint U V := by
  apply Set.disjoint_left.mpr
  intro z hzU hzV
  apply hne
  obtain ⟨a, ha, rfl⟩ := hU
  obtain ⟨b, hb, rfl⟩ := hV
  exact (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm

theorem wandering_fatou_component_sequence_injective
    (f : ℂ → ℂ) (U : ℕ → Set ℂ)
    (hwand : ComplexDynamics.IsWanderingDomain f (U 0))
    (hU : ∀ n, ComplexDynamics.IsFatouComponent f (U n))
    (hforward : ∀ n (z : U 0), f^[n] (z : ℂ) ∈ U n) :
    Function.Injective U := by
  obtain ⟨a, ha, heq⟩ := hU 0
  have haU : a ∈ U 0 := heq.symm ▸ mem_connectedComponentIn ha
  have hcomp : ∀ n, U n = connectedComponentIn (ComplexDynamics.fatouSet f) (f^[n] a) := by
    intro n
    obtain ⟨b, hb, heq⟩ := hU n
    have hmem := hforward n ⟨a, haU⟩
    rw [heq] at hmem ⊢
    exact connectedComponentIn_eq hmem
  intro n m hnm
  by_contra hne
  apply hwand.2 a haU n m hne
  rw [← hcomp n, ← hcomp m]
  exact hnm

theorem wandering_baker_boundedness
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    (U : ℕ → Set ℂ)
    (hwand : ComplexDynamics.IsWanderingDomain f (U 0))
    (hU : ∀ n, ComplexDynamics.IsFatouComponent f (U n))
    (hforward : ∀ n (z : U 0), f^[n] (z : ℂ) ∈ U n)
    (hmult : ∃ j, ¬ IsSimplyConnected (U j)) :
    ∀ i, IsBounded (U i) := by
  have hinj := wandering_fatou_component_sequence_injective f U hwand hU hforward
  have hmaps := entire_nonconstant_mapsTo_fatou_component_sequence f hf hn U hU hforward
  have hit : ∀ n j, MapsTo (f^[n]) (U j) (U (j + n)) := by
    intro n
    induction n with
    | zero => intro j z hz; simpa using hz
    | succ n ih =>
      intro j z hz
      simpa only [Function.iterate_succ', Function.comp_apply, Nat.add_assoc] using
        hmaps (j + n) (ih j hz)
  obtain ⟨j, hj⟩ := hmult
  intro i
  by_contra hu
  apply hj
  have hconn : IsConnected (U i) := by
    obtain ⟨a, ha, heq⟩ := hU i
    rw [heq]
    exact isConnected_connectedComponentIn_iff.mpr ha
  apply fatou_component_simplyConnected_of_tail_avoids_unbounded
    f hf hn (hU j) hconn hu (i + 1)
  intro n z hz hmem
  have hne : U (j + (n + (i + 1))) ≠ U i := by
    intro heq
    have := hinj heq
    omega
  exact Set.disjoint_left.mp
    (fatou_components_disjoint_of_ne f (hU _) (hU i) hne)
    (hit (n + (i + 1)) j hz) hmem

theorem later_wandering_fatou_components_simplyConnected
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ¬ ∃ c, ∀ z, f z = c)
    (U : ℕ → Set ℂ)
    (hwand : ComplexDynamics.IsWanderingDomain f (U 0))
    (hU : ∀ n, ComplexDynamics.IsFatouComponent f (U n))
    (hsc : IsSimplyConnected (U 0))
    (hforward : ∀ n (z : U 0), f^[n] (z : ℂ) ∈ U n) :
    ∀ n, IsSimplyConnected (U n) :=
  later_fatou_components_simplyConnected_of_baker f hf hn U hU hsc hforward
    (wandering_baker_boundedness f hf hn U hwand hU hforward)

end MCWDClassification.EntireFatou
