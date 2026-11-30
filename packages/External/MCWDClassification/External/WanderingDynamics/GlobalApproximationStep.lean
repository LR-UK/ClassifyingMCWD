module
public import MCWDClassification.External.WanderingDynamics.GlobalFiniteTriangle
public import MCWDClassification.External.WanderingDynamics.TriangleStep
public import Runge.DisjointMarkedApproximation

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

namespace GlobalFiniteTriangle

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

theorem locally_nonconstant_at_mark (H : GlobalFiniteTriangle Φ k)
    (n : Fin k) (j : Fin (k + 1)) (hnj : (n : ℕ) < j)
    {a : ℂ} (ha : a ∈ Φ.marks n) :
    ¬ ∀ᶠ z in 𝓝 a, H.function j z = H.function j a := by
  intro hc
  have ht : analyticOrderAt (fun z => H.function j z - H.function j a) a = ⊤ := by
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [hc] with z hz
    rw [hz, sub_self]
  rw [H.marked_degree n j hnj a ha] at ht
  apply Φ.locally_nonconstant_eval n a
    (Φ.compact_subset_domain n (Φ.marks_subset_compact n ha))
  filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
  exact sub_eq_zero.mp hz

/-- Uniform estimates for the previous global function and the new model
give exactly the column-closeness predicate used by the triangle theorem. -/
theorem extend_columnClose (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (g : ℂ → ℂ) (hg hv hd)
    (δ : ℝ)
    (hold : ∀ n : Fin k, ∀ z ∈ (H.neighborhood n).carrier,
      ‖H.function (Fin.last k) z - g z‖ ≤ δ)
    (hnew : ∀ z ∈ U.carrier, ‖Φ.eval k z - g z‖ ≤ δ) :
    (H.extend U g hg hv hd).toTriangle.ColumnClose δ := by
  intro n z hz
  have hcur : (H.extend U g hg hv hd).toTriangle.currentEval n z = g z := by
    rw [(H.extend U g hg hv hd).currentEval_eq n hz,
      H.extend_function_last U g hg hv hd]
  rw [H.extend_restrict U g hg hv hd, hcur]
  revert hz
  refine Fin.lastCases ?_ (fun i => ?_) n
  · intro hz
    have hz' : z ∈ U.carrier := by
      simpa only [toTriangle, extend, appendNeighborhood, Fin.lastCases_last] using hz
    change ‖H.toTriangle.referenceMap k z - g z‖ ≤ δ
    rw [FiniteTriangle.referenceMap, dite_eq_right (Nat.lt_irrefl k)]
    exact hnew z hz' 
  · intro hz
    have hz' : z ∈ (H.neighborhood i).carrier := by
      simpa only [toTriangle, extend, appendNeighborhood, Fin.lastCases_castSucc] using hz
    change ‖H.toTriangle.referenceMap (i : ℕ) z - g z‖ ≤ δ
    rw [FiniteTriangle.referenceMap, dite_eq_left i.isLt, H.currentEval_eq i hz']
    exact hold i z hz'

/-- One Runge step preserves the previous global function on a compact
exhaustion piece, approximates the new model on its compact neighbourhood,
and sends a separate compact barrier near the trapping centre. -/
theorem exists_approximating_column
    (H : GlobalFiniteTriangle Φ k) (U : ModelNeighborhood Φ k)
    (A R : Set ℂ) (c : ℂ)
    (hA : IsCompact A) (hR : IsCompact R) (hUc : IsCompact (closure U.carrier))
    (hUdom : closure U.carrier ⊆ Φ.domain k)
    (hAU : Disjoint A (closure U.carrier)) (hAR : Disjoint A R)
    (hUR : Disjoint (closure U.carrier) R)
    (hOld : ∀ n : Fin k, (H.neighborhood n).carrier ⊆ A)
    (hF : MeromorphicOn (H.function (Fin.last k)) univ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℂ → ℂ,
      MeromorphicOn g univ ∧
      AnalyticOnNhd ℂ (fun z => H.function (Fin.last k) z - g z) A ∧
      (∀ z ∈ A, ‖H.function (Fin.last k) z - g z‖ < ε) ∧
      AnalyticOnNhd ℂ g R ∧ (∀ z ∈ R, ‖g z - c‖ < ε) ∧
      (∀ z ∈ U.carrier, ‖Φ.eval k z - g z‖ < ε) ∧
      (∀ n : Fin (k + 1), AnalyticOnNhd ℂ g (H.appendNeighborhood U n).carrier) ∧
      (∀ n : Fin (k + 1), ∀ a ∈ Φ.marks n, g a = Φ.eval n a) ∧
      ∀ n : Fin (k + 1), ∀ a ∈ Φ.marks n,
        analyticOrderAt (fun z => g z - g a) a =
          analyticOrderAt (fun z => Φ.eval n z - Φ.eval n a) a := by
  classical
  let C₀ : Finset ℂ := Finset.univ.biUnion (fun n : Fin k => (Φ.finite_marks n).toFinset)
  have hC₀ : ∀ a, a ∈ C₀ ↔ ∃ n : Fin k, a ∈ Φ.marks n := by
    intro a
    simp only [C₀, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
  let pieces : Fin 3 → Set ℂ := ![A, closure U.carrier, R]
  let maps : Fin 3 → ℂ → ℂ := ![H.function (Fin.last k), Φ.eval k, fun _ => c]
  let marks : Fin 3 → Finset ℂ := ![C₀, (Φ.finite_marks k).toFinset, ∅]
  have hpieces : ∀ i, IsCompact (pieces i) := by
    intro i
    fin_cases i
    · exact hA
    · exact hUc
    · exact hR
  have hdis : Pairwise (fun i j => Disjoint (pieces i) (pieces j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pieces, disjoint_comm]
  have hmaps : ∀ i, MeromorphicOn (maps i) (pieces i) := by
    intro i
    fin_cases i
    · exact fun a _ => hF a (mem_univ a)
    · exact ((Φ.analytic_eval k).mono hUdom).meromorphicOn
    · exact analyticOnNhd_const.meromorphicOn
  have hmarks : ∀ i a, a ∈ marks i → a ∈ pieces i := by
    intro i a ha
    fin_cases i
    · obtain ⟨n, hn⟩ := (hC₀ a).mp ha
      exact hOld n ((H.neighborhood n).contains_marks hn)
    · exact subset_closure (U.contains_marks ((Φ.finite_marks k).mem_toFinset.mp ha))
    · exact (Finset.notMem_empty a ha).elim
  have hreg : ∀ i a, a ∈ marks i → AnalyticAt ℂ (maps i) a := by
    intro i a ha
    fin_cases i
    · obtain ⟨n, hn⟩ := (hC₀ a).mp ha
      exact H.holomorphic n (Fin.last k) n.isLt a ((H.neighborhood n).contains_marks hn)
    · exact Φ.analytic_eval k a (Φ.compact_subset_domain k
        (Φ.marks_subset_compact k ((Φ.finite_marks k).mem_toFinset.mp ha)))
    · exact (Finset.notMem_empty a ha).elim
  have hnc : ∀ i a, a ∈ marks i → ¬ ∀ᶠ z in 𝓝 a, maps i z = maps i a := by
    intro i a ha
    fin_cases i
    · obtain ⟨n, hn⟩ := (hC₀ a).mp ha
      exact H.locally_nonconstant_at_mark n (Fin.last k) n.isLt hn
    · exact Φ.locally_nonconstant_eval k a (Φ.compact_subset_domain k
        (Φ.marks_subset_compact k ((Φ.finite_marks k).mem_toFinset.mp ha)))
    · exact (Finset.notMem_empty a ha).elim
  have hP : Runge.MeetsBoundedComplementComponents (⋃ i, pieces i) univ := by
    intro a ha _
    exact ⟨a, mem_connectedComponentIn ha, mem_univ a⟩
  obtain ⟨p, q, g, _, _, hg, _, happrox⟩ :=
    Runge.meromorphic_approximation_on_disjoint_compacts pieces maps hpieces hdis
      hmaps univ hP marks hmarks hreg hnc ε hε
  have hzero := happrox 0
  have hone := happrox 1
  have htwo := happrox 2
  change AnalyticOnNhd ℂ (fun z => H.function (Fin.last k) z - g z) A ∧
    (∀ a ∈ A, ‖H.function (Fin.last k) a - g a‖ < ε) ∧
    (∀ a ∈ A, AnalyticAt ℂ (H.function (Fin.last k)) a → AnalyticAt ℂ g a) ∧
    (∀ a ∈ C₀, g a = H.function (Fin.last k) a ∧
      analyticOrderAt (fun z => g z - g a) a =
        analyticOrderAt (fun z => H.function (Fin.last k) z - H.function (Fin.last k) a) a)
    at hzero
  change AnalyticOnNhd ℂ (fun z => Φ.eval k z - g z) (closure U.carrier) ∧
    (∀ a ∈ closure U.carrier, ‖Φ.eval k a - g a‖ < ε) ∧
    (∀ a ∈ closure U.carrier, AnalyticAt ℂ (Φ.eval k) a → AnalyticAt ℂ g a) ∧
    (∀ a ∈ (Φ.finite_marks k).toFinset, g a = Φ.eval k a ∧
      analyticOrderAt (fun z => g z - g a) a =
        analyticOrderAt (fun z => Φ.eval k z - Φ.eval k a) a) at hone
  refine ⟨g, hg, hzero.1, hzero.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    exact htwo.2.2.1 a ha analyticAt_const
  · intro a ha
    rw [norm_sub_rev]
    exact htwo.2.1 a ha
  · intro a ha
    exact hone.2.1 a (subset_closure ha)
  · intro n
    refine Fin.lastCases ?_ (fun i => ?_) n
    · rw [H.appendNeighborhood_last]
      intro a ha
      exact hone.2.2.1 a (subset_closure ha) (Φ.analytic_eval k a (U.subset_domain ha))
    · rw [H.appendNeighborhood_castSucc]
      intro a ha
      exact hzero.2.2.1 a (hOld i ha) (H.holomorphic i (Fin.last k) i.isLt a ha)
  · intro n
    refine Fin.lastCases ?_ (fun i => ?_) n
    · intro a ha
      exact (hone.2.2.2 a ((Φ.finite_marks k).mem_toFinset.mpr ha)).1
    · intro a ha
      exact (hzero.2.2.2 a ((hC₀ a).mpr ⟨i, ha⟩)).1.trans
        (H.marked_value i (Fin.last k) i.isLt a ha)
  · intro n
    refine Fin.lastCases ?_ (fun i => ?_) n
    · intro a ha
      exact (hone.2.2.2 a ((Φ.finite_marks k).mem_toFinset.mpr ha)).2
    · intro a ha
      exact (hzero.2.2.2 a ((hC₀ a).mpr ⟨i, ha⟩)).2.trans
        (H.marked_degree i (Fin.last k) i.isLt a ha)

/-- A sufficiently accurate Runge approximation extends the finite triangle
while independently meeting its adaptive tolerance and the exhaustion error
budget. -/
theorem exists_close_extension
    (H : GlobalFiniteTriangle Φ k) (U : ModelNeighborhood Φ k)
    (A R : Set ℂ) (c : ℂ)
    (hA : IsCompact A) (hR : IsCompact R) (hUc : IsCompact (closure U.carrier))
    (hUdom : closure U.carrier ⊆ Φ.domain k)
    (hAU : Disjoint A (closure U.carrier)) (hAR : Disjoint A R)
    (hUR : Disjoint (closure U.carrier) R)
    (hOld : ∀ n : Fin k, (H.neighborhood n).carrier ⊆ A)
    (hF : MeromorphicOn (H.function (Fin.last k)) univ)
    (δ b : ℝ) (hδ : 0 < δ) (hb : 0 < b) :
    ∃ G : GlobalFiniteTriangle Φ (k + 1),
      G.restrict k (Nat.le_succ k) = H ∧
      G.neighborhood (Fin.last k) = U ∧
      G.toTriangle.ColumnClose δ ∧
      MeromorphicOn (G.function (Fin.last (k + 1))) univ ∧
      AnalyticOnNhd ℂ
        (fun z => H.function (Fin.last k) z - G.function (Fin.last (k + 1)) z) A ∧
      (∀ z ∈ A, ‖H.function (Fin.last k) z - G.function (Fin.last (k + 1)) z‖ ≤ b) ∧
      AnalyticOnNhd ℂ (G.function (Fin.last (k + 1))) R ∧
      ∀ z ∈ R, ‖G.function (Fin.last (k + 1)) z - c‖ ≤ b := by
  obtain ⟨g, hgm, herr, hbound, hgR, htrap, hnew, hg, hv, hd⟩ :=
    H.exists_approximating_column U A R c hA hR hUc hUdom hAU hAR hUR hOld hF
      (min δ b) (lt_min hδ hb)
  let G := H.extend U g hg hv hd
  have hG : G.function (Fin.last (k + 1)) = g := H.extend_function_last U g hg hv hd
  refine ⟨G, H.restrict_extend U g hg hv hd,
    H.appendNeighborhood_last U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply H.extend_columnClose U g hg hv hd δ
    · intro n z hz
      exact (hbound z (hOld n hz)).le.trans (min_le_left _ _)
    · intro z hz
      exact (hnew z hz).le.trans (min_le_left _ _)
  · rwa [hG]
  · rwa [hG]
  · intro z hz
    rw [hG]
    exact (hbound z hz).le.trans (min_le_right _ _)
  · rwa [hG]
  · intro z hz
    rw [hG]
    exact (htrap z hz).le.trans (min_le_right _ _)

end GlobalFiniteTriangle
end WanderingDynamics
