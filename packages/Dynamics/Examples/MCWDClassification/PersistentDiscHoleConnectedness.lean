module
public import MCWDClassification.ClosedDiscCollars
public import MCWDClassification.IsolatedHoleRemoval
public import MCWDClassification.FiniteDiscHoleFamilyOperations
public import MCWDClassification.DeletedStageStability
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- In a persistent finite-disc family, new components escape every compact
inner disc. Every surviving hole therefore has an isolating punctured collar,
and their infinite complement remains preconnected. This is connectedness,
separate from the local stabilisation proof of openness. -/
theorem isPreconnected_persistent_disc_hole_complement
    (F : ℕ → FiniteDiscHoleFamily) (r : ℕ → ℝ)
    (hF : ∀ m n, m ≤ n → (F m).holes ⊆ (F n).holes)
    (hr : Monotone r) (hr1 : ∀ n, r n < 1) (ht : Tendsto r atTop (𝓝 1))
    (hnew : ∀ n, Disjoint ((F (n + 1)).support \ (F n).support)
      (ball (0 : ℂ) (r (n + 1)))) :
    IsPreconnected (ball (0 : ℂ) 1 \ ⋃ n, (F n).support) := by
  classical
  let H : Set (Set ℂ) := {A | ∃ m, A ∈ (F m).holes}
  let I := H
  let A : I → Set ℂ := Subtype.val
  have hmono : Monotone (fun n => (F n).support) :=
    fun m n hmn => FiniteDiscHoleFamily.support_mono (hF m n hmn)
  have hunion : (⋃ i : I, A i) = ⋃ n, (F n).support := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      obtain ⟨m, hm⟩ := i.property
      exact mem_iUnion.mpr ⟨m, (F m).member_subset_support hm hi⟩
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.mp hz
      obtain ⟨B, hB, hzB⟩ := (F m).mem_support z |>.mp hm
      exact mem_iUnion.mpr ⟨⟨B, m, hB⟩, hzB⟩
  have hdis : ∀ i j : I, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    obtain ⟨m, hm⟩ := i.property
    obtain ⟨n, hn⟩ := j.property
    exact (F (max m n)).disjoint _ (hF m _ (le_max_left _ _) hm)
      _ (hF n _ (le_max_right _ _) hn) (fun heq => hij (Subtype.ext heq))
  have hcollar : ∀ i : I, ∃ N : Set ℂ, IsOpen N ∧ A i ⊆ N ∧
      N \ A i ⊆ ball (0 : ℂ) 1 \ ⋃ j : I, A j ∧ IsPreconnected (N \ A i) := by
    intro i
    obtain ⟨m, hm⟩ := i.property
    have hiD := (F m).inside _ hm
    have hic := ((F m).disc _ hm).isCompact
    obtain ⟨s, ⟨_, hs1⟩, his⟩ := exists_pos_lt_subset_ball
      (by norm_num : (0 : ℝ) < 1) hic.isClosed hiD
    have hevent : ∀ᶠ n in atTop, s < r n := ht.eventually (lt_mem_nhds hs1)
    obtain ⟨N, hNm, hsN⟩ := (eventually_ge_atTop m |>.and hevent).exists
    have hiN : (i : Set ℂ) ∈ (F N).holes := hF m N hNm hm
    let R := ⋃ B ∈ (F N).holes.erase (i : Set ℂ), B
    have hR : IsCompact R := ((F N).holes.erase (i : Set ℂ)).isCompact_biUnion
      (fun B hB => ((F N).disc B (Finset.mem_erase.mp hB).2).isCompact)
    let W := ball (0 : ℂ) (r N) \ R
    have hW : IsOpen W := isOpen_ball.sdiff hR.isClosed
    have hiW : A i ⊆ W := by
      intro z hz
      refine ⟨ball_subset_ball hsN.le (his hz), ?_⟩
      intro hzR
      obtain ⟨B, hB⟩ := mem_iUnion.mp hzR
      obtain ⟨hBF, hzB⟩ := mem_iUnion.mp hB
      exact disjoint_left.mp ((F N).disjoint _ hiN B
        (Finset.mem_erase.mp hBF).2 (Finset.mem_erase.mp hBF).1.symm) hz hzB
    have hWoutside : W \ A i ⊆ ball (0 : ℂ) 1 \ ⋃ j : I, A j := by
      rintro z ⟨hzW, hzi⟩
      refine ⟨ball_subset_ball (hr1 N).le hzW.1, ?_⟩
      rw [hunion]
      intro hzU
      have hzF : z ∈ (F N).support :=
        ((deleted_union_trace_eq_stage (fun n => (F n).support) r hmono hr hnew N).subset
          ⟨hzU, hzW.1⟩).1
      obtain ⟨B, hB, hzB⟩ := (F N).mem_support z |>.mp hzF
      by_cases hBi : B = (i : Set ℂ)
      · apply hzi
        change z ∈ (i : Set ℂ)
        rw [← hBi]
        exact hzB
      · exact hzW.2 (mem_iUnion.mpr ⟨B, mem_iUnion.mpr
          ⟨Finset.mem_erase.mpr ⟨hBi, hB⟩, hzB⟩⟩)
    obtain ⟨V, hV, hiV, hVW, hcV⟩ := ((F m).disc _ hm).exists_collar hW hiW
    exact ⟨V, hV, hiV, fun z hz => hWoutside ⟨hVW hz.1, hz.2⟩, hcV⟩
  choose N hN hAN hNU hc using hcollar
  rw [← hunion]
  apply isPreconnected_sdiff_isolated_holes (ball (0 : ℂ) 1) A N isPreconnected_ball
  · rw [hunion]
    exact isOpen_deleted_domain (fun n => (F n).support) r hmono hr hr1 ht
      (fun n => (F n).isCompact_support.isClosed) hnew
  · intro i
    obtain ⟨m, hm⟩ := i.property
    exact (F m).inside _ hm
  · exact hAN
  · exact hN
  · exact hNU
  · exact hc
  · exact hdis

end MCWDClassification
