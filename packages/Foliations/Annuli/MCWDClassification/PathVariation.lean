module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UnitInterval

@[expose] public section
open Set
open scoped unitInterval
noncomputable section
namespace MCWDClassification

/-- Equal pairwise distances give equal metric variation, even for infinite lengths. -/
theorem variation_eq_of_pairwise_edist_eq {α E F : Type*} [LinearOrder α]
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] (f : α → E) (g : α → F)
    (s : Set α) (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  apply iSup_congr
  intro p
  apply Finset.sum_congr rfl
  intro i hi
  exact h _ (p.2.property.2 (i + 1)) _ (p.2.property.2 i)

/-- Metric variation on a path parameter interval is determined locally.
The open-cover subdivision permits infinite path lengths without subtraction. -/
theorem variation_eq_of_locally_pairwise_edist_eq {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F] (f : I → E) (g : I → F)
    (h : ∀ t : I, ∃ U : Set I, IsOpen U ∧ t ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f univ = eVariationOn g univ := by
  choose U ho ht he using h
  obtain ⟨t, hzero, hmono, ⟨n, hn⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho (by
      intro x hx
      exact mem_iUnion.mpr ⟨x, ht x⟩)
  have hunit : Icc (0 : I) 1 = univ := unitInterval.univ_eq_Icc.symm
  have hf : (∑ i ∈ Finset.range n, eVariationOn f (Icc (t i) (t (i + 1)))) =
      eVariationOn f univ := by
    simpa only [hzero, hn n le_rfl, hunit] using eVariationOn.sum' f hmono (n := n)
  have hg : (∑ i ∈ Finset.range n, eVariationOn g (Icc (t i) (t (i + 1)))) =
      eVariationOn g univ := by
    simpa only [hzero, hn n le_rfl, hunit] using eVariationOn.sum' g hmono (n := n)
  rw [← hf, ← hg]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨j, hj⟩ := hsub i
  exact variation_eq_of_pairwise_edist_eq f g _ (fun x hx y hy => he j x (hj hx) y (hj hy))

end MCWDClassification


