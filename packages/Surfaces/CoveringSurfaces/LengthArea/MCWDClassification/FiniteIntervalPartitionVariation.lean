module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Data.Finset.Max
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification

/-- Finite consecutive ORIGINAL intervals have exact additive variation.
Consecutiveness is DERIVED from the exact closed cover and disjoint open
intervals; no sorted grid or sum-of-lengths conclusion is an input. -/
theorem finite_interval_partition_metric_variation
    {Y : Type*} [PseudoEMetricSpace Y] (f : ℝ → Y)
    (E : Finset (ℝ × ℝ)) (a b : ℝ) (hab : a ≤ b)
    (hpos : ∀ p ∈ E,p.1 < p.2)
    (hsub : ∀ p ∈ E,Icc p.1 p.2 ⊆ Icc a b)
    (hdis : ∀ p ∈ E,∀ q ∈ E,p ≠ q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2))
    (hcover : (⋃ p ∈ E,Icc p.1 p.2) = Icc a b) :
    (∑ p ∈ E,eVariationOn f (Icc p.1 p.2)) = eVariationOn f (Icc a b) := by
  classical
  revert hpos hdis
  revert a b
  refine Finset.strongInductionOn E ?_
  intro E ih a b hab hsub hcover hpos hdis
  obtain hE | hE := E.eq_empty_or_nonempty
  · have ha : a ∈ ⋃ p ∈ E,Icc p.1 p.2 := hcover.symm ▸ (left_mem_Icc.mpr hab)
    exfalso
    simp [hE] at ha
  let L := E.image Prod.fst
  have hL : L.Nonempty := hE.image _
  obtain ⟨q,hq,hqm⟩ := Finset.mem_image.mp (Finset.min'_mem L hL)
  have hmin (p) (hp : p ∈ E) : q.1 ≤ p.1 := by
    rw [hqm]
    exact Finset.min'_le L p.1 (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  have hbds (p) (hp : p ∈ E) : a ≤ p.1 ∧ p.2 ≤ b :=
    ⟨(hsub p hp (left_mem_Icc.mpr (hpos p hp).le)).1,
      (hsub p hp (right_mem_Icc.mpr (hpos p hp).le)).2⟩
  have hqa : q.1 = a := by
    have ha : a ∈ ⋃ p ∈ E,Icc p.1 p.2 := hcover.symm ▸ (left_mem_Icc.mpr hab)
    obtain ⟨p,hp,hap⟩ := mem_iUnion₂.mp ha
    exact le_antisymm ((hmin p hp).trans hap.1) (hbds q hq).1
  have horder (p) (hp : p ∈ E.erase q) : q.2 ≤ p.1 := by
    by_contra hn
    have hqp : p.1 < q.2 := lt_of_not_ge hn
    obtain ⟨t,ht1,ht2⟩ := exists_between (lt_min hqp (hpos p (Finset.mem_of_mem_erase hp)))
    exact disjoint_left.mp (hdis q hq p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm)
      ⟨(hmin p (Finset.mem_of_mem_erase hp)).trans_lt ht1,ht2.trans_le (min_le_left _ _)⟩
      ⟨ht1,ht2.trans_le (min_le_right _ _)⟩
  obtain htEmpty | htNonempty := (E.erase q).eq_empty_or_nonempty
  · have hsingle : E = {q} := by
      rw [← Finset.insert_erase hq,htEmpty]
      rfl
    rw [hsingle] at hcover ⊢
    simpa only [Finset.sum_singleton,Finset.mem_singleton,iUnion_iUnion_eq_left] using
      congrArg (eVariationOn f) hcover
  let L' := (E.erase q).image Prod.fst
  have hL' : L'.Nonempty := htNonempty.image _
  obtain ⟨p,hp,hpm⟩ := Finset.mem_image.mp (Finset.min'_mem L' hL')
  have hpmin (s) (hs : s ∈ E.erase q) : p.1 ≤ s.1 := by
    rw [hpm]
    exact Finset.min'_le L' s.1 (Finset.mem_image.mpr ⟨s,hs,rfl⟩)
  have hpq : p.1 = q.2 := by
    apply le_antisymm _ (horder p hp)
    by_contra hn
    have hgap : q.2 < p.1 := lt_of_not_ge hn
    obtain ⟨t,hqt,htp⟩ := exists_between hgap
    have ht : t ∈ Icc a b :=
      ⟨(hbds q hq).1.trans ((hpos q hq).le.trans hqt.le),
        htp.le.trans ((hpos p (Finset.mem_of_mem_erase hp)).le.trans (hbds p (Finset.mem_of_mem_erase hp)).2)⟩
    have htU : t ∈ ⋃ s ∈ E,Icc s.1 s.2 := hcover.symm ▸ ht
    obtain ⟨s,hs,hts⟩ := mem_iUnion₂.mp htU
    by_cases hsq : s = q
    · exact (not_le_of_gt hqt) (hsq ▸ hts.2)
    · exact (not_le_of_gt htp) ((hpmin s (Finset.mem_erase.mpr ⟨hsq,hs⟩)).trans hts.1)
  have htail : (⋃ s ∈ E.erase q,Icc s.1 s.2) = Icc q.2 b := by
    ext t
    constructor
    · intro ht
      obtain ⟨s,hs,hts⟩ := mem_iUnion₂.mp ht
      exact ⟨(horder s hs).trans hts.1,hts.2.trans (hbds s (Finset.mem_of_mem_erase hs)).2⟩
    · intro ht
      by_cases htq : t = q.2
      · refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
        rw [htq,← hpq]
        exact left_mem_Icc.mpr (hpos p (Finset.mem_of_mem_erase hp)).le
      have ht' : t ∈ Icc a b := ⟨(hbds q hq).1.trans ((hpos q hq).le.trans ht.1),ht.2⟩
      obtain ⟨s,hs,hts⟩ := mem_iUnion₂.mp (hcover.symm ▸ ht')
      refine mem_iUnion₂.mpr ⟨s,Finset.mem_erase.mpr ⟨?_,hs⟩,hts⟩
      intro hsq
      exact htq (le_antisymm (hsq ▸ hts.2) ht.1)
  have htailVar := ih (E.erase q) (Finset.erase_ssubset hq) (q.2) b
    (hbds q hq).2
    (fun s hs _ ht => ⟨(horder s hs).trans ht.1,ht.2.trans (hbds s (Finset.mem_of_mem_erase hs)).2⟩) htail
    (fun s hs => hpos s (Finset.mem_of_mem_erase hs))
    (fun s hs t ht => hdis s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht))
  have hsum : (∑ s ∈ E,eVariationOn f (Icc s.1 s.2)) =
      eVariationOn f (Icc q.1 q.2)+(∑ s ∈ E.erase q,eVariationOn f (Icc s.1 s.2)) := by
    have hh := Finset.sum_insert (f := fun s : ℝ × ℝ => eVariationOn f (Icc s.1 s.2)) (Finset.notMem_erase q E)
    rwa [Finset.insert_erase hq] at hh
  rw [hsum,htailVar,hqa]
  have hs := eVariationOn.Icc_add_Icc f (s := univ) (a := a) (b := q.2) (c := b)
    ((hqa ▸ (hpos q hq).le)) (hbds q hq).2 (mem_univ _)
  simpa only [univ_inter] using hs
end MCWDClassification
