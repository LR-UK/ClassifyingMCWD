module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators ENNReal
namespace MCWDClassification
/-- Disjoint OPEN original parameter intervals can share endpoints, but
their CLOSED-interval variations still charge the original carrier only
once. The intervals are ordered from their actual endpoints inside the
proof; no ordering or aggregate length inequality is assumed. -/
theorem finite_open_disjoint_interval_variation_le_union
    {Y : Type*} [PseudoEMetricSpace Y] (f : ℝ → Y) (F : Finset (ℝ × ℝ))
    (hpos : ∀ p ∈ F,p.1 < p.2)
    (hdis : ∀ p ∈ F,∀ q ∈ F,p ≠ q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) :
    (∑ p ∈ F,eVariationOn f (Icc p.1 p.2)) ≤
      eVariationOn f (⋃ p ∈ F,Icc p.1 p.2) := by
  classical
  revert hpos hdis
  refine Finset.strongInductionOn F ?_
  intro F ih hpos hdis
  obtain hF | hF := F.eq_empty_or_nonempty
  · subst F
    simp
  · let L := F.image Prod.fst
    have hL : L.Nonempty := hF.image _
    obtain ⟨q,hq,hqm⟩ := Finset.mem_image.mp (Finset.min'_mem L hL)
    have hmin (p) (hp : p ∈ F) : q.1 ≤ p.1 := by
      rw [hqm]
      exact Finset.min'_le L p.1 (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    have horder (p) (hp : p ∈ F.erase q) : q.2 ≤ p.1 := by
      by_contra hn
      have hqp : p.1 < q.2 := lt_of_not_ge hn
      obtain ⟨r,hr1,hr2⟩ := exists_between (lt_min hqp (hpos p (Finset.mem_of_mem_erase hp)))
      exact disjoint_left.mp (hdis q hq p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm)
        ⟨(hmin p (Finset.mem_of_mem_erase hp)).trans_lt hr1,hr2.trans_le (min_le_left _ _)⟩
        ⟨hr1,hr2.trans_le (min_le_right _ _)⟩
    have htail := ih (F.erase q) (Finset.erase_ssubset hq)
      (fun p hp => hpos p (Finset.mem_of_mem_erase hp))
      (fun p hp r hr => hdis p (Finset.mem_of_mem_erase hp) r (Finset.mem_of_mem_erase hr))
    have hsum : (∑ p ∈ F,eVariationOn f (Icc p.1 p.2)) =
        eVariationOn f (Icc q.1 q.2)+(∑ p ∈ F.erase q,eVariationOn f (Icc p.1 p.2)) := by
      have hh := Finset.sum_insert (f := fun p : ℝ × ℝ => eVariationOn f (Icc p.1 p.2)) (Finset.notMem_erase q F)
      rwa [Finset.insert_erase hq] at hh
    have hU : (⋃ p ∈ F,Icc p.1 p.2) = Icc q.1 q.2 ∪ ⋃ p ∈ F.erase q,Icc p.1 p.2 := by
      ext x
      constructor
      · intro hx
        obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
        by_cases hpq : p = q
        · exact Or.inl (hpq ▸ hxp)
        · exact Or.inr (mem_iUnion₂.mpr ⟨p,Finset.mem_erase.mpr ⟨hpq,hp⟩,hxp⟩)
      · rintro (hx | hx)
        · exact mem_iUnion₂.mpr ⟨q,hq,hx⟩
        · obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨p,Finset.mem_of_mem_erase hp,hxp⟩
    rw [hsum,hU]
    apply (add_le_add le_rfl htail).trans
    apply eVariationOn.add_le_union
    intro x hx y hy
    obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp hy
    exact hx.2.trans ((horder p hp).trans hyp.1)
/-- Finite retained subarcs with disjoint open original parameter images
share one ORIGINAL full-edge variation budget, without a multiplicity
factor for the number of subdivisions. -/
theorem finite_open_disjoint_subinterval_variation_le
    {Y : Type*} [PseudoEMetricSpace Y] (f : ℝ → Y) (F : Finset (ℝ × ℝ))
    {a b : ℝ} (hpos : ∀ p ∈ F,p.1 < p.2)
    (hsub : ∀ p ∈ F,Icc p.1 p.2 ⊆ Icc a b)
    (hdis : ∀ p ∈ F,∀ q ∈ F,p ≠ q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) :
    (∑ p ∈ F,eVariationOn f (Icc p.1 p.2)) ≤ eVariationOn f (Icc a b) := by
  apply (finite_open_disjoint_interval_variation_le_union f F hpos hdis).trans
  apply eVariationOn.mono
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
  exact hsub p hp hxp
end MCWDClassification
