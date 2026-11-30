module
public import MCWDClassification.DistinctJordanCrosscutTwoSides
public import Schoenflies.GeneralCrosscut
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification

/-- A proper polygonal cut ending twice on the ORIGINAL outer Jordan
curve gives EXACTLY TWO actual components of any connected open subdomain
containing its interior. Both sides genuinely meet that subdomain near an
interior cut point. No slit-domain Jordan or two-component premise. -/
theorem original_outer_boundary_crosscut_exactly_two_components
    {U D P : Set Plane} {p q : Plane}
    (hU : IsOpen U) (hUc : IsConnected U) (hD : TauCeti.IsJordanCurve D)
    (hUD : U ⊆ inside D) (hp : p ∈ D) (hq : q ∈ D)
    (hpq : p ≠ q) (harc : IsArcBetween P p q) (hpoly : IsPolygonal P)
    (hinside : P \ {p,q} ⊆ U) :
    ∃ l ∈ U \ P,∃ r ∈ U \ P,
      connectedComponentIn (U \ P) l ≠ connectedComponentIn (U \ P) r ∧
      connectedComponentIn (U \ P) '' (U \ P) =
        {connectedComponentIn (U \ P) l,connectedComponentIn (U \ P) r} := by
  have hj : ∀ S : Set Plane,IsJordanCurve S → IsSeparating S := fun _ h => jordan_curve_theorem h
  have h : IsCrosscut D P p q := ⟨schoenflies_jordan_of_tauCeti hD,harc,hpoly,hp,hq,
    hinside.trans hUD⟩
  obtain ⟨A₁,A₂,hcut⟩ := exists_isCutPair h.curve hp hq hpq
  obtain ⟨w,hwP,hwEnds⟩ := Set.not_subset.mp harc.not_subset_pair
  have hwU : w ∈ U := hinside ⟨hwP,hwEnds⟩
  have hw₁ : w ∈ closure (inside (A₁ ∪ P)) := by
    apply frontier_subset_closure
    rw [h.frontier_side hj hcut]
    exact Or.inr hwP
  have hw₂ : w ∈ closure (inside (A₂ ∪ P)) := by
    apply frontier_subset_closure
    rw [h.frontier_side hj hcut.symm]
    exact Or.inr hwP
  obtain ⟨l,hlU,hlS⟩ := mem_closure_iff.mp hw₁ U hU hwU
  obtain ⟨r,hrU,hrS⟩ := mem_closure_iff.mp hw₂ U hU hwU
  have hl : l ∈ U \ P := ⟨hlU,(h.side_subset hj hcut hlS).2⟩
  have hr : r ∈ U \ P := ⟨hrU,(h.side_subset hj hcut.symm hrS).2⟩
  have hsub : U \ P ⊆ inside D \ P := fun z hz => ⟨hUD hz.1,hz.2⟩
  have hleft : connectedComponentIn (U \ P) l ⊆ inside (A₁ ∪ P) := by
    rw [←h.side_isComponent hj hcut l hlS]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hl) ((connectedComponentIn_subset (U \ P) l).trans hsub)
  have hright : connectedComponentIn (U \ P) r ⊆ inside (A₂ ∪ P) := by
    rw [←h.side_isComponent hj hcut.symm r hrS]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hr) ((connectedComponentIn_subset (U \ P) r).trans hsub)
  have hne : connectedComponentIn (U \ P) l ≠ connectedComponentIn (U \ P) r := by
    intro he
    have hlR : l ∈ inside (A₂ ∪ P) := hright (he ▸ mem_connectedComponentIn hl)
    exact disjoint_left.mp (h.disjoint_sides hj hcut) hlS hlR
  have hpNot : p ∉ U := fun hpU => (hUD hpU).1 hp
  have hqNot : q ∉ U := fun hqU => (hUD hqU).1 hq
  obtain ⟨_,a,ha,b,hb,hcover⟩ := polygonal_crosscut_component_range_subset_pair
    hU hUc.isPreconnected harc hpoly hpNot hqNot hinside
  have hlmem := hcover (mem_image_of_mem (connectedComponentIn (U \ P)) hl)
  have hrmem := hcover (mem_image_of_mem (connectedComponentIn (U \ P)) hr)
  refine ⟨l,hl,r,hr,hne,Subset.antisymm ?_ ?_⟩
  · intro S hS
    have hSmem := hcover hS
    simp only [mem_insert_iff,mem_singleton_iff] at hlmem hrmem hSmem ⊢
    aesop
  · intro S hS
    rcases mem_insert_iff.mp hS with he | he
    · exact he ▸ mem_image_of_mem (connectedComponentIn (U \ P)) hl
    · exact mem_singleton_iff.mp he ▸ mem_image_of_mem (connectedComponentIn (U \ P)) hr

end MCWDClassification
