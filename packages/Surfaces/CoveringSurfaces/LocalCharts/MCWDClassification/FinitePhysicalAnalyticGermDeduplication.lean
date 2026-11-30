module
public import MCWDClassification.CompactAnalyticArcOverlay
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification

/-- Derive a finite family of DISTINCT physical full-arc germs on ONE
actual neighbourhood. Original source labels are retained by their exact
restricted carrier, so coincident geometric arcs do not discard separately
counted sheets. Pairwise isolated/coincident alternatives are derived. -/
theorem finite_regular_analytic_germs_distinct_physical_carriers
    {ι : Type*} [Fintype ι] (S : ι → Set ℂ) (p : ℂ)
    (hS : ∀ i,FunctionTheory.HasRegularAnalyticArcAt (S i) p) :
    ∃ U : Set ℂ,IsOpen U ∧ p ∈ U ∧ ∃ F : Finset (Set ℂ),
      (⋃ A ∈ F,A) = U ∩ ⋃ i,S i ∧
      (∀ A ∈ F,FunctionTheory.HasRegularAnalyticArcAt A p ∧ p ∈ A ∧ A ⊆ U ∧
        ∃ i,A = U ∩ S i) ∧
      (∀ i,U ∩ S i ∈ F) ∧
      ∀ A ∈ F,∀ B ∈ F,A ≠ B → A ∩ B ⊆ {p} := by
  classical
  obtain ⟨U,hU,hpU,hpair⟩ := finite_regular_analytic_germs_common_neighbourhood S p hS
  let F : Finset (Set ℂ) := Finset.univ.image (fun i : ι => U ∩ S i)
  have hmem (i : ι) : U ∩ S i ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have hcover : (⋃ A ∈ F,A) = U ∩ ⋃ i,S i := by
    ext z
    constructor
    · intro hz
      obtain ⟨A,hA,hzA⟩ := mem_iUnion₂.mp hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
      exact ⟨hzA.1,mem_iUnion.mpr ⟨i,hzA.2⟩⟩
    · rintro ⟨hzU,hzS⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hzS
      exact mem_iUnion₂.mpr ⟨U ∩ S i,hmem i,hzU,hi⟩
  refine ⟨U,hU,hpU,F,hcover,?_,hmem,?_⟩
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    have hreg : FunctionTheory.HasRegularAnalyticArcAt (U ∩ S i) p := by
      simpa only [inter_comm] using hasRegularAnalyticArcAt_inter_open (hS i) hU hpU
    have hpS : p ∈ S i := by
      obtain ⟨e,hpe,_,_,he0,haxis⟩ := hS i
      exact (haxis p hpe).mpr (by rw [he0];rfl)
    exact ⟨hreg,⟨hpU,hpS⟩,inter_subset_left,i,rfl⟩
  · intro A hA B hB hne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
    rcases hpair i j with heq | hiso
    · exact (hne (by ext z;exact and_congr_right (fun hz => heq z hz))).elim
    · intro z hz
      exact mem_singleton_iff.mpr (hiso z hz.1.1 ⟨hz.1.2,hz.2.2⟩)

end MCWDClassification
