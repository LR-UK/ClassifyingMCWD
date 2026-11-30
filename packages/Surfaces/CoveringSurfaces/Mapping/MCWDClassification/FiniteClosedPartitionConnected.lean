module
public import Mathlib.Topology.Connected.Clopen
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A finite disjoint closed cover of a nonempty preconnected space has
one member equal to the whole space. Empty members are permitted. -/
theorem exists_univ_of_finite_disjoint_closed_cover
    {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] [Finite ι]
    (F : ι → Set X) (hclosed : ∀ i,IsClosed (F i))
    (hpair : ∀ i j,i ≠ j → Disjoint (F i) (F j))
    (hcover : (⋃ i,F i) = univ) : ∃ i,F i = univ := by
  classical
  let x : X := Classical.choice inferInstance
  have hx : x ∈ ⋃ i,F i := by rw [hcover];trivial
  obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
  have hcompl : (F i)ᶜ = ⋃ j : {j : ι // j ≠ i},F j.val := by
    ext z
    constructor
    · intro hz
      have hzcover : z ∈ ⋃ j,F j := by rw [hcover];trivial
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzcover
      have hji : j ≠ i := fun heq => hz (heq ▸ hj)
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩
    · intro hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz
      intro hzi
      exact disjoint_left.mp (hpair j.val i j.property) hj hzi
  have hopen : IsOpen (F i) := by
    rw [←isClosed_compl_iff,hcompl]
    exact isClosed_iUnion_of_finite (fun j => hclosed j.val)
  rcases isClopen_iff.mp (show IsClopen (F i) from ⟨hclosed i,hopen⟩) with hempty | huniv
  · rw [hempty] at hxi
    exact hxi.elim
  · exact ⟨i,huniv⟩
end MCWDClassification
