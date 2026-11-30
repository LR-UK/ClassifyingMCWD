module
public import MCWDClassification.ComplexOriginalStarSectorIncidence
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
/-- One genuine direction has at MOST one consecutive successor. This is
derived from the checked totality of cyclic direction order. -/
theorem sectorPair_successor_unique {D : Set Plane}
    (hdir : ∀ z ∈ D,Plane.IsDirection z) {d u v : Plane}
    (hu : Plane.IsSectorPair D d u) (hv : Plane.IsSectorPair D d v) : u = v := by
  by_contra hne
  have hdi := hdir d hu.1
  have hui := hdir u hu.2.1
  have hvi := hdir v hv.2.1
  have hud : u ≠ Plane.dir d := by rw [Plane.dir_self hdi];exact hu.2.2.1.symm
  have hvd : v ≠ Plane.dir d := by rw [Plane.dir_self hdi];exact hv.2.2.1.symm
  rcases Plane.mem_arcCCW_total hdi.ne_zero hui hvi hne hud hvd with h | h
  · exact hv.2.2.2 u hu.2.1 h
  · exact hu.2.2.2 v hv.2.1 h
/-- The ACTUAL consecutive gaps of distinct genuine branch directions
number at most the original branches. No sector count is assumed. -/
theorem indexed_sector_pairs_ncard_le_branches
    {ι : Type*} [Fintype ι] (d : ι → Plane) (hd : ∀ i,Plane.IsDirection (d i))
    (hi : Injective d) (P : Set (ι × ι))
    (hP : ∀ ij ∈ P,Plane.IsSectorPair (range d) (d ij.1) (d ij.2)) :
    P.ncard ≤ Fintype.card ι := by
  classical
  let : Fintype P := Fintype.ofFinite _
  have hdir : ∀ z ∈ range d,Plane.IsDirection z := by rintro z ⟨i,rfl⟩;exact hd i
  have hinj : Injective (fun ij : P => ij.val.1) := by
    intro ij kl he
    apply Subtype.ext
    apply Prod.ext he
    have hh := sectorPair_successor_unique hdir (hP ij ij.property)
      (by simpa only [he] using hP kl kl.property)
    exact hi hh
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective (fun ij : P => ij.val.1) hinj
end MCWDClassification
