module
public import MCWDClassification.TranslatedArcClosedUnion
public import MCWDClassification.CompactCurveWholeLeaf

@[expose] public section
open Set Function
namespace MCWDClassification

/-- A bi-infinite sequence of connected joining arcs is connected when
consecutive endpoints agree. -/
theorem isConnected_translated_arc_union
    {X : Type*} [TopologicalSpace X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩) :
    IsConnected (⋃ n, range (P n)) := by
  let R : ℤ → ℤ → Prop := fun n m => (range (P n) ∩ range (P m)).Nonempty
  have hf (n : ℤ) : R n (n + 1) :=
    ⟨P n ⟨1, by simp⟩, ⟨⟨⟨1, by simp⟩, rfl⟩, ⟨⟨0, by simp⟩, (hjoin n).symm⟩⟩⟩
  have hb (n : ℤ) : R n (n - 1) := by
    obtain ⟨x, hx, hy⟩ := hf (n - 1)
    exact ⟨x, by simpa using hy, hx⟩
  apply IsConnected.iUnion_of_reflTransGen
    (fun n => isConnected_range (hP n))
  intro i j
  have hall (k : ℤ) : Relation.ReflTransGen R i (i + k) := by
    induction k using Int.induction_on with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R i i)
    | succ k ih => simpa only [add_assoc] using ih.tail (hf (i + (k : ℤ)))
    | pred k ih => simpa only [add_sub_assoc] using ih.tail (hb (i + -(k : ℤ)))
  simpa using hall (j - i)

/-- Combine the translated-arc closedness and connectedness with local
level coverage to obtain the whole lifted leaf. The local coverage input
must still be supplied from the actual coordinate neighbourhoods. -/
theorem translated_arc_union_eq_levelComponent
    {X Y : Type*} [TopologicalSpace X] [T2Space X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (hP : ∀ n, Continuous (P n))
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℝ) (hq : Continuous q) (c t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + ((n : ℝ) + (s : ℝ)) * t)
    (u : X → Y)
    (hlevel : ∀ n s, u (P n s) = u (P 0 ⟨0, by simp⟩))
    (hlocal : ∀ n s, ∃ V : Set X, IsOpen V ∧ P n s ∈ V ∧
      {z | u z = u (P n s)} ∩ V ⊆ ⋃ m, range (P m)) :
    (⋃ n, range (P n)) = levelComponent u (P 0 ⟨0, by simp⟩) := by
  apply closed_connected_locally_full_level_eq_component u (⋃ n, range (P n)) (P 0 ⟨0, by simp⟩)
    (mem_iUnion.mpr ⟨0, ⟨⟨0, by simp⟩, rfl⟩⟩)
    (isClosed_translated_arc_union P hP q hq c t ht hcoord)
    (isConnected_translated_arc_union P hP hjoin).isPreconnected
  · intro y hy
    obtain ⟨n, s, rfl⟩ := mem_iUnion.mp hy
    exact hlevel n s
  · intro y hy
    obtain ⟨n, s, rfl⟩ := mem_iUnion.mp hy
    exact hlocal n s

end MCWDClassification
