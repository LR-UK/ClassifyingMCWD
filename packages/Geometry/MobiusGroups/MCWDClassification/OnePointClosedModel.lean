module
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Sets.VietorisTopology

@[expose] public section
open Set Function Topology TopologicalSpace
open scoped OnePoint
noncomputable section
namespace MCWDClassification

variable {X : Type*} [TopologicalSpace X]

/-- Compact subsets of the one-point compactification containing infinity.
This supplies a candidate model for the closed-set geometric topology;
comparison with the manuscript's clauses requires nonempty sequence terms (N009). -/
abbrev ClosedSetCompactification (X : Type*) [TopologicalSpace X] :=
  {K : Compacts (OnePoint X) // (∞ : OnePoint X) ∈ K}

def compactifyClosedSet (F : Closeds X) : ClosedSetCompactification X := by
  let S : Set (OnePoint X) := insert ∞ ((↑) '' (F : Set X))
  have hS : IsClosed S := by
    apply (OnePoint.isClosed_iff_of_mem (show (∞ : OnePoint X) ∈ S from mem_insert _ _)).mpr
    convert F.isClosed using 1
    ext x
    simp [S]
  exact ⟨⟨S, hS.isCompact⟩, mem_insert _ _⟩

@[simp] theorem coe_mem_compactifyClosedSet (F : Closeds X) (x : X) :
    (x : OnePoint X) ∈ (compactifyClosedSet F).val ↔ x ∈ F := by
  change (x : OnePoint X) ∈ insert ∞ ((↑) '' (F : Set X)) ↔ x ∈ F
  simp

variable [T2Space X] [LocallyCompactSpace X]

def decompactifyClosedSet (K : ClosedSetCompactification X) : Closeds X :=
  ⟨(↑) ⁻¹' (K.val : Set (OnePoint X)),
    K.val.isCompact.isClosed.preimage OnePoint.continuous_coe⟩

@[simp] theorem mem_decompactifyClosedSet (K : ClosedSetCompactification X) (x : X) :
    x ∈ decompactifyClosedSet K ↔ (x : OnePoint X) ∈ K.val := Iff.rfl

theorem decompactify_compactify (F : Closeds X) :
    decompactifyClosedSet (compactifyClosedSet F) = F := by
  ext x
  simp

theorem compactify_decompactify (K : ClosedSetCompactification X) :
    compactifyClosedSet (decompactifyClosedSet K) = K := by
  apply Subtype.ext
  ext x
  induction x using OnePoint.rec with
  | infty => exact iff_of_true (compactifyClosedSet _).property K.property
  | coe x => simp

/-- Every closed subset is represented, including the empty set. -/
def closedSetCompactificationEquiv : Closeds X ≃ ClosedSetCompactification X where
  toFun := compactifyClosedSet
  invFun := decompactifyClosedSet
  left_inv := decompactify_compactify
  right_inv := compactify_decompactify

omit [LocallyCompactSpace X] in
theorem isClosed_compacts_containing_infty :
    IsClosed {K : Compacts (OnePoint X) | (∞ : OnePoint X) ∈ K} := by
  have h := Compacts.isClosed_inter_nonempty_of_isClosed
    (isClosed_singleton : IsClosed ({∞} : Set (OnePoint X)))
  simpa only [Set.inter_singleton_nonempty, SetLike.mem_coe] using h

/-- Compactness of the ambient model, not yet compactness of closed subgroups. -/
instance closedSetCompactificationCompactSpace : CompactSpace (ClosedSetCompactification X) :=
  isCompact_iff_compactSpace.mp isClosed_compacts_containing_infty.isCompact

end MCWDClassification


