module
public import MCWDClassification.External.DifferentialGeometry.Topology.Simplex.Coordinates

/-!
# Finite simplex coordinate compatibility

The coordinate carrier and operations are the existing DifferentialGeometry port.
The coordinate bound below retains the proof from Mathlib/Analysis/Convex/StdSimplex.lean
at revision 065356127b1dc0016f66b7283ce0ce2c4055aa55, now stated for coordinateSet.

Copyright (c) 2019 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 licence as described in LICENSE.
Original Mathlib authors: Alexander Bentkamp, Yury Kudryashov, Yaël Dillies, Joël Riou.
-/
@[expose] public section
noncomputable section
open Set
namespace Convexity.StdSimplex

attribute [instance 2000] coordinateSetFunLike

/-- Function extensionality for finite simplex coordinates. -/
theorem coordinate_ext {R I : Type*} [Semiring R] [PartialOrder R] [Fintype I]
    {x y : coordinateSet R I} (h : (x : I → R) = (y : I → R)) : x = y :=
  Subtype.ext h

/-- The coordinate vertex as an ordinary function. -/
@[simp] theorem coordinateSingle_coe {R I : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype I] [DecidableEq I]
    (i : I) : (coordinateSingle (S := R) i : I → R) = Pi.single i (1 : R) := rfl

/-- Evaluation of the existing coordinate vertex in its function representation. -/
@[simp] theorem coordinateSingle_apply {R I : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype I] [DecidableEq I]
    (i j : I) : (coordinateSingle (S := R) i) j = (Pi.single i (1 : R) : I → R) j := rfl


/-- Coordinate closedness, using the existing finite-coordinate compactness theorem. -/
theorem isClosed_coordinateSet (R I : Type*) [Semiring R] [PartialOrder R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [OrderClosedTopology R]
    [CompactIccSpace R] [IsOrderedAddMonoid R] [Fintype I] :
    IsClosed (coordinateSet R I) :=
  (isCompact_coordinateSet R I).isClosed

/-- Each finite simplex coordinate lies in the unit interval. -/
theorem mem_Icc_of_mem_coordinateSet {R I : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R] [Fintype I]
    {f : I → R} (hf : f ∈ coordinateSet R I) (i : I) : f i ∈ Icc (0 : R) 1 :=
  ⟨hf.1 i,hf.2 ▸ Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i)⟩

/-- Sum of the coordinate values of the existing function-subtype simplex. -/
theorem coordinate_sum_eq_one {R I : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype I]
    (x : coordinateSet R I) : ∑ i, x i = 1 := x.property.2

/-- Upper coordinate bound, in the existing finite function representation. -/
theorem coordinate_le_one {R I : Type*}
    [Semiring R] [PartialOrder R] [IsOrderedRing R] [Fintype I]
    (x : coordinateSet R I) (i : I) : x i ≤ 1 :=
  (mem_Icc_of_mem_coordinateSet x.property i).2

end Convexity.StdSimplex
