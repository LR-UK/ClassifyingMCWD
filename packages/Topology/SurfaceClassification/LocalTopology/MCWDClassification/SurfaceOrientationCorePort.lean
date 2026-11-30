module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original orientation definitions from qinz1yang/differential-geometry,
bafefb7ce5ce7e40417641d67e6e95727b7bba1f. Apache-2.0.
Only the core used by rational surface top homology is included.
Previously verified coface declarations are imported rather than duplicated. -/
public import MCWDClassification.SurfaceCofaceCountingPort
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*}
def incidenceIndex (r : LinearOrder E) (s : Finset E) (v : E) : ℕ :=
  let _ := r
  (s.filter fun w => w < v).card

def incidenceSign (r : LinearOrder E) (s : Finset E) (v : E) : ℤ :=
  (-1 : ℤ) ^ incidenceIndex r s v

def simplexBoundaryCoefficient (r : LinearOrder E) (s t : Finset E) : ℤ :=
  ∑ v ∈ s, if s.erase v = t then incidenceSign r s v else 0

theorem simplexBoundaryCoefficient_erase (r : LinearOrder E) {s : Finset E} {v : E}
    (hv : v ∈ s) : simplexBoundaryCoefficient r s (s.erase v) = incidenceSign r s v := by
  classical
  rw [simplexBoundaryCoefficient, Finset.sum_eq_single v]
  · rw [ite_eq_left rfl]
  · intro w hw hwv
    rw [ite_eq_right]
    exact fun he => hwv ((Finset.erase_inj s hw).mp he)
  · exact fun h => False.elim (h hv)

noncomputable def orientedBoundary
    [AddCommGroup E] [Module ℝ E] (r : LinearOrder E)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → ℤ) (t : Finset E) : ℤ :=
  ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 1),
    c s * simplexBoundaryCoefficient r s t

structure CoherentOrientation
    [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] where
  vertexOrder : LinearOrder E
  sign : Finset E → ℤ
  sign_top : ∀ s ∈ K.faces, s.card = n + 1 → sign s = 1 ∨ sign s = -1
  coherent : ∀ t ∈ K.faces, t.card = n →
    (faceCofaces K t (n + 1)).card ≠ 1 →
      orientedBoundary vertexOrder K n sign t = 0

def IsOrientable
    [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] : Prop :=
  Nonempty (CoherentOrientation n K)

theorem simplexBoundaryCoefficient_eq_one_or_neg_one
    (r : LinearOrder E) {s t : Finset E} (hts : t ⊆ s)
    (hcard : t.card + 1 = s.card) :
    simplexBoundaryCoefficient r s t = 1 ∨ simplexBoundaryCoefficient r s t = -1 := by
  obtain ⟨v, hvt, hvs⟩ := Finset.exists_eq_insert_iff.mpr ⟨hts, hcard⟩
  have hv : v ∈ s := hvs ▸ Finset.mem_insert_self v t
  have herase : @Finset.erase E r.toDecidableEq s v = t := by
    rw [← hvs, Finset.erase_insert hvt]
  rw [← herase, simplexBoundaryCoefficient_erase r hv, incidenceSign]
  exact neg_one_pow_eq_or ℤ (incidenceIndex r s v)

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.incidenceIndex
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.incidenceSign
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient_erase
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.orientedBoundary
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.CoherentOrientation
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsOrientable
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.simplexBoundaryCoefficient_eq_one_or_neg_one
