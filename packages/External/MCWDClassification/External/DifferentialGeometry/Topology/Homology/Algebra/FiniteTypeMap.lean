/-
Pinned planar-Euler reuse: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original path: DifferentialGeometry/Topology/Homology/Algebra/FiniteTypeMap.lean. Original authorship and Apache-2.0 licence retained.
Local adaptation: module/public exposure, local import prefix and Lean compatibility.
No mathematical theorem statement is intentionally changed. See audit/references/PlanarEulerPortProvenance_2026-11-07.json.
-/
module
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.Algebra.FiniteType
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v
namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Field k]
  {K L : ChainComplex (ModuleCat.{v} k) ℕ} (φ : K ⟶ L) [QuasiIso φ]

include φ

theorem finiteHomologyType_iff_of_quasiIso : finiteHomologyType K ↔ finiteHomologyType L := by
  have transport {A B : ChainComplex (ModuleCat.{v} k) ℕ}
      (e : ∀ n, A.homology n ≅ B.homology n) (h : finiteHomologyType A) :
      finiteHomologyType B := by
    constructor
    · intro n
      have := h.1 n
      exact (e n).toLinearEquiv.finiteDimensional
    · obtain ⟨N, hN⟩ := h.2
      exact ⟨N, fun n hn => (hN n hn).of_iso (e n).symm⟩
  exact ⟨transport (fun n => isoOfQuasiIsoAt φ n), transport (fun n => (isoOfQuasiIsoAt φ n).symm)⟩

theorem homologyEulerChar_eq_of_quasiIso : K.homologyEulerChar = L.homologyEulerChar := by
  apply finsum_congr
  intro n
  rw [(isoOfQuasiIsoAt φ n).toLinearEquiv.finrank_eq]

end DifferentialGeometry.HomologicalComplex
