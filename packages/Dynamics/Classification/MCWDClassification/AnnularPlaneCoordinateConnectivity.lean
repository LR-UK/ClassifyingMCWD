module
public import MCWDClassification.AnnularTopology
public import MCWDClassification.Prop52PartialAnnulusGeometry
public import MCWDClassification.JordanDomainConnectivityEuler
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

@[expose] public section
open Set Function Metric Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- An actual plane-domain annulus homeomorphism gives an ambient open
partial coordinate with the exact source and target sets. -/
theorem annular_plane_exists_ambient_coordinate
    (U : TopologicalSpace.Opens ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (e : U ≃ₜ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) :
    ∃ E : OpenPartialHomeomorph ℂ ℂ,
      E.source = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧ E.target = (U : Set ℂ) := by
  let A : TopologicalSpace.Opens ℂ := ⟨{w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩
  have hmid : ((r+1)/2 : ℝ) > 0 := by linarith
  let a : A := ⟨((r+1)/2 : ℝ),by
    change r < ‖(((r+1)/2 : ℝ) : ℂ)‖ ∧ ‖(((r+1)/2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmid]
    constructor <;> linarith⟩
  let s := A.openPartialHomeomorphSubtypeCoe ⟨a⟩
  let t := U.openPartialHomeomorphSubtypeCoe ⟨e.symm a⟩
  let E := s.symm.trans (e.symm.toOpenPartialHomeomorph.trans t)
  refine ⟨E,?_,?_⟩
  · simp [E,s,t,
      Homeomorph.toOpenPartialHomeomorph,Homeomorph.toOpenPartialHomeomorphOfImageEq,A]
    rfl
  · simp [E,s,t,
      Homeomorph.toOpenPartialHomeomorph,Homeomorph.toOpenPartialHomeomorphOfImageEq,A]

/-- A relatively compact round subannulus in ANY ambient open coordinate
has exactly two complementary sphere components. This reuses the actual
Jordan-boundary count, including infinity. -/
theorem sphereConnectivity_partial_coordinate_annulus
    (E : OpenPartialHomeomorph ℂ ℂ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hS : {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} ⊆ E.source) :
    sphereConnectivity (E '' {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}) = 2 := by
  classical
  obtain ⟨ho,hc,hk,_,hf,hJa,hJb,hd⟩ := prop52_partial_coordinate_annulus_geometry E ha hab hS
  let C := E '' sphere (0 : ℂ) a
  let D := E '' sphere (0 : ℂ) b
  have hne : C ≠ D := by
    intro heq
    have hx : E (a : ℂ) ∈ C := ⟨a,by rw [mem_sphere_zero_iff_norm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha],rfl⟩
    have hxD : E (a : ℂ) ∈ D := by rw [←heq];exact hx
    exact disjoint_left.mp hd hx hxD
  have hJ : ∀ K ∈ ({C,D} : Finset (Set ℂ)), TauCeti.IsJordanCurve K := by
    intro K hK
    simp only [Finset.mem_insert,Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · exact hJa
    · exact hJb
  have hdis : ∀ K ∈ ({C,D} : Finset (Set ℂ)), ∀ L ∈ ({C,D} : Finset (Set ℂ)),
      K ≠ L → Disjoint K L := by
    intro K hK L hL hKL
    simp only [Finset.mem_insert,Finset.mem_singleton] at hK hL
    rcases hK with rfl | rfl <;> rcases hL with rfl | rfl
    · exact False.elim (hKL rfl)
    · exact hd
    · exact hd.symm
    · exact False.elim (hKL rfl)
  have hfront : frontier (E '' {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}) =
      ⋃ K ∈ ({C,D} : Finset (Set ℂ)), K := by simpa only [Finset.mem_insert,
        Finset.mem_singleton,iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left] using hf
  have hh := sphereConnectivity_jordan_domain_eq_boundary_card ho hc hk {C,D} hJ hdis hfront
  have hcard : ({C,D} : Finset (Set ℂ)).card = 2 := by simp [hne]
  rw [hcard] at hh
  exact hh
end MCWDClassification
