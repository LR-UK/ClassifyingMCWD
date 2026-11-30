module
public import MCWDClassification.BoundedJordanDomainDecomposition
public import MCWDClassification.JordanFilledTopologicalDisc
public import MCWDClassification.PlanarEulerRestoration
public import MCWDClassification.JordanDomainDiscExcisionEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- An actual closed topological disc has finite singular homology and
Euler characteristic one, by the existing contractible-space theorem. -/
theorem IsClosedTopologicalDisc.homological_euler
    (k : Type) [Field k] {A : Set ℂ} (hA : IsClosedTopologicalDisc A) :
    finiteHomologyType k (TopCat.of A) ∧ eulerChar k (TopCat.of A) = 1 := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hA
  let : ContractibleSpace ↥(closedBall (0 : ℂ) r) :=
    (convex_closedBall (0 : ℂ) r).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
  refine ⟨(finiteHomologyType_iff_of_homeomorph k
    (X := TopCat.of ↥(closedBall (0 : ℂ) r)) (Y := TopCat.of A) e).mp
      (finiteHomologyType_of_contractible k), ?_⟩
  exact (eulerChar_eq_of_homeomorph k
    (X := TopCat.of ↥(closedBall (0 : ℂ) r)) (Y := TopCat.of A) e).symm.trans
      (eulerChar_of_contractible k)

/-- Count the exact Jordan holes in the same chosen complex coordinates.
Finite core homology is supplied separately by the actual triangulation;
no closure identity or boundary-cardinality identity is assumed. -/
theorem jordan_domain_plane_euler_of_finite_homology
    (k : Type) [Field k] (e : Plane ≃ₜ ℂ)
    {U : Set Plane} (hU : IsOpen U) (hUc : IsConnected U) (hUk : IsCompact (closure U))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C)
    (hfinite : finiteHomologyType k (TopCat.of ↥(e '' closure U))) :
    eulerChar k (TopCat.of ↥(e '' closure U)) = 2 - (s.card : ℤ) := by
  classical
  obtain ⟨D, hDs, t, hts, hDt, hst, hCS, hfilled, hcell, hcl, hfr, hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hU hUc hUk s hJ hdis hfront
  let I := ↥(t : Set (Set Plane))
  let P := e '' (D ∪ inside D)
  let K : I → Set ℂ := fun i => e '' (i.val ∪ inside i.val)
  have hP : IsClosedTopologicalDisc P := isClosedTopologicalDisc_image_filled_jordan e (hJ D hDs)
  have hK (i : I) : IsClosedTopologicalDisc (K i) :=
    isClosedTopologicalDisc_image_filled_jordan e (hJ i.val (hts i.property))
  have hKD : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hbeq : b = a := e.injective hba
    subst b
    exact disjoint_left.mp
      (hfilled i.val i.property j.val j.property (fun h => hij (Subtype.ext h))) ha hb
  have hKP (i : I) : K i ⊆ P :=
    image_mono ((hCS i.val i.property).trans subset_union_right)
  have hKint (i : I) : interior (K i) = e '' inside i.val := by
    rw [← e.image_interior, ← closure_jordan_inside (hJ i.val (hts i.property)),
      interior_closure_jordan_inside (hJ i.val (hts i.property))]
  have hcore : P \ ⋃ i : I, interior (K i) = e '' closure U := by
    ext x
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hn⟩
      refine ⟨a, ?_, rfl⟩
      rw [hcl]
      refine ⟨ha, ?_⟩
      intro hai
      obtain ⟨C, hCt, haC⟩ := mem_iUnion₂.mp hai
      apply hn
      exact mem_iUnion.mpr ⟨⟨C, hCt⟩, (hKint ⟨C, hCt⟩).symm ▸ mem_image_of_mem e haC⟩
    · rintro ⟨a, ha, rfl⟩
      rw [hcl] at ha
      refine ⟨mem_image_of_mem e ha.1, ?_⟩
      intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [hKint] at hxi
      obtain ⟨b, hb, hba⟩ := hxi
      have hbeq : b = a := e.injective hba
      subst b
      exact ha.2 (mem_iUnion₂.mpr ⟨i.val, i.property, hb⟩)
  have hHcore : finiteHomologyType k (TopCat.of ↥(P \ ⋃ i : I, interior (K i))) := by
    rw [hcore]
    exact hfinite
  obtain ⟨_, hrestore⟩ := finite_plane_disc_euler_restoration k P K hK hKD hKP hHcore
  rw [hcore, hP.homological_euler k |>.2] at hrestore
  have hIcard : Fintype.card I = t.card := by simp [I]
  rw [hIcard] at hrestore
  have hcast : (s.card : ℤ) = (t.card : ℤ) + 1 := by exact_mod_cast hcard
  omega

end MCWDClassification
