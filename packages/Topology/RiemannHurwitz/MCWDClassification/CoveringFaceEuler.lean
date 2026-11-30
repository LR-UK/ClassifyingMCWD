module
public import MCWDClassification.CoveringFaceFibres
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.EulerCharacteristic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ E} {p : X → K.space}

local instance [Finite (coveringVertex K p)] :
    Finite (coveringPrecomplex K p).faces := coveringPrecomplex.finite_faces.to_subtype

local instance [Finite (coveringVertex K p)] :
    Finite (coveringComplex K p).faces := (coveringComplex_faces_finite K p).to_subtype

open Classical in
/-- A finite covering has exactly one lifted copy of every simplex per
sheet. The alternating sum is over all actual faces, in every dimension. -/
theorem covering_precomplex_faceEulerChar [FiniteDimensional ℝ E]
    [Finite K.faces] [Finite (coveringVertex K p)]
    (hp : IsCoveringMap p) (d : ℕ)
    (hdegree : ∀ y : K.space, Nat.card {x : X // p x = y} = d) :
    faceEulerChar (coveringPrecomplex K p) =
      (d : ℤ) * faceEulerChar K.toPreAbstractSimplicialComplex := by
  classical
  let S := (Set.toFinite (coveringPrecomplex K p).faces).toFinset
  let T := (Set.toFinite K.faces).toFinset
  let g : Finset (coveringVertex K p) → Finset E := fun s => s.image coveringVertex.base
  have hmap : ∀ s ∈ S, g s ∈ T := by
    intro s hs
    obtain ⟨ds⟩ := coveringPrecomplex.mem_faces_iff.mp
      ((Set.toFinite (coveringPrecomplex K p).faces).mem_toFinset.mp hs)
    exact (Set.toFinite K.faces).mem_toFinset.mpr ds.face
  have hcount (t : Finset E) (ht : t ∈ T) : (S.filter (fun s => g s = t)).card = d := by
    have htf : t ∈ K.faces := (Set.toFinite K.faces).mem_toFinset.mp ht
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces htf
    let y : K.space := ⟨v, K.subset_space htf hv⟩
    have hc := covering_faces_over_card_eq_actual_fibre hp htf (y := y) hv
    have hsub := Nat.subtype_card
      (p := fun s : Finset (coveringVertex K p) =>
        s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t)
      (S.filter (fun s => g s = t)) (fun s => by simp [S, g])
    exact hsub.symm.trans (hc.trans (hdegree y))
  change (∑ s ∈ S, -(-1 : ℤ) ^ s.card) = (d : ℤ) * ∑ t ∈ T, -(-1 : ℤ) ^ t.card
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ = ∑ t ∈ T, (d : ℤ) * -(-1 : ℤ) ^ t.card := by
      apply Finset.sum_congr rfl
      intro t ht
      calc
        _ = ∑ _s ∈ S.filter (fun s => g s = t), -(-1 : ℤ) ^ t.card := by
          apply Finset.sum_congr rfl
          intro s hs
          obtain ⟨hsS, hst⟩ := Finset.mem_filter.mp hs
          obtain ⟨ds⟩ := coveringPrecomplex.mem_faces_iff.mp
            ((Set.toFinite (coveringPrecomplex K p).faces).mem_toFinset.mp hsS)
          rw [covering_face_card_eq_base_card ds]
          change -(-1 : ℤ) ^ (g s).card = _
          rw [hst]
        _ = _ := by simp [hcount t ht]
    _ = _ := (Finset.mul_sum T _ (d : ℤ)).symm

open Classical in
/-- The geometric canonical covering triangulation has the same Euler sum
as its lifted abstract complex, hence degree times the base Euler sum. -/
theorem covering_complex_faceEulerChar [FiniteDimensional ℝ E]
    [Finite K.faces] [Finite (coveringVertex K p)]
    (hp : IsCoveringMap p) (d : ℕ)
    (hdegree : ∀ y : K.space, Nat.card {x : X // p x = y} = d) :
    faceEulerChar (coveringComplex K p).toPreAbstractSimplicialComplex =
      (d : ℤ) * faceEulerChar K.toPreAbstractSimplicialComplex := by
  change faceEulerChar ((coveringPrecomplex K p).map (coveringVertexPoint K p)) = _
  rw [faceEulerChar_map_of_injective _ _ (coveringVertexPoint_injective K p)]
  exact covering_precomplex_faceEulerChar hp d hdegree

end MCWDClassification
