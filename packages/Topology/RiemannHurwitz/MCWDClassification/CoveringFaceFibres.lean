module
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.CoveringTriangulation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Topology.PiecewiseLinear

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {K : Geometry.SimplicialComplex ℝ E} {p : X → K.space}

open Classical in
/-- A lifted face has exactly the cardinality of its base face. -/
theorem covering_face_card_eq_base_card
    {s : Finset (coveringVertex K p)} (d : CoveringFaceData K p s) :
    s.card = (s.image coveringVertex.base).card := by
  classical
  exact (Finset.card_image_of_injOn d.base_injective).symm

open Classical in
/-- Two faces above the same base face that contain the same actual lifted
vertex coincide, by uniqueness of lifting the contractible simplex. -/
theorem covering_faces_eq_of_shared_vertex [FiniteDimensional ℝ E]
    (hp : IsCoveringMap p) {s t : Finset (coveringVertex K p)}
    (d : CoveringFaceData K p s) (e : CoveringFaceData K p t)
    (hbase : s.image coveringVertex.base = t.image coveringVertex.base)
    {v : coveringVertex K p} (hvs : v ∈ s) (hvt : v ∈ t) : s = t := by
  apply d.eq_of_base_image_eq_of_lift_eq hp e hbase
    (y := coveringVertex.base v)
    (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hvs, rfl⟩)))
  exact (d.vertices v hvs).trans (e.vertices v hvt).symm

open Classical in
/-- Every vertex lift lies on exactly one lifted copy of the specified
base face. No normality or connectedness of the covering is assumed. -/
theorem exists_unique_covering_face_through_vertex [FiniteDimensional ℝ E]
    (hp : IsCoveringMap p) (v : coveringVertex K p) {t : Finset E}
    (ht : t ∈ K.faces) (hv : coveringVertex.base v ∈ t) :
    ∃! s : Finset (coveringVertex K p),
      s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t ∧ v ∈ s := by
  classical
  obtain ⟨s, d, hvs, hbase⟩ := exists_coveringFaceData_at_vertex K p hp v ht hv
  refine ⟨s, ⟨⟨d⟩, hbase, hvs⟩, ?_⟩
  intro q hq
  obtain ⟨e⟩ := coveringPrecomplex.mem_faces_iff.mp hq.1
  exact covering_faces_eq_of_shared_vertex hp e d (hq.2.1.trans hbase.symm) hq.2.2 hvs

open Classical in
/-- Lifted faces above a fixed base face are in bijection with the actual
vertex lifts of any chosen vertex of that face. -/
theorem covering_faces_over_equiv_vertex_fibre [FiniteDimensional ℝ E]
    (hp : IsCoveringMap p) {t : Finset E} (ht : t ∈ K.faces) {v : E} (hv : v ∈ t) :
    Nonempty (
      {s : Finset (coveringVertex K p) //
        s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t} ≃
      {w : coveringVertex K p // coveringVertex.base w = v}) := by
  classical
  let S := {s : Finset (coveringVertex K p) //
    s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t}
  let V := {w : coveringVertex K p // coveringVertex.base w = v}
  have hex (a : S) : ∃ w : coveringVertex K p, w ∈ a.val ∧ coveringVertex.base w = v := by
    have hv' : v ∈ a.val.image coveringVertex.base := by rw [a.property.2]; exact hv
    exact Finset.mem_image.mp hv'
  let f : S → V := fun a => ⟨(hex a).choose, (hex a).choose_spec.2⟩
  have hfmem (a : S) : (f a).val ∈ a.val := (hex a).choose_spec.1
  have hfi : Injective f := by
    intro a b hab
    apply Subtype.ext
    obtain ⟨da⟩ := coveringPrecomplex.mem_faces_iff.mp a.property.1
    obtain ⟨db⟩ := coveringPrecomplex.mem_faces_iff.mp b.property.1
    apply covering_faces_eq_of_shared_vertex hp da db
      (a.property.2.trans b.property.2.symm) (hfmem a)
    have heq : (f a).val = (f b).val := congrArg Subtype.val hab
    rw [heq]
    exact hfmem b
  have hfs : Surjective f := by
    intro w
    have hv' : coveringVertex.base w.val ∈ t := by rw [w.property]; exact hv
    obtain ⟨s, d, hws, hbase⟩ := exists_coveringFaceData_at_vertex K p hp w.val ht hv'
    let a : S := ⟨s, ⟨⟨d⟩, hbase⟩⟩
    refine ⟨a, Subtype.ext ?_⟩
    exact d.base_injective (hfmem a) hws ((f a).property.trans w.property.symm)
  exact ⟨Equiv.ofBijective f ⟨hfi, hfs⟩⟩

omit [TopologicalSpace X] in
open Classical in
/-- The selected lifted-vertex fibre is the genuine fibre of the original
covering projection, written in the base ambient coordinates. -/
theorem covering_vertex_fibre_equiv_actual
    {v : E} (hv : v ∈ K.vertices) :
    Nonempty ({w : coveringVertex K p // coveringVertex.base w = v} ≃
      {x : X // ((p x : K.space) : E) = v}) := by
  refine ⟨{
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.symm ▸ hv⟩, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }⟩


open Classical in
/-- Lifted copies of a face are in bijection with the fibre of the
original covering over any vertex of that face. -/
theorem covering_faces_over_equiv_actual_fibre [FiniteDimensional ℝ E]
    (hp : IsCoveringMap p) {t : Finset E} (ht : t ∈ K.faces)
    {y : K.space} (hy : (y : E) ∈ t) :
    Nonempty (
      {s : Finset (coveringVertex K p) //
        s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t} ≃
      {x : X // p x = y}) := by
  have hyv : (y : E) ∈ K.vertices :=
    K.down_closed ht (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty _)
  obtain ⟨e⟩ := covering_faces_over_equiv_vertex_fibre hp ht hy
  obtain ⟨f⟩ := covering_vertex_fibre_equiv_actual (p := p) hyv
  let g : {x : X // ((p x : K.space) : E) = (y : E)} ≃ {x : X // p x = y} := {
    toFun := fun x => ⟨x.val, Subtype.ext x.property⟩
    invFun := fun x => ⟨x.val, congrArg Subtype.val x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact ⟨e.trans (f.trans g)⟩

open Classical in
/-- The number of lifted copies of a face equals the genuine fibre
cardinality. Finite-sheeted applications separately retain fibre finiteness. -/
theorem covering_faces_over_card_eq_actual_fibre [FiniteDimensional ℝ E]
    (hp : IsCoveringMap p) {t : Finset E} (ht : t ∈ K.faces)
    {y : K.space} (hy : (y : E) ∈ t) :
    Nat.card {s : Finset (coveringVertex K p) //
      s ∈ (coveringPrecomplex K p).faces ∧ s.image coveringVertex.base = t} =
      Nat.card {x : X // p x = y} := by
  obtain ⟨e⟩ := covering_faces_over_equiv_actual_fibre hp ht hy
  exact Nat.card_congr e

end MCWDClassification
