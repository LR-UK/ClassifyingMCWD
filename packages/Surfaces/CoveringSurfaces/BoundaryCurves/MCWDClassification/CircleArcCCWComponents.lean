module
public import MCWDClassification.CirclePathOpenArcComponents
public import MCWDClassification.ArcCCWAngularJoins
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- A pair of nonempty connected open pieces of the same space is unique
up to exchange. Used to identify the actual determinant gap, not merely
find a path contained in it. -/
theorem two_connected_open_partitions_match {X : Type*} [TopologicalSpace X]
    {A B Q R : Set X} (hAo : IsOpen A) (hBo : IsOpen B)
    (hAc : IsConnected A) (hBc : IsConnected B) (hAB : Disjoint A B)
    (hQo : IsOpen Q) (hRo : IsOpen R) (hQc : IsConnected Q)
    (hQR : Disjoint Q R) (hunion : Q ∪ R = A ∪ B) : Q = A ∨ Q = B := by
  obtain ⟨x,hx⟩ := hQc.nonempty
  have hsub : Q ⊆ A ∪ B := fun z hz => hunion ▸ Or.inl hz
  rcases hsub hx with hxA | hxB
  · left
    apply Subset.antisymm
    · exact hQc.isPreconnected.subset_left_of_subset_union hAo hBo hAB hsub ⟨x,hx,hxA⟩
    · exact hAc.isPreconnected.subset_left_of_subset_union hQo hRo hQR
        (fun z hz => hunion.symm ▸ Or.inl hz) ⟨x,hxA,hx⟩
  · right
    apply Subset.antisymm
    · exact hQc.isPreconnected.subset_left_of_subset_union hBo hAo hAB.symm
        (fun z hz => (hsub hz).symm) ⟨x,hx,hxB⟩
    · exact hBc.isPreconnected.subset_left_of_subset_union hQo hRo hQR
        (fun z hz => hunion.symm ▸ Or.inr hz) ⟨x,hxB,hx⟩

/-- The unit-circle section of the genuine counterclockwise gap is
connected and open. The existing connected cone supplies connectedness
by radial normalization. -/
theorem circle_arcCCW_isOpen_isConnected {u w : Plane}
    (hu : Plane.IsDirection u) (hw : Plane.IsDirection w) (hne : u ≠ w) :
    IsOpen {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW u w} ∧
    IsConnected {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW u w} := by
  let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW u w}
  have hQo : IsOpen Q := isOpen_moving_arcCCW (fun _ : Circle => u)
    (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) (fun _ => w)
    continuous_const (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val) continuous_const
  let D := Plane.arcCCW u w ∩ ball (0 : Plane) 2
  have hDc : IsConnected D := Plane.isConnected_arcCCW_ball_of_ne hu hw hne (by norm_num)
  have hneD (z : D) : (z : Plane) ≠ 0 := by
    intro hz
    have hh := z.property.1
    rw [hz] at hh
    simp [Plane.arcCCW,Plane.det] at hh
  let f : D → Circle := fun z => ⟨Complex.orthonormalBasisOneI.repr.symm (Plane.dir z),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.orthonormalBasisOneI.repr.symm.norm_map,(Plane.isDirection_dir (hneD z)).norm]⟩
  have hfc : Continuous f := by
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      ((continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (hneD z))).smul continuous_subtype_val)
  have him : range f = Q := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm (Plane.dir v)) ∈ Plane.arcCCW u w
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (Plane.dir_mem_arcCCW_iff (hneD v)).mpr v.property.1
    · intro hz
      let v := Complex.orthonormalBasisOneI.repr (z : ℂ)
      have hv : Plane.IsDirection v := by
        change ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = 1
        rw [LinearIsometryEquiv.norm_map,z.norm_coe]
      have hvD : v ∈ D := ⟨hz,by simpa only [mem_ball,dist_zero_right,hv.norm] using (by norm_num : (1:ℝ)<2)⟩
      refine ⟨⟨v,hvD⟩,?_⟩
      apply Subtype.ext
      change Complex.orthonormalBasisOneI.repr.symm (Plane.dir v) = (z : ℂ)
      rw [Plane.dir,hv.norm,inv_one,one_smul]
      exact Complex.orthonormalBasisOneI.repr.symm_apply_apply _
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp hDc
  refine ⟨hQo,?_⟩
  change IsConnected Q
  rw [← him]
  exact isConnected_range hfc
end MCWDClassification

