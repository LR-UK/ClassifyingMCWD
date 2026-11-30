module
public import MCWDClassification.CircleArcCCWComponents
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The ACTUAL determinant-defined gap on the unit circle is exactly one
of Mathlib's two complementary open circle paths. Orientation is derived
from the geometric gap, with no tangent ordering assumption. -/
theorem circle_arcCCW_eq_one_open_circle_path {x y : Circle} (hne : x ≠ y) :
    let u := Complex.orthonormalBasisOneI.repr (x : ℂ)
    let w := Complex.orthonormalBasisOneI.repr (y : ℂ)
    let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW u w}
    Q = Circle.path x y '' Ioo (0 : unitInterval) 1 ∨
      Q = Circle.path y x '' Ioo (0 : unitInterval) 1 := by
  let u := Complex.orthonormalBasisOneI.repr (x : ℂ)
  let w := Complex.orthonormalBasisOneI.repr (y : ℂ)
  have hdir (z : Circle) : Plane.IsDirection (Complex.orthonormalBasisOneI.repr (z : ℂ)) := by
    change ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = 1
    rw [LinearIsometryEquiv.norm_map,z.norm_coe]
  have hd : u ≠ w := fun h => hne (Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h))
  let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW u w}
  let R := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW w u}
  obtain ⟨hQo,hQc⟩ := circle_arcCCW_isOpen_isConnected (hdir x) (hdir y) hd
  obtain ⟨hRo,_⟩ := circle_arcCCW_isOpen_isConnected (hdir y) (hdir x) hd.symm
  have hp : Plane.IsSectorPair ({u,w} : Set Plane) u w := by
    refine ⟨by simp,by simp,hd,?_⟩
    intro z hz
    rcases (show z = u ∨ z = w by simpa only [mem_insert_iff,mem_singleton_iff] using hz) with rfl | rfl
    · exact Plane.left_notMem_arcCCW u w
    · exact Plane.right_notMem_arcCCW u w
  have hp' : Plane.IsSectorPair ({u,w} : Set Plane) w u := by
    refine ⟨by simp,by simp,hd.symm,?_⟩
    intro z hz
    rcases (show z = u ∨ z = w by simpa only [mem_insert_iff,mem_singleton_iff] using hz) with rfl | rfl
    · exact Plane.right_notMem_arcCCW w u
    · exact Plane.left_notMem_arcCCW w u
  have hdirs : ∀ z ∈ ({u,w} : Set Plane),Plane.IsDirection z := by
    intro z hz
    rcases (show z = u ∨ z = w by simpa only [mem_insert_iff,mem_singleton_iff] using hz) with rfl | rfl
    · exact hdir x
    · exact hdir y
  have hQR : Disjoint Q R := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (Plane.arcCCW_disjoint_of_isSectorPair hdirs hp hp' (Or.inl hd)) hz hz'
  have hcover : Q ∪ R = ({x,y} : Set Circle)ᶜ := by
    ext z
    constructor
    · intro hz
      change z ∉ ({x,y} : Set Circle)
      intro hxy
      rcases (show z=x ∨ z=y by simpa only [mem_insert_iff,mem_singleton_iff] using hxy) with rfl | rfl
      · exact hz.elim (Plane.left_notMem_arcCCW u w) (Plane.right_notMem_arcCCW w u)
      · exact hz.elim (Plane.right_notMem_arcCCW u w) (Plane.left_notMem_arcCCW w u)
    · intro hz
      have hzx : z ≠ x := fun h => hz (by simp [h])
      have hzy : z ≠ y := fun h => hz (by simp [h])
      by_cases hq : z ∈ Q
      · exact Or.inl hq
      · right
        exact Plane.mem_arcCCW_rev_of_notMem (hdir x) (hdir y) hd (hdir z)
          (fun h => hzx (Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)))
          (fun h => hzy (Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h))) hq
  obtain ⟨hAo,hAc,_,hBo,hBc,_,hAB,hABunion⟩ := circle_path_two_open_arc_components hne
  exact two_connected_open_partitions_match hAo hBo hAc hBc hAB hQo hRo hQc hQR
    (hcover.trans hABunion.symm)
end MCWDClassification
