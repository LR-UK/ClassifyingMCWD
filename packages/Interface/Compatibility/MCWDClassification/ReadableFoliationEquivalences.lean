module
public import DefinitionSections.Section01

@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Topology Manifold
namespace MCWDClassificationPalomar

/-- The plane-facing leaf is precisely the original intrinsic leaf
included into the complex plane. -/
theorem SingularFoliation.leafSet_coe {U : Set ℂ} (C : SingularFoliation U) (x : U) :
    C.leafSet x = Subtype.val '' C.leaf x := by
  ext w
  constructor
  · rintro ⟨hx,hw,h⟩
    exact ⟨⟨w,hw⟩,h,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨x.property,y.property,hy⟩

/-- The ambient extension has no leaves outside the original domain. -/
theorem SingularFoliation.leafSet_eq_empty_of_not_mem {U : Set ℂ}
    (C : SingularFoliation U) {x : ℂ} (hx : x ∉ U) : C.leafSet x = ∅ := by
  ext y
  constructor
  · rintro ⟨h,_,_⟩
    exact (hx h).elim
  · simp

/-- Ordinary f-images of plane-facing leaves agree with the original
subtype-image formula used in the proof library. -/
theorem SingularFoliation.image_leafSet {U : Set ℂ}
    (C : SingularFoliation U) (f : ℂ → ℂ) (x : U) :
    f '' C.leafSet x = (fun y : U => f y) '' C.leaf x := by
  rw [C.leafSet_coe x,image_image]

/-- Equality of the underlying leaves determines the whole bundled
foliation, because all other fields are properties. -/
theorem SingularFoliation.eq_of_leaf_eq {X : Type*} [TopologicalSpace X]
    (C D : SingularFoliation X) (h : ∀ x, C.leaf x = D.leaf x) : C = D := by
  cases C with
  | mk C hC hCp hCe hCm =>
    cases D with
    | mk D hD hDp hDe hDm =>
      have he : C = D := funext h
      cases he
      rfl

/-- The two-point public contracting condition agrees with the original
all-pairs-on-a-leaf condition. This removes only a redundant leaf basepoint. -/
theorem planeContractingFoliation_iff_intrinsic
    (f : ℂ → ℂ) (U : Set ℂ) (C : SingularFoliation U) :
    planeContractingFoliation f U C ↔
      ∀ a x y : U, x ∈ C.leaf a → y ∈ C.leaf a →
        Tendsto (fun n => orbitDistance f U n x y) atTop (𝓝 0) := by
  constructor
  · intro h a x y hx hy
    have hyx : y ∈ C.leaf x := by
      rw [← C.leaf_eq a x hx]
      exact hy
    exact h x x.property y ⟨x.property,y.property,hyx⟩
  · intro h z hz w hw
    obtain ⟨hz',hw,hmem⟩ := hw
    exact h ⟨z,hz'⟩ ⟨z,hz'⟩ ⟨w,hw⟩ (C.point_mem _) hmem

/-- Ambient leaf notation is unchanged by transporting the domain along
an equality; this keeps dependent domain casts inside the proof adapter. -/
theorem SingularFoliation.leafSet_cast {U V : Set ℂ} (h : U = V)
    (C : SingularFoliation U) (z : ℂ) :
    (h ▸ C : SingularFoliation V).leafSet z = C.leafSet z := by
  cases h
  rfl

/-- The public common-cutoff condition agrees with its intrinsic all-pairs
formulation. Both use the same cutoff for every leaf and every pair. -/
theorem planeEventuallyIsometricFoliation_iff_intrinsic
    (f : ℂ → ℂ) (U : Set ℂ) (C : SingularFoliation U) :
    planeEventuallyIsometricFoliation f U C ↔
      ∃ cutoff : ℕ, ∀ a x y : U, x ∈ C.leaf a → y ∈ C.leaf a →
        f^[cutoff] x ≠ f^[cutoff] y →
        ∃ c : ℝ, 0 < c ∧ ∀ n ≥ cutoff, orbitDistance f U n x y = c := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro a x y hx hy hs
    have hyx : y ∈ C.leaf x := by
      rw [← C.leaf_eq a x hx]
      exact hy
    exact h x x.property y ⟨x.property,y.property,hyx⟩ hs
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro z hz w hw hs
    obtain ⟨hz',hw,hmem⟩ := hw
    exact h ⟨z,hz'⟩ ⟨z,hz'⟩ ⟨w,hw⟩ (C.point_mem _) hmem hs

#print axioms SingularFoliation.leafSet_coe
#print axioms SingularFoliation.leafSet_eq_empty_of_not_mem
#print axioms SingularFoliation.image_leafSet
#print axioms SingularFoliation.eq_of_leaf_eq
#print axioms planeContractingFoliation_iff_intrinsic
#print axioms SingularFoliation.leafSet_cast
#print axioms planeEventuallyIsometricFoliation_iff_intrinsic
end MCWDClassificationPalomar
