module
public import MCWDClassification.ReadableFoliationEquivalences

@[expose] public section
noncomputable section
open Set Function TopologicalSpace
namespace MCWDClassificationPalomar

/-- Direct f-images of ambient leaves are exactly the original intrinsic
leaf-image condition. The target point is f(a), with its domain membership
proved internally from the image of the point a itself. -/
theorem ambient_leaf_image_condition_iff_intrinsic
    (f : ℂ → ℂ) (U : Set ℂ)
    (D : (n : ℕ) → SingularFoliation (forwardDomain f U n)) :
    (∀ n a, f '' (D n).leafSet a ⊆ (D (n+1)).leafSet (f a)) ↔
      ∀ n (a : forwardDomain f U n),
        ∃ b : forwardDomain f U (n+1), (b : ℂ) = f a ∧
          (fun x : forwardDomain f U n => f x) '' (D n).leaf a ⊆
            Subtype.val '' (D (n+1)).leaf b := by
  constructor
  · intro h n a
    have ha : (a : ℂ) ∈ (D n).leafSet a :=
      ⟨a.property,a.property,(D n).point_mem a⟩
    have hf := h n (a : ℂ) (mem_image_of_mem f ha)
    obtain ⟨hfa,_,_⟩ := hf
    refine ⟨⟨f a,hfa⟩,rfl,?_⟩
    rintro z ⟨x,hx,rfl⟩
    have hfx := h n (a : ℂ)
      (mem_image_of_mem f (show (x : ℂ) ∈ (D n).leafSet a from
        ⟨a.property,x.property,hx⟩))
    obtain ⟨_,hfx,hmem⟩ := hfx
    exact ⟨⟨f x,hfx⟩,hmem,rfl⟩
  · intro h n a z hz
    obtain ⟨x,⟨ha,hx,hmem⟩,rfl⟩ := hz
    obtain ⟨b,hb,hsub⟩ := h n ⟨a,ha⟩
    obtain ⟨c,hc,he⟩ := hsub ⟨⟨x,hx⟩,hmem,rfl⟩
    change (b : ℂ) = f a at hb
    change (c : ℂ) = f x at he
    rw [← hb,← he]
    exact ⟨b.property,c.property,hc⟩

/-- The readable single-family formulation keeps exactly the intrinsic
family and leaf-image assertions, with D 0 equal to the given foliation. -/
theorem planeDynamicalFoliation_iff_intrinsic_family
    (f : ℂ → ℂ) (U : Set ℂ) (C : SingularFoliation U) :
    planeDynamicalFoliation f U C ↔
      ∃ D : (n : ℕ) → SingularFoliation (forwardDomain f U n),
        D 0 = C ∧ ∀ n (a : forwardDomain f U n),
          ∃ b : forwardDomain f U (n+1), (b : ℂ) = f a ∧
            (fun x : forwardDomain f U n => f x) '' (D n).leaf a ⊆
              Subtype.val '' (D (n+1)).leaf b := by
  constructor
  · rintro ⟨D,h0,hs⟩
    exact ⟨D,h0,(ambient_leaf_image_condition_iff_intrinsic f U D).mp hs⟩
  · rintro ⟨D,h0,hs⟩
    exact ⟨D,h0,(ambient_leaf_image_condition_iff_intrinsic f U D).mpr hs⟩

#print axioms ambient_leaf_image_condition_iff_intrinsic
#print axioms planeDynamicalFoliation_iff_intrinsic_family
end MCWDClassificationPalomar
