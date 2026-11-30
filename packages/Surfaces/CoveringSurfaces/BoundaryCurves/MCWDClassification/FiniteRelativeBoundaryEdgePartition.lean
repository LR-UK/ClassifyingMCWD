module
public import MCWDClassification.ConnectedEdgeFrontierIncidence
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Select actual finite open edges of a relative boundary once the derived
whole-edge incidence is known. All original vertices are retained explicitly;
no claim of zero-length rounding or disjoint Jordan closure is made. -/
theorem finite_relative_boundary_edge_partition
    {S X : Set ℂ} (V : Finset S) (F : Finset (Set S))
    (hXS : X ⊆ S) (hcover : (⋃ A ∈ F,A) = univ)
    (hinc : ∀ A ∈ F,
      ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X ∨
      Disjoint ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) X) :
    ∃ G : Finset (Set S),G ⊆ F ∧
      X \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
        ⋃ A ∈ G,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ∧
      ∀ A ∈ G,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X := by
  classical
  let G := F.filter (fun A => ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X)
  have hG : ∀ A ∈ G,((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X :=
    fun _ h => (Finset.mem_filter.mp h).2
  refine ⟨G,Finset.filter_subset _ _,?_,hG⟩
  ext x
  constructor
  · rintro ⟨hx,hxV⟩
    let y : S := ⟨x,hXS hx⟩
    have hyV : y ∉ (V : Set S) := fun h => hxV ⟨y,h,rfl⟩
    have hycover : y ∈ ⋃ A ∈ F,A := hcover.symm ▸ mem_univ y
    obtain ⟨A,hAF,hyA⟩ := mem_iUnion₂.mp hycover
    have hxA : x ∈ (Subtype.val : S → ℂ) '' (A \ (V : Set S)) := ⟨y,⟨hyA,hyV⟩,rfl⟩
    have hsub : ((Subtype.val : S → ℂ) '' (A \ (V : Set S))) ⊆ X := by
      rcases hinc A hAF with h | h
      · exact h
      · exact False.elim (disjoint_left.mp h hxA hx)
    exact mem_iUnion₂.mpr ⟨A,Finset.mem_filter.mpr ⟨hAF,hsub⟩,hxA⟩
  · intro hx
    obtain ⟨A,hAG,hxA⟩ := mem_iUnion₂.mp hx
    refine ⟨hG A hAG hxA,?_⟩
    obtain ⟨y,hy,hyx⟩ := hxA
    rintro ⟨w,hw,hwx⟩
    have hwy : w = y := Subtype.ext (hwx.trans hyx.symm)
    exact hy.2 (hwy ▸ hw)
end MCWDClassification
