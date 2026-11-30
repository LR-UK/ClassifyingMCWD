module
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Constructions.SumProd
@[expose] public section
open Set Function
namespace MCWDClassification

/-- An open subset of a product with connected nonempty vertical sections
and connected base is connected. This is the existing quotient-map
connected-fibre theorem applied to the open coordinate projection. -/
theorem isConnected_open_product_of_connected_sections
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace X]
    {S : Set (X × Y)} (hS : IsOpen S)
    (hfib : ∀ x : X,IsConnected {y : Y | (x,y) ∈ S}) : IsConnected S := by
  let q : S → X := fun z => z.val.1
  have hqc : Continuous q := continuous_fst.comp continuous_subtype_val
  have hqo : IsOpenMap q := isOpenMap_fst.comp hS.isOpenEmbedding_subtypeVal.isOpenMap
  have hqs : Surjective q := by
    intro x
    obtain ⟨y,hy⟩ := (hfib x).nonempty
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  have hfib' (x : X) : IsConnected (q ⁻¹' {x}) := by
    let T := {y : Y | (x,y) ∈ S}
    let : ConnectedSpace T := isConnected_iff_connectedSpace.mp (hfib x)
    let g : T → S := fun y => ⟨(x,y.val),y.property⟩
    have hgc : Continuous g := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    have hgr : range g = q ⁻¹' {x} := by
      ext z
      constructor
      · rintro ⟨y,rfl⟩
        rfl
      · intro hz
        have hz' : z.val.1 = x := hz
        refine ⟨⟨z.val.2,?_⟩,?_⟩
        · change (x,z.val.2) ∈ S
          simpa only [←hz',Prod.mk.eta] using z.property
        · apply Subtype.ext
          exact Prod.ext hz'.symm rfl
    rw [←hgr]
    exact isConnected_range hgc
  have hq := hqo.isQuotientMap hqc hqs
  have htot := hq.isCoinducing.isConnected_preimage_of_isClosed hfib' isClosed_univ
    (isConnected_univ : IsConnected (univ : Set X))
  have him := htot.image (Subtype.val : S → X × Y) continuous_subtype_val.continuousOn
  simpa only [preimage_univ,image_univ,Subtype.range_coe_subtype,ofPred_mem_eq] using him
end MCWDClassification
