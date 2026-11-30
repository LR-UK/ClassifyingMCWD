module
public import MCWDClassification.ComponentFrontierExactGerm
public import Mathlib.Analysis.Complex.Convex
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- A genuine connected target plaque maps by the SAME inverse branch
into the marked source component once it touches that component. Boundary
closure supplies the actual touching witness; no inward-preimage placement
is assumed. The next occupied-chart application DERIVES plaque connectivity. -/
theorem inverse_connected_target_plaque_maps_to_marked_component
    {X V O : Set ℂ} {x p : ℂ} (q : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ q.source) (hclosure : p ∈ closure (connectedComponentIn X x))
    (hO : IsOpen O) (hyO : q p ∈ O) (hOT : O ⊆ q.target)
    (hconn : IsPreconnected (O ∩ V))
    (hmap : MapsTo q (connectedComponentIn X x) V)
    (hinverse : MapsTo q.symm (O ∩ V) X) :
    MapsTo q.symm (O ∩ V) (connectedComponentIn X x) := by
  let D := connectedComponentIn X x
  let W := q.source ∩ q ⁻¹' O
  have hW : IsOpen W := q.isOpen_inter_preimage hO
  have hpW : p ∈ W := ⟨hp,hyO⟩
  obtain ⟨p',hp'W,hp'D⟩ := mem_closure_iff.mp hclosure W hW hpW
  have hp'T : q p' ∈ O ∩ V := ⟨hp'W.2,hmap hp'D⟩
  have himage : IsPreconnected (q.symm '' (O ∩ V)) :=
    hconn.image q.symm (q.symm.continuousOn.mono (inter_subset_left.trans hOT))
  have hp'image : p' ∈ q.symm '' (O ∩ V) :=
    ⟨q p',hp'T,q.left_inv hp'W.1⟩
  have himX : q.symm '' (O ∩ V) ⊆ X := mapsTo_iff_image_subset.mp hinverse
  have hsub := himage.subset_connectedComponentIn hp'image himX
  have heq : connectedComponentIn X p' = D := (connectedComponentIn_eq hp'D).symm
  intro w hw
  have hh := hsub (mem_image_of_mem q.symm hw)
  rw [heq] at hh
  exact hh
end MCWDClassification
