module
public import MCWDClassification.BolschRadialCutComponents
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace MCWDClassification

/-- A local occupied half-plane determines the germ of the closure of the
ACTUAL approaching component. A small convex target half-ball lifts to a
preconnected set meeting that component. No component-exhaustion or
one-sided closure conclusion is assumed. -/
theorem component_closure_germ_of_local_open_halfplane
    {F : Set ℂ} (a : ℂ) (e : OpenPartialHomeomorph ℂ ℂ) {p : ℂ}
    (hp : p ∈ e.source)
    (hside : ∀ w ∈ e.source, w ∈ F ↔ (e w).re < 0)
    (hpC : p ∈ closure (connectedComponentIn F a)) :
    ∀ᶠ w in 𝓝 p,
      w ∈ closure (connectedComponentIn F a) ↔ w ∈ closure F := by
  let C := connectedComponentIn F a
  obtain ⟨r,hr,hrT⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  let H := ball (e p) r ∩ {w : ℂ | w.re < 0}
  let V := e.source ∩ e ⁻¹' ball (e p) r
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hpV : p ∈ V := ⟨hp,mem_ball_self hr⟩
  have hHT : H ⊆ e.target := fun w hw => hrT hw.1
  have hL : IsPreconnected (e.symm '' H) :=
    (((convex_ball (e p) r).inter (convex_halfSpace_re_lt 0)).isPreconnected).image
      e.symm (e.symm.continuousOn.mono hHT)
  have heq : e.symm '' H = V ∩ F := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hvT := hHT hv
      refine ⟨⟨e.map_target hvT,?_⟩,?_⟩
      · change e (e.symm v) ∈ ball (e p) r
        rw [e.right_inv hvT]; exact hv.1
      · apply (hside _ (e.map_target hvT)).mpr
        rw [e.right_inv hvT]; exact hv.2
    · rintro ⟨hwV,hwF⟩
      exact ⟨e w,⟨hwV.2,(hside w hwV.1).mp hwF⟩,e.left_inv hwV.1⟩
  obtain ⟨x,hxV,hxC⟩ := mem_closure_iff_nhds.mp hpC V (hV.mem_nhds hpV)
  have hxL : x ∈ e.symm '' H := heq.symm ▸ ⟨hxV,connectedComponentIn_subset F a hxC⟩
  have hLC : e.symm '' H ⊆ C := by
    have hLF : e.symm '' H ⊆ F := heq ▸ inter_subset_right
    have hinto := hL.subset_connectedComponentIn hxL hLF
    change e.symm '' H ⊆ connectedComponentIn F a
    rw [connectedComponentIn_eq hxC]
    exact hinto
  filter_upwards [hV.mem_nhds hpV] with w hwV
  refine ⟨fun h => closure_mono (connectedComponentIn_subset F a) h,fun h => ?_⟩
  apply closure_mono hLC
  rw [heq]
  exact hV.inter_closure ⟨hwV,h⟩

end MCWDClassification
