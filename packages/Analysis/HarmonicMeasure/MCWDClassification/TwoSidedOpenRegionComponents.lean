module
public import MCWDClassification.TwoSidedOpenSubspace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A separating regular curve has the same two sides inside any connected
open region containing the entire curve. In particular, two points on the
same ambient side stay connected after restriction to that open region.
This is the local-to-global step used in induction over a finite disjoint
family; no planar embedding or finite-family assertion is assumed. -/
theorem connectedComponentIn_open_sdiff_of_same_curve_side
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hgenus : SurfaceGenusZero X) {C S : Set X} (hJ : TauCeti.IsJordanCurve C)
    (hplaque : ∀ a ∈ C, ∀ V : Set X, IsOpen V → a ∈ V →
      ∃ P : TwoSidedCurvePlaque C a, P.neighborhood ⊆ V)
    (hS : IsOpen S) (hcS : IsConnected S) (hCS : C ⊆ S)
    {p q : X} (hp : p ∈ S \ C) (hq : q ∈ S \ C)
    (hqp : q ∈ connectedComponentIn Cᶜ p) :
    q ∈ connectedComponentIn (S \ C) p := by
  have hfull : ∀ a ∈ C, Nonempty (TwoSidedCurvePlaque C a) := by
    intro a ha
    obtain ⟨P, _⟩ := hplaque a ha univ isOpen_univ (mem_univ a)
    exact ⟨P⟩
  have hnc := hgenus C hJ
  obtain ⟨r₀, hr₀C, hr₀p⟩ : ∃ r ∈ Cᶜ, r ∉ connectedComponentIn Cᶜ p := by
    by_contra hn
    push Not at hn
    have heq : Cᶜ = connectedComponentIn Cᶜ p :=
      Subset.antisymm (fun r hr => hn r hr) (connectedComponentIn_subset _ _)
    exact hnc (heq.symm ▸ isPreconnected_connectedComponentIn)
  obtain ⟨a, ha⟩ := hJ.isConnected.nonempty
  have haR : a ∈ closure (connectedComponentIn Cᶜ r₀) := by
    apply frontier_subset_closure
    rw [frontier_component_eq_of_two_sided_plaques hJ.isClosed hJ.isConnected hfull hr₀C]
    exact ha
  obtain ⟨r, hrS, hrR⟩ := mem_closure_iff.mp haR S hS (hCS ha)
  have hrC : r ∉ C := connectedComponentIn_subset Cᶜ r₀ hrR
  have hrp : r ∉ connectedComponentIn Cᶜ p := by
    intro hrP
    have he := (connectedComponentIn_eq hrR).trans (connectedComponentIn_eq hrP).symm
    exact hr₀p (he ▸ mem_connectedComponentIn hr₀C)
  let C' : Set S := Subtype.val ⁻¹' C
  let pS : S := ⟨p, hp.1⟩
  let qS : S := ⟨q, hq.1⟩
  let rS : S := ⟨r, hrS⟩
  let : LocallyConnectedSpace S := hS.locallyConnectedSpace
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hcS.isPreconnected
  have hCclosed : IsClosed C' := hJ.isClosed.preimage continuous_subtype_val
  have hCconn : IsConnected C' := isConnected_subtype_preimage_of_subset hJ.isConnected hCS
  have hP' : ∀ b ∈ C', Nonempty (TwoSidedCurvePlaque C' b) := by
    intro b hb
    obtain ⟨P, hPS⟩ := hplaque b hb S hS b.property
    exact ⟨P.on_open_subspace hS b.property hPS⟩
  have hp' : pS ∉ C' := hp.2
  have hq' : qS ∉ C' := hq.2
  have hr' : rS ∉ C' := hrC
  have heqlocal : connectedComponentIn C'ᶜ pS = connectedComponentIn C'ᶜ qS := by
    rcases at_most_two_components_of_two_sided_plaques hCclosed hCconn hP'
      pS qS rS hp' hq' hr' with he | he | he
    · exact he
    · have hrmem : rS ∈ connectedComponentIn C'ᶜ pS := he.symm ▸ mem_connectedComponentIn hr'
      exact False.elim (hrp (subtype_component_compl_maps_into_ambient C S pS hp.2
        ⟨rS, hrmem, rfl⟩))
    · have hrmem : rS ∈ connectedComponentIn C'ᶜ qS := he.symm ▸ mem_connectedComponentIn hr'
      have hrq := subtype_component_compl_maps_into_ambient C S qS hq.2 ⟨rS, hrmem, rfl⟩
      have heqglobal : connectedComponentIn Cᶜ q = connectedComponentIn Cᶜ p :=
        (connectedComponentIn_eq hqp).symm
      exact False.elim (hrp (heqglobal ▸ hrq))
  have hc : IsPreconnected (Subtype.val '' connectedComponentIn C'ᶜ pS) :=
    isPreconnected_connectedComponentIn.image (Subtype.val : S → X)
      continuous_subtype_val.continuousOn
  have hpimage : p ∈ Subtype.val '' connectedComponentIn C'ᶜ pS :=
    ⟨pS, mem_connectedComponentIn hp', rfl⟩
  have hsub : Subtype.val '' connectedComponentIn C'ᶜ pS ⊆ S \ C := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y.property, connectedComponentIn_subset C'ᶜ pS hy⟩
  apply hc.subset_connectedComponentIn hpimage hsub
  exact ⟨qS, heqlocal.symm ▸ mem_connectedComponentIn hq', rfl⟩

end MCWDClassification
