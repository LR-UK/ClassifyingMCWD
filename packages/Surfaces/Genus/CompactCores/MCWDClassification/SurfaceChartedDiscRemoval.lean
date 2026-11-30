module
public import MCWDClassification.ClosedDiscCollars
public import MCWDClassification.IsolatedHoleRemoval
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Transport the already checked planar punctured-collar construction
through one actual open surface chart containing the entire disk. -/
theorem exists_collar_of_closedDisc_in_open_chart
    {X : Type*} [TopologicalSpace X]
    (A : Set X) (e : OpenPartialHomeomorph X ℂ)
    (hAs : A ⊆ e.source) (hdisc : IsClosedTopologicalDisc (e '' A))
    (W : Set X) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ N : Set X, IsOpen N ∧ A ⊆ N ∧ N ⊆ W ∧ IsPreconnected (N \ A) := by
  let Wc := e.target ∩ e.symm ⁻¹' W
  have hWc : IsOpen Wc := e.isOpen_inter_preimage_symm hW
  have hAcW : e '' A ⊆ Wc := by
    rintro z ⟨a,ha,rfl⟩
    refine ⟨e.map_source (hAs ha),?_⟩
    change e.symm (e a) ∈ W
    rw [e.left_inv (hAs ha)]
    exact hAW ha
  obtain ⟨N,hN,hAN,hNW,hNc⟩ := hdisc.exists_collar hWc hAcW
  let V := e.source ∩ e ⁻¹' N
  have hV : IsOpen V := e.isOpen_inter_preimage hN
  have hAV : A ⊆ V := fun a ha => ⟨hAs ha,hAN ⟨a,ha,rfl⟩⟩
  have hVW : V ⊆ W := by
    intro a ha
    have hw := (hNW ha.2).2
    change e.symm (e a) ∈ W at hw
    rwa [e.left_inv ha.1] at hw
  have heq : V \ A = e.symm '' (N \ e '' A) := by
    ext a
    constructor
    · rintro ⟨⟨has,haN⟩,haA⟩
      refine ⟨e a,⟨haN,?_⟩,e.left_inv has⟩
      rintro ⟨b,hb,hbe⟩
      exact haA (e.injOn (hAs hb) has hbe ▸ hb)
    · rintro ⟨z,⟨hzN,hzA⟩,rfl⟩
      have hzt : z ∈ e.target := (hNW hzN).1
      refine ⟨⟨e.map_target hzt,?_⟩,?_⟩
      · change e (e.symm z) ∈ N
        rwa [e.right_inv hzt]
      · intro ha
        exact hzA ⟨e.symm z,ha,e.right_inv hzt⟩
  refine ⟨V,hV,hAV,hVW,?_⟩
  rw [heq]
  exact hNc.image e.symm
    (e.continuousOn_symm.mono (fun z hz => (hNW hz.1).1))

/-- The existing isolated-hole deletion theorem applies to finitely
many disjoint closed disks on a surface once each lies in one open
complex chart. The collars are constructed in those charts. -/
theorem isPreconnected_sdiff_finite_charted_closedDiscs
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (S : Set X) (hS : IsOpen S) (hSc : IsPreconnected S)
    (A : I → Set X) (hA : ∀ i, IsClosed (A i))
    (hchart : ∀ i, ∃ e : OpenPartialHomeomorph X ℂ,
      A i ⊆ e.source ∧ IsClosedTopologicalDisc (e '' A i))
    (hAS : ∀ i, A i ⊆ S)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) :
    IsOpen (S \ ⋃ i, A i) ∧ IsPreconnected (S \ ⋃ i, A i) := by
  classical
  have hO : IsOpen (S \ ⋃ i, A i) := hS.sdiff (isClosed_iUnion_of_finite hA)
  have hcollar (i : I) : ∃ N : Set X, IsOpen N ∧ A i ⊆ N ∧
      N \ A i ⊆ S \ ⋃ j, A j ∧ IsPreconnected (N \ A i) := by
    let B := ⋃ j : I, ⋃ (_ : j ≠ i), A j
    have hB : IsClosed B := isClosed_iUnion_of_finite
      (fun j => isClosed_iUnion_of_finite (fun _ => hA j))
    let W := S \ B
    have hW : IsOpen W := hS.sdiff hB
    have hAiW : A i ⊆ W := by
      intro z hz
      refine ⟨hAS i hz,?_⟩
      intro hzB
      obtain ⟨j,hji,hzj⟩ := mem_iUnion₂.mp hzB
      exact Set.disjoint_left.mp (hdis hji.symm) hz hzj
    obtain ⟨e,hAe,hdisc⟩ := hchart i
    obtain ⟨N,hN,hiN,hNW,hNc⟩ :=
      exists_collar_of_closedDisc_in_open_chart (A i) e hAe hdisc W hW hAiW
    refine ⟨N,hN,hiN,?_,hNc⟩
    rintro z ⟨hzN,hzi⟩
    refine ⟨(hNW hzN).1,?_⟩
    intro hzH
    obtain ⟨j,hzj⟩ := mem_iUnion.mp hzH
    by_cases hji : j = i
    · exact hzi (hji ▸ hzj)
    · exact (hNW hzN).2 (mem_iUnion₂.mpr ⟨j,hji,hzj⟩)
  choose N hN hAN hNU hNc using hcollar
  exact ⟨hO,isPreconnected_sdiff_isolated_holes S A N hSc hO hAS hAN hN hNU hNc
    (fun i j hij => hdis hij)⟩

end MCWDClassification
#print axioms MCWDClassification.exists_collar_of_closedDisc_in_open_chart
#print axioms MCWDClassification.isPreconnected_sdiff_finite_charted_closedDiscs
