module
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Connected leaf partitions and local-to-global leaf equality

The purely topological part of the foliation uniqueness argument.
Source: source/MCWD.pdf, Section 4. This extracts the existing proof without
requiring complex charts or harmonic local potentials.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The connected partition data used by the existing globalisation proof.
No analytic local models or surface charts enter this interface. -/
structure ConnectedLeafPartition (M : Type*) [TopologicalSpace M] where
  leaf : M → Set M
  point_mem : ∀ x, x ∈ leaf x
  connected : ∀ x, IsConnected (leaf x)
  leaf_eq : ∀ x y, y ∈ leaf x → leaf x = leaf y

/-- Local plaque equality globalises to equality of connected leaves.
The target leaves must be locally connected in their subspace topology. -/
theorem ConnectedLeafPartition.leaf_eq_of_local_plaques
    {M : Type*} [TopologicalSpace M]
    (C D : ConnectedLeafPartition M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (hlc : ∀ x, LocallyConnectedSpace (D.leaf x))
    (hlocal : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      connectedComponentIn (C.leaf x ∩ V) x =
        connectedComponentIn (D.leaf x ∩ V) x) :
    ∀ a, C.leaf a = D.leaf a  := by
  intro a
  apply Subset.antisymm (hrefine a)
  let : LocallyConnectedSpace (D.leaf a) := hlc a
  let : PreconnectedSpace (D.leaf a) :=
    isPreconnected_iff_preconnectedSpace.mp (D.connected a).isPreconnected
  have hconst : IsLocallyConstant (fun x : D.leaf a => C.leaf x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨V, hVo, hxV, hplaque⟩ := hlocal x.val
    let W : Set (D.leaf a) := Subtype.val ⁻¹' V
    have hxW : x ∈ W := hxV
    have hW : W ∈ 𝓝 x := (hVo.preimage continuous_subtype_val).mem_nhds hxW
    filter_upwards [connectedComponentIn_mem_nhds hW] with y hy
    have himage := continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn hxW hy
    have hyD : y.val ∈ connectedComponentIn (D.leaf x.val ∩ V) x.val := by
      apply connectedComponentIn_mono x.val (F := Subtype.val '' W) _ himage
      rintro b ⟨t, ht, rfl⟩
      refine ⟨?_, ht⟩
      rw [← D.leaf_eq a x.val x.property]
      exact t.property
    rw [← hplaque] at hyD
    have hyC : y.val ∈ C.leaf x.val := (connectedComponentIn_subset _ _ hyD).1
    exact (C.leaf_eq x.val y.val hyC).symm
  intro b hb
  have heq : C.leaf a = C.leaf b :=
    hconst.apply_eq_of_isPreconnected isPreconnected_univ
      (x := (⟨a, D.point_mem a⟩ : D.leaf a))
      (y := (⟨b, hb⟩ : D.leaf a)) (mem_univ _) (mem_univ _)
  rw [heq]
  exact C.point_mem b


end MCWDClassification
