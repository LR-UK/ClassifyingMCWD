module
public import MCWDClassification.ConnectedLeafPartitions
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Path-connected leaf partitions
Source: source/MCWD.pdf, Sections 2 and 4. The local-to-global leaf-equality
argument is expressed with local path components and no analytic potentials.
-/
@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Path-connected partition data, without an analytic local-model assumption. -/
structure PathConnectedLeafPartition (M : Type*) [TopologicalSpace M] where
  leaf : M → Set M
  point_mem : ∀ x, x ∈ leaf x
  path_connected : ∀ x, IsPathConnected (leaf x)
  leaf_eq : ∀ x y, y ∈ leaf x → leaf x = leaf y

/-- Forget path-connectedness while retaining the same underlying leaf partition. -/
def PathConnectedLeafPartition.toConnectedLeafPartition
    {M : Type*} [TopologicalSpace M] (C : PathConnectedLeafPartition M) :
    ConnectedLeafPartition M where
  leaf := C.leaf
  point_mem := C.point_mem
  connected := fun x => (C.path_connected x).isConnected
  leaf_eq := C.leaf_eq

/-- The globalisation step with the manuscript's local path-component convention.
Local plaque equality is an input; this lemma proves the global step. -/
theorem PathConnectedLeafPartition.leaf_eq_of_local_path_plaques
    {M : Type*} [TopologicalSpace M]
    (C D : PathConnectedLeafPartition M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (hlc : ∀ x, LocallyPathConnectedSpace (D.leaf x))
    (hlocal : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      pathComponentIn (C.leaf x ∩ V) x =
        pathComponentIn (D.leaf x ∩ V) x) :
    ∀ a, C.leaf a = D.leaf a := by
  intro a
  apply Subset.antisymm (hrefine a)
  let : LocallyPathConnectedSpace (D.leaf a) := hlc a
  let : PreconnectedSpace (D.leaf a) :=
    isPreconnected_iff_preconnectedSpace.mp (D.path_connected a).isConnected.isPreconnected
  have hconst : IsLocallyConstant (fun x : D.leaf a => C.leaf x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨V, hVo, hxV, hplaque⟩ := hlocal x.val
    let W : Set (D.leaf a) := Subtype.val ⁻¹' V
    have hW : W ∈ 𝓝 x := (hVo.preimage continuous_subtype_val).mem_nhds hxV
    filter_upwards [pathComponentIn_mem_nhds hW] with y hy
    have hyD : y.val ∈ pathComponentIn (D.leaf x.val ∩ V) x.val := by
      obtain ⟨γ, hγ⟩ := hy
      refine ⟨γ.map continuous_subtype_val, ?_⟩
      intro t
      refine ⟨?_, hγ t⟩
      rw [← D.leaf_eq a x.val x.property]
      exact (γ t).property
    rw [← hplaque] at hyD
    have hyC : y.val ∈ C.leaf x.val := (pathComponentIn_subset hyD).1
    exact (C.leaf_eq x.val y.val hyC).symm
  intro b hb
  have heq : C.leaf a = C.leaf b :=
    hconst.apply_eq_of_isPreconnected isPreconnected_univ
      (x := (⟨a, D.point_mem a⟩ : D.leaf a))
      (y := (⟨b, hb⟩ : D.leaf a)) (mem_univ _) (mem_univ _)
  rw [heq]
  exact C.point_mem b

/-- Equality follows by continuing local plaques along each path in a leaf.
No local connectedness of the ambient subspace topology of a whole leaf is used. -/
theorem PathConnectedLeafPartition.leaf_eq_of_local_path_plaques_along_paths
    {M : Type*} [TopologicalSpace M]
    (C D : PathConnectedLeafPartition M)
    (hrefine : ∀ x, C.leaf x ⊆ D.leaf x)
    (hlocal : ∀ x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      pathComponentIn (C.leaf x ∩ V) x =
        pathComponentIn (D.leaf x ∩ V) x) :
    ∀ a, C.leaf a = D.leaf a := by
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  intro a
  apply Subset.antisymm (hrefine a)
  intro b hb
  obtain ⟨γ, hγ⟩ := (D.path_connected a).joinedIn a (D.point_mem a) b hb
  have hconst : IsLocallyConstant (fun t : unitInterval => C.leaf (γ t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨V, hVo, htV, hplaque⟩ := hlocal (γ t)
    have hW : γ ⁻¹' V ∈ 𝓝 t := (hVo.preimage γ.continuous).mem_nhds htV
    filter_upwards [pathComponentIn_mem_nhds hW] with s hs
    have hsD : γ s ∈ pathComponentIn (D.leaf (γ t) ∩ V) (γ t) := by
      obtain ⟨δ, hδ⟩ := hs
      refine ⟨δ.map γ.continuous, ?_⟩
      intro r
      refine ⟨?_, hδ r⟩
      rw [← D.leaf_eq a (γ t) (hγ t)]
      exact hγ (δ r)
    rw [← hplaque] at hsD
    exact (C.leaf_eq (γ t) (γ s) (pathComponentIn_subset hsD).1).symm
  have heq : C.leaf a = C.leaf b := by
    have := hconst.apply_eq_of_isPreconnected isPreconnected_univ
      (x := (0 : unitInterval)) (y := (1 : unitInterval)) (mem_univ _) (mem_univ _)
    simpa only [γ.source, γ.target] using this
  rw [heq]
  exact C.point_mem b


end MCWDClassification
