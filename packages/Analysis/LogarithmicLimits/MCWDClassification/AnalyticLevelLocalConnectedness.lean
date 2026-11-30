module
public import MCWDClassification.PowerLevelConnectedness
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section
open Set Filter Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Connected intersections with arbitrarily small ambient open sets give
local connectedness of the subset with its induced topology. -/
theorem locallyConnectedSpace_of_connected_intersections
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (hlocal : ∀ a ∈ S, ∀ U : Set X, IsOpen U → a ∈ U →
      ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsConnected (S ∩ V)) :
    LocallyConnectedSpace S := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro a N hN
  obtain ⟨W, hWN, hWo, haW⟩ := mem_nhds_iff.mp hN
  obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hWo
  obtain ⟨V, hVo, haV, hVU, hconn⟩ := hlocal a.val a.property U hUo haW
  refine ⟨Subtype.val ⁻¹' V, fun b hb => hWN (hVU hb),
    hVo.preimage continuous_subtype_val, haV, ⟨⟨a, haV⟩, ?_⟩⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have himage : (Subtype.val : S → X) '' (Subtype.val ⁻¹' V) = S ∩ V := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b.property, hb⟩
    · rintro ⟨hx, hv⟩
      exact ⟨⟨x, hx⟩, hv, rfl⟩
  rw [himage]
  exact hconn.isPreconnected

/-- The same neighbourhood criterion gives local connectedness of every
connected component, including components of levels with several branches. -/
theorem locallyConnectedSpace_component_of_connected_intersections
    {X : Type*} [TopologicalSpace X] (S : Set X)
    (hlocal : ∀ a ∈ S, ∀ U : Set X, IsOpen U → a ∈ U →
      ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ IsConnected (S ∩ V)) (b : X) :
    LocallyConnectedSpace (connectedComponentIn S b) := by
  apply locallyConnectedSpace_of_connected_intersections
  intro a ha U hU haU
  have haS := connectedComponentIn_subset S b ha
  obtain ⟨V, hV, haV, hVU, hc⟩ := hlocal a haS U hU haU
  have hsub : S ∩ V ⊆ connectedComponentIn S b := by
    rw [connectedComponentIn_eq ha]
    exact hc.isPreconnected.subset_connectedComponentIn ⟨haS, haV⟩ inter_subset_left
  refine ⟨V, hV, haV, hVU, ?_⟩
  have heq : connectedComponentIn S b ∩ V = S ∩ V := by
    apply Subset.antisymm
    · exact inter_subset_inter_left V (connectedComponentIn_subset S b)
    · exact fun a ha => ⟨hsub ha, ha.2⟩
  rw [heq]
  exact hc

/-- Analytic imaginary-coordinate levels are locally connected, including
at critical points, when the holomorphic germs are nonconstant. -/
theorem holomorphic_level_connected_intersections
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : ∀ a ∈ U, AnalyticAt ℂ f a)
    (hnc : ∀ a ∈ U, ¬ ∃ c : ℂ, f =ᶠ[𝓝 a] (fun _ => c)) (c : ℝ) :
    ∀ a ∈ ({z : ℂ | (f z).im = c} ∩ U), ∀ V : Set ℂ, IsOpen V → a ∈ V →
      ∃ W : Set ℂ, IsOpen W ∧ a ∈ W ∧ W ⊆ V ∧
        IsConnected (({z : ℂ | (f z).im = c} ∩ U) ∩ W) := by
  intro a ha V hVo haV
  obtain ⟨W, hWo, haW, hWUV, hconn⟩ :=
    exists_connected_holomorphic_level_neighbourhood f a (hf a ha.2) (hnc a ha.2)
      (U ∩ V) (hU.inter hVo) ⟨ha.2, haV⟩
  refine ⟨W, hWo, haW, fun z hz => (hWUV hz).2, ?_⟩
  have heq : ({z : ℂ | (f z).im = c} ∩ U) ∩ W =
      {z : ℂ | (f z).im = (f a).im} ∩ W := by
    ext z
    constructor
    · rintro ⟨⟨hz, hzU⟩, hzW⟩
      exact ⟨(show (f z).im = c from hz).trans (show (f a).im = c from ha.1).symm, hzW⟩
    · rintro ⟨hz, hzW⟩
      exact ⟨⟨(show (f z).im = (f a).im from hz).trans ha.1, (hWUV hzW).1⟩, hzW⟩
  rw [heq]
  exact hconn

/-- Local connectedness of the full analytic level in its induced topology. -/
theorem locallyConnectedSpace_holomorphic_level
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : ∀ a ∈ U, AnalyticAt ℂ f a)
    (hnc : ∀ a ∈ U, ¬ ∃ c : ℂ, f =ᶠ[𝓝 a] (fun _ => c)) (c : ℝ) :
    LocallyConnectedSpace ({z : ℂ | (f z).im = c} ∩ U : Set ℂ) :=
  locallyConnectedSpace_of_connected_intersections _
    (holomorphic_level_connected_intersections f U hU hf hnc c)

/-- Individual connected analytic level leaves are locally connected. -/
theorem locallyConnectedSpace_holomorphic_level_component
    (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hf : ∀ a ∈ U, AnalyticAt ℂ f a)
    (hnc : ∀ a ∈ U, ¬ ∃ c : ℂ, f =ᶠ[𝓝 a] (fun _ => c)) (c : ℝ) (a : ℂ) :
    LocallyConnectedSpace (connectedComponentIn ({z : ℂ | (f z).im = c} ∩ U) a) :=
  locallyConnectedSpace_component_of_connected_intersections _
    (holomorphic_level_connected_intersections f U hU hf hnc c) a

end MCWDClassification
