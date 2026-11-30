module
public import MCWDClassification.FiniteJordanFrontierSelection
public import ComplexApproximation.Topology.Nonseparation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Select the actual connected interior component containing a connected
seed. Its compact closure remains inside the same compact carrier and its
frontier is contained in the ACTUAL carrier frontier. -/
theorem exists_connected_open_seed_component
    {K S : Set ℂ} (hK : IsConnected K) (hS : IsCompact S) (hKS : K ⊆ interior S) :
    ∃ A : Set ℂ, IsOpen A ∧ IsConnected A ∧ IsCompact (closure A) ∧
      K ⊆ A ∧ A ⊆ interior S ∧ closure A ⊆ S ∧ frontier A ⊆ frontier S := by
  obtain ⟨a, haK⟩ := hK.nonempty
  let A := connectedComponentIn (interior S) a
  have ha : a ∈ interior S := hKS haK
  have hAo : IsOpen A := isOpen_interior.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr ha
  have hAS : A ⊆ interior S := connectedComponentIn_subset _ _
  have hcl : closure A ⊆ S := hS.isClosed.closure_subset_iff.mpr (hAS.trans interior_subset)
  refine ⟨A, hAo, hAc, hS.of_isClosed_subset isClosed_closure hcl,
    hK.isPreconnected.subset_connectedComponentIn haK hKS, hAS, hcl, ?_⟩
  intro x hx
  rw [hS.isClosed.frontier_eq]
  exact ⟨hcl (frontier_subset_closure hx),
    ComplexApproximation.frontier_component_subset_compl isOpen_interior ha hx⟩

/-- When the compact carrier has a finite disjoint Jordan frontier, the
selected connected seed component inherits a subfamily of WHOLE curves.
This uses the existing nonseparation/frontier-subfamily theorem. -/
theorem exists_connected_jordan_seed_component
    {K S : Set ℂ} (hK : IsConnected K) (hS : IsCompact S) (hKS : K ⊆ interior S)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier S = ⋃ C ∈ s, C) :
    ∃ A : Set ℂ, ∃ t : Finset (Set ℂ), t ⊆ s ∧ IsOpen A ∧ IsConnected A ∧
      IsCompact (closure A) ∧ K ⊆ A ∧ closure A ⊆ S ∧ frontier A = ⋃ C ∈ t, C := by
  obtain ⟨A, hAo, hAc, hAk, hKA, hAS, hcl, hF⟩ :=
    exists_connected_open_seed_component hK hS hKS
  have havoid : A ⊆ (⋃ C ∈ s, C)ᶜ := by
    rw [← hfront]
    intro x hx hxf
    exact disjoint_left.mp disjoint_interior_frontier (hAS hx) hxf
  obtain ⟨t, hts, hFt⟩ := exists_frontier_subfamily_of_finite_jordan_family s hJ hdis hAo
    havoid (hF.trans (by rw [hfront]))
  exact ⟨A, t, hts, hAo, hAc, hAk, hKA, hcl, hFt⟩

end MCWDClassification
