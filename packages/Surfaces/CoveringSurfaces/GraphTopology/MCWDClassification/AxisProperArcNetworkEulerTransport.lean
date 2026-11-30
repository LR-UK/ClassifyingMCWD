module
public import MCWDClassification.AxisProperArcNetworkEuler

@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology Graph
namespace MCWDClassification

/-- Transfer the proved actual proper-arc Euler count to ANY retained
source dual with the SAME original edge names and actual component vertices.
No comparison of independently selected graph witnesses or incidence
bijection is assumed: both literal vertex and edge sets are fixed by their
geometric identities. This lets the analytic-degree incidence factory use
the existing Euler theorem on the SAME chosen radius and named graph. -/
theorem axis_proper_arc_dual_euler_on_same_named_graph
    (H : ℂ ≃ₜ Plane) {C K : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C)
    (hCk : IsCompact (closure C))
    (hcharts : ∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source)
    (T : Finset (Set Plane)) (hcover : (⋃ B ∈ T,B) = H '' K)
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (hpair : ∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D)
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0)
    (Q : Graph (Set C) (Set Plane))
    (hQV : V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ)
    (hQE : E(Q) = (T : Set (Set Plane))) :
    (E(Q).ncard : ℤ)-V(Q).ncard ≤ ((sphereConnectivity C).toNat : ℤ)-2 := by
  obtain ⟨_hpieces,J,_hJfin,_hJconn,hJV,hJE,_hJinc,_hEcount,_hVcount,hEuler⟩ :=
    exists_axis_proper_arc_network_dual_euler H hC hCc hCk hcharts T hcover hcuts hpair haxis
  have hV : V(J) = V(Q) := hJV.trans hQV.symm
  have hE : E(J) = E(Q) := hJE.trans hQE.symm
  simpa only [hV,hE] using hEuler

end MCWDClassification
