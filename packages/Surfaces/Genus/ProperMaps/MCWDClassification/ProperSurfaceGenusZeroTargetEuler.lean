module
public import MCWDClassification.SurfaceGenusZeroBorderedEuler
public import MCWDClassification.ProperSurfaceBorderedComponentEulerData
public import MCWDClassification.SurfaceComponentBorderedCores
public import MCWDClassification.SurfaceGenusZeroRestriction

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits
open scoped Manifold
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- The author's actual finite-core RH route gives positive Euler
characteristic on the constructed target filling when the original
source has genus zero. The target's orientability/classification step is
not assumed here and remains separate. -/
theorem exists_positive_euler_target_filling_of_proper_genusZero_source
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N] [PreconnectedSpace M]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (hgenus : SurfaceGenusZero M)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω, ∃ e : OpenPartialHomeomorph N ℂ,
      p ∈ e.source ∧ ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (x0 : M) (hx0 : f x0 ∈ Ω) :
    ∃ (K : Finset (Set (closure Ω))) (P : TopCat)
      (i : TopCat.of (closure Ω) ⟶ P),
      (⋃ D ∈ K, D) = {x : closure Ω | x.val ∈ frontier Ω} ∧
      (∀ D ∈ K, TauCeti.IsJordanCurve D) ∧
      (∀ D ∈ K, ∀ E ∈ K, D ≠ E → Disjoint D E) ∧
      K.card = Nat.card (ConnectedComponents (frontier Ω)) ∧
      JordanTriangleAttachments (TopCat.of (closure Ω)) P i K.toList ∧
      IsClosedEmbedding i ∧ CompactSpace P ∧ T2Space P ∧ ConnectedSpace P ∧
      Nonempty (ChartedSpace ℂ P) ∧ SecondCountableTopology P ∧
      finiteHomologyType ℚ P ∧ 0 < eulerChar ℚ P := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let F := f ⁻¹' Ω
  let C := connectedComponentIn F x0
  have hF : IsOpen F := hΩ.preimage hf.continuous
  have hC : IsOpen C := hF.connectedComponentIn
  have hpre := surface_preimage_boundary_halfplane_coordinates f hf ho Ω hboundary hfrontreg
  have hCb := component_boundary_halfplane_coordinates F hF x0 hx0 hpre
  obtain ⟨hCc,hCconn,_hTcharts,_hScharts,d,R,hd,_hfinite,hbound,hHT,hHS,hRH⟩ :=
    exists_proper_surface_bordered_component_euler_data ℚ f hf ho hp Ω hΩ hΩconn
      hcompact hboundary hfrontreg x0 hx0
  have hχS := bordered_core_euler_eq_two_sub_boundary_count_of_genusZero
    C hC hCc hCconn hCb hHS (hgenus.of_open_subspace hC)
  obtain ⟨K,hcover,hJordan,hdis,hcount,P,i,steps,hi,hPc,hPt,hPn,
      hcharts,hsecond,hHP,hχT⟩ :=
    exists_actual_core_filling_with_planar_atlas Ω hΩ hcompact hΩconn.closure hboundary hHT
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hboundZ : (Nat.card (ConnectedComponents (frontier C)) : ℤ) ≤
      (d : ℤ) * (Nat.card (ConnectedComponents (frontier Ω)) : ℤ) := by
    exact_mod_cast hbound
  have hRZ : (0 : ℤ) ≤ R := by positivity
  have hmul : 0 < (d : ℤ) * eulerChar ℚ P := by
    rw [hχT]
    rw [hχS] at hRH
    nlinarith [hRH,hboundZ,hRZ]
  have hpositive : 0 < eulerChar ℚ P := pos_of_mul_pos_right hmul hdZ.le
  exact ⟨K,P,i,hcover,hJordan,hdis,hcount,steps,hi,hPc,hPt,hPn,
    hcharts,hsecond,hHP,hpositive⟩

end MCWDClassification
#print axioms MCWDClassification.exists_positive_euler_target_filling_of_proper_genusZero_source
