module
public import MCWDClassification.SphereConnectivity
public import MCWDClassification.OnePointClusterTransport
public import Mathlib.Topology.Separation.Connected

@[expose] public section
noncomputable section
open Set Function Metric
open scoped Topology OnePoint
namespace MCWDClassification

/-- Finite sphere connectivity and genuine accumulation of the finite
frontier at infinity put a finite complementary point in the SAME sphere
component as infinity. Openness of that component is DERIVED from finite
connected-component cardinality, not a local-connectivity assumption. -/
theorem exists_finite_point_in_infinity_complement_component
    {U : Set ℂ} (hU : IsOpen U) (hc : sphereConnectivity U < ⊤)
    (hInf : (∞ : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' frontier U)) :
    ∃ p : ℂ, p ∉ U ∧ (p : OnePoint ℂ) ∈ connectedComponentIn (sphereComplement U) ∞ := by
  let S := sphereComplement U
  let pInf : S := ⟨∞,infinity_mem_sphereComplement U⟩
  let : Finite (ConnectedComponents S) := (sphereConnectivity_lt_top U).mp hc
  have hd : DiscreteTopology (ConnectedComponents S) := inferInstance
  have hco : IsOpen (connectedComponent pInf) :=
    ConnectedComponents.discreteTopology_iff.mp hd pInf
  obtain ⟨O,hOo,hOeq⟩ := isOpen_induced_iff.mp hco
  have hInfO : (∞ : OnePoint ℂ) ∈ O := by
    have hp : pInf ∈ connectedComponent pInf := mem_connectedComponent
    rw [←hOeq] at hp
    exact hp
  obtain ⟨q,hqO,hqFront⟩ := mem_closure_iff.mp hInf O hOo hInfO
  obtain ⟨p,hpFront,rfl⟩ := hqFront
  have hpnot : p ∉ U := fun hp => hpFront.2 (hU.interior_eq.symm ▸ hp)
  have hpS : (p : OnePoint ℂ) ∈ S := by
    change (p : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' U
    rintro ⟨x,hx,hxp⟩
    exact hpnot (OnePoint.coe_injective hxp ▸ hx)
  let pS : S := ⟨p,hpS⟩
  have hpComp : pS ∈ connectedComponent pInf := by
    rw [←hOeq]
    exact hqO
  refine ⟨p,hpnot,?_⟩
  rw [connectedComponentIn_eq_image (infinity_mem_sphereComplement U)]
  exact ⟨pS,hpComp,rfl⟩

/-- A genuinely connected sphere set containing infinity and a finite point
crosses every larger Euclidean circle. This uses actual OnePoint open balls
and compact closed balls; no unbounded planar-component premise is needed. -/
theorem preconnected_sphere_set_meets_large_circle
    {C : Set (OnePoint ℂ)} (hC : IsPreconnected C) (hInf : (∞ : OnePoint ℂ) ∈ C)
    {p : ℂ} (hp : (p : OnePoint ℂ) ∈ C) (R : ℝ) (hpR : ‖p‖ < R) :
    ∃ q : ℂ, ‖q‖ = R ∧ (q : OnePoint ℂ) ∈ C := by
  by_contra hnone
  push Not at hnone
  let A : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) R
  let B : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R)ᶜ
  have hA : IsOpen A := OnePoint.isOpen_image_coe.mpr isOpen_ball
  have hB : IsOpen B := ((isCompact_closedBall (0 : ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hdis : Disjoint A B := disjoint_left.mpr (by
    rintro x ⟨q,hq,rfl⟩ hx
    exact hx (mem_image_of_mem _ (ball_subset_closedBall hq)))
  have hcover : C ⊆ A ∪ B := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · have hxK : x ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) R := not_not.mp hxB
      obtain ⟨q,hq,rfl⟩ := hxK
      have hqle : ‖q‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hq
      have hqne : ‖q‖ ≠ R := fun heq => hnone q heq hx
      exact Or.inl (mem_image_of_mem _ (show q ∈ ball (0 : ℂ) R by
        simpa only [mem_ball,dist_zero_right] using (lt_of_le_of_ne hqle hqne)))
  have hsub : C ⊆ A := hC.subset_left_of_subset_union hA hB hdis hcover
    ⟨(p : OnePoint ℂ),hp,mem_image_of_mem _ (show p ∈ ball (0 : ℂ) R by simpa only [mem_ball,dist_zero_right] using hpR)⟩
  exact OnePoint.infty_notMem_image_coe (hsub hInf)

/-- The actual complementary-point input to Noshiro's circular length--area
argument. For finite sphere connectivity and accumulating finite frontier,
EVERY sufficiently large source circle meets the complement. -/
theorem finite_sphereConnectivity_complement_meets_all_large_circles
    {U : Set ℂ} (hU : IsOpen U) (hc : sphereConnectivity U < ⊤)
    (hInf : (∞ : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' frontier U)) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R → ∃ q : ℂ, q ∉ U ∧ ‖q‖ = R := by
  obtain ⟨p,hpU,hpC⟩ := exists_finite_point_in_infinity_complement_component hU hc hInf
  refine ⟨‖p‖,fun R hR => ?_⟩
  obtain ⟨q,hqR,hqC⟩ := preconnected_sphere_set_meets_large_circle
    (isConnected_connectedComponentIn_iff.mpr (infinity_mem_sphereComplement U)).2
    (mem_connectedComponentIn (infinity_mem_sphereComplement U)) hpC R hR
  refine ⟨q,?_,hqR⟩
  have hqS := connectedComponentIn_subset (sphereComplement U) (∞ : OnePoint ℂ) hqC
  change (q : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' U at hqS
  intro hqU
  exact hqS (mem_image_of_mem _ hqU)

end MCWDClassification
