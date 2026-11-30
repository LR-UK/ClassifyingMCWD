module
public import MCWDClassification.MeromorphicJordanLengthAreaCuts
public import MCWDClassification.JordanDomainConnectivityEuler

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open DifferentialGeometry.Homology
namespace MCWDClassification

/-- The actual marked Jordan cut has the existing planar connectivity and
homological Euler formulas. The actual finite boundary is an input here;
the following meromorphic theorem constructs it from actual map data. -/
theorem radial_cut_jordan_connectivity_euler
    (𝕜 : Type) [Field 𝕜] {W : Set ℂ} (hW : IsOpen W) {a : ℂ} (ha : a ∈ W)
    {R : ℝ} (hR : dist a (0 : ℂ) < R)
    (J : Finset (Set ℂ)) (hJ : ∀ B ∈ J, TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ J, ∀ D ∈ J, B ≠ D → Disjoint B D)
    (hfront : frontier (connectedComponentIn (W ∩ ball (0 : ℂ) R) a) = ⋃ B ∈ J, B) :
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    IsOpen C ∧ IsConnected C ∧ IsCompact (closure C) ∧
      sphereConnectivity C = (J.card : ℕ∞) ∧
      finiteHomologyType 𝕜 (TopCat.of ↥(closure C)) ∧
      eulerChar 𝕜 (TopCat.of ↥(closure C)) = 2 - (J.card : ℤ) := by
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  obtain ⟨hCo,hCc⟩ := bolsch_radial_cut_open_connected hW ha hR
  have hCcl : closure C ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  have hCk : IsCompact (closure C) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hCcl
  have hc := sphereConnectivity_jordan_domain_eq_boundary_card hCo hCc hCk J hJ hdis hfront
  obtain ⟨hf,hχ⟩ := jordan_closure_euler_eq_two_sub_boundary_card 𝕜 hCo hCc hCk J hJ hdis hfront
  exact ⟨hCo,hCc,hCk,hc,hf,hχ⟩

end MCWDClassification
namespace WanderingDynamics.PlaneMeromorphicMap

/-- The SAME Bolsch cofinal length-area cuts are eventually actual connected
compact bordered planar regions with finite Jordan frontier and the exact
planar homological Euler value. No Euler/Jordan/triangulation conclusion is
an added hypothesis; all are instantiated from the constructed cuts. -/
theorem forwardComponent_jordan_length_area_euler_cuts
    (𝕜 : Type) [Field 𝕜]
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s, C)
    (hcircle : ∀ C ∈ s, ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (N : Set ℝ) (hN : volume N = 0) :
    let U := (f.forwardComponent z n : Set ℂ)
    let W := U ∩ f.representative ⁻¹' Ω
    let C := fun r => connectedComponentIn (W ∩ ball (0 : ℂ) r) a
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let ρ := U.indicator (fun w => ENNReal.ofReal (δ w))
    let length := fun r : ℝ => TauCeti.circleLIntegral ((frontier (C r) ∩ W).indicator ρ) 0 r
    let area := fun r : ℝ => ∫ w in C r, δ w ^ 2
    ∃ r : ℕ → ℝ, (∀ k, 0 < r k ∧ r k ∉ N ∧ length (r k) < ∞) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => (length (r k)).toReal / area (r k)) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∃ J : Finset (Set ℂ),
        (⋃ B ∈ J, B) = frontier (C (r k)) ∧
        (∀ B ∈ J, TauCeti.IsJordanCurve B) ∧
        (∀ B ∈ J, ∀ D ∈ J, B ≠ D → Disjoint B D) ∧
        IsOpen (C (r k)) ∧ IsConnected (C (r k)) ∧ IsCompact (closure (C (r k))) ∧
        MCWDClassification.sphereConnectivity (C (r k)) = (J.card : ℕ∞) ∧
        finiteHomologyType 𝕜 (TopCat.of ↥(closure (C (r k)))) ∧
        eulerChar 𝕜 (TopCat.of ↥(closure (C (r k)))) = 2 - (J.card : ℤ) := by
  obtain ⟨r,hr,htop,hlim,hregular⟩ :=
    f.forwardComponent_jordan_length_area_cuts hn hz n hΩ hΩc hΩk hΩV ha
      s hJ hdis hfront hcircle havoid N hN
  refine ⟨r,hr,htop,hlim,?_⟩
  have hlarge : ∀ᶠ k in atTop, dist a (0 : ℂ) < r k :=
    htop.eventually (eventually_gt_atTop (dist a (0 : ℂ)))
  filter_upwards [hlarge] with k hk
  obtain ⟨_,J,hcover,hJordan,hpairwise,_⟩ := hregular k
  have hW := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have heuler := MCWDClassification.radial_cut_jordan_connectivity_euler
    𝕜 hW ha hk J hJordan hpairwise hcover.symm
  exact ⟨J,hcover,hJordan,hpairwise,heuler⟩

end WanderingDynamics.PlaneMeromorphicMap
