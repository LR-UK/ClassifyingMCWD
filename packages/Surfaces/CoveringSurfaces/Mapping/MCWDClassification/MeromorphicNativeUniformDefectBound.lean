module
public import MCWDClassification.AxisProperArcNetworkEulerTransport
public import MCWDClassification.MeromorphicRegularPreimageConnectivity
public import MCWDClassification.MeromorphicRadialCutArea
public import Mathlib.Tactic
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
open scoped Topology Graph
namespace WanderingDynamics.PlaneMeromorphicMap

/-- At the SAME original radial cut and on ANY literal native source
dual, the positive real Euler defect is bounded by the ORIGINAL finite
Fatou source connectivity. Actual radial compactness/connectedness, Euler
transport and regular-target source comparison are derived. No Euler,
defect or source-connectivity comparison conclusion is an input. The
finite-source hypothesis makes toNat an honest value. -/
theorem forwardComponent_native_positive_defect_le_source_connectivity
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ) {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    (ha : a ∈ (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)
    (hreg : ∀ x ∈ MCWDClassification.sphereComplement Ω,
      ∃ y ∈ MCWDClassification.sphereComplement (f.forwardComponent z (n+1) : Set ℂ),
        y ∈ connectedComponentIn (MCWDClassification.sphereComplement Ω) x)
    (hfinite : MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ) < ⊤)
    {R : ℝ} (hR : 0 < R) (haR : ‖a‖ < R) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    ∀ (K : Set ℂ) (H : ℂ ≃ₜ Plane) (F : Finset (Set Plane)),
      (∀ x : frontier C,∃ e : OpenPartialHomeomorph (frontier C) ℝ,x ∈ e.source) →
      (⋃ B ∈ F,B) = H '' K →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ D ∈ F,B ≠ D → Disjoint B D) →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
        E(Q) = (F : Set (Set Plane)) →
        max ((E(Q).ncard : ℝ)-V(Q).ncard) 0 ≤
          ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) := by
  dsimp only
  intro K H F hcharts hcover hcuts hpair haxis Q hQV hQE
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  have haC : a ∈ W ∩ ball (0 : ℂ) R := ⟨ha,by simpa only [mem_ball,dist_zero_right] using haR⟩
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr haC
  have hcl : closure C ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  have hCk : IsCompact (closure C) := (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure hcl
  have hEuler := MCWDClassification.axis_proper_arc_dual_euler_on_same_named_graph H hC hCc hCk
    hcharts F hcover hcuts hpair haxis Q hQV hQE
  have hsource := f.forwardComponent_regular_target_radial_cut_connectivity_le_source hn hz n hΩ ha hreg hR haR
  have hNat := ENat.toNat_le_toNat hsource hfinite.ne
  have hReal : (E(Q).ncard : ℝ)-V(Q).ncard ≤ ((MCWDClassification.sphereConnectivity C).toNat : ℝ)-2 := by
    exact_mod_cast hEuler
  have hNatR : ((MCWDClassification.sphereConnectivity C).toNat : ℝ) ≤
      ((MCWDClassification.sphereConnectivity (f.forwardComponent z n : Set ℂ)).toNat : ℝ) := by exact_mod_cast hNat
  exact max_le (by linarith) (by positivity)
end WanderingDynamics.PlaneMeromorphicMap
