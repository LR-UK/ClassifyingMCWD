module
public import MCWDClassification.ComponentHalfPlaneClosureGerm
public import MCWDClassification.ComplexSegmentEndpointHalfAxis
public import MCWDClassification.MeromorphicLiftedCrosscutEndpointCharts
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- At a noncritical target-boundary endpoint away from the cutting circle,
the SAME actual closed-cut lift has a half-axis germ. The ordinary target
endpoint is straight locally. The actual occupied halfplane is derived
from finite Jordan target geometry and a constructed conformal inverse;
no source half-chart or component-closure premise is supplied. -/
theorem forwardComponent_target_endpoint_lifted_half_axis
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (hfront : frontier Ω = ⋃ B ∈ s,B)
    (a : ℂ) (R : ℝ) {A : Set ℂ} (hAΩ : A ⊆ closure Ω)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    {p : ℂ}
    (hp : p ∈ closure (connectedComponentIn
      (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a))
    (hpA : f.representative p ∈ A) (hpfront : f.representative p ∈ frontier Ω)
    (hpR : p ∉ sphere (0 : ℂ) R)
    (b : ℂ) (hpb : f.representative p ≠ b)
    (hstraight : ∀ᶠ y in 𝓝 (f.representative p),
      y ∈ A ↔ y ∈ segment ℝ (f.representative p) b) :
    ∃ q : OpenPartialHomeomorph ℂ ℂ, p ∈ q.source ∧ q p = 0 ∧
      ∀ w ∈ q.source,
        w ∈ closure (connectedComponentIn
          (((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a) ∩
            f.representative ⁻¹' A ↔ (q w).re = 0 ∧ (q w).im ≤ 0 := by
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let F := W ∩ ball (0 : ℂ) R
  let C := connectedComponentIn F a
  have hpclW : p ∈ closure W :=
    closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hp
  have hpU : p ∈ U := by
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpclW
    exact hpclW.1
  have hUreg : U ⊆ f.regularSet := by
    intro w hw
    exact f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hw) 0
  have hclball : closure C ⊆ closedBall (0 : ℂ) R :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (inter_subset_right.trans ball_subset_closedBall)) isClosed_closedBall
  have hpB : p ∈ ball (0 : ℂ) R := by
    have hle : dist p (0 : ℂ) ≤ R := hclball hp
    have hne : dist p (0 : ℂ) ≠ R := by simpa only [mem_sphere] using hpR
    exact lt_of_le_of_ne hle hne
  have hf : AnalyticAt ℂ f.representative p := f.analyticOnNhd_regularSet p (hUreg hpU)
  have hd : deriv f.representative p ≠ 0 := by
    intro he
    exact disjoint_left.mp havoid hpA ⟨p,⟨hpU,he⟩,rfl⟩
  have hfa : AnalyticOnNhd ℂ f.representative {p} := by
    intro w hw; simpa only [mem_singleton_iff.mp hw] using hf
  have hi : InjOn f.representative {p} := by
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  have hda : ∀ w ∈ ({p} : Set ℂ),deriv f.representative w ≠ 0 := by
    intro w hw; simpa only [mem_singleton_iff.mp hw] using hd
  obtain ⟨e,hpe,heq,_,_⟩ :=
    FunctionTheory.exists_conformal_neighbourhood_of_compact_injective isCompact_singleton hfa hi hda
  have hpe0 : p ∈ e.source := hpe (mem_singleton p)
  obtain ⟨d,hpd,_,hside⟩ := MCWDClassification.exists_jordan_domain_open_halfplane_chart
    hΩ hΩc s hJ hdis hfront hpfront
  let q := e.trans d
  have hpq : p ∈ q.source := ⟨hpe0,by change e p ∈ d.source; rw [heq]; exact hpd⟩
  let V := U ∩ ball (0 : ℂ) R
  have hV : IsOpen V := (f.forwardComponent z n).isOpen.inter isOpen_ball
  let c := q.restr V
  have hpc : p ∈ c.source := by rw [q.restr_source' V hV]; exact ⟨hpq,hpU,hpB⟩
  have hcside : ∀ w ∈ c.source,w ∈ F ↔ (c w).re < 0 := by
    intro w hw
    have hwq := (q.restr_source' V hV ▸ hw).1
    have hwV := (q.restr_source' V hV ▸ hw).2
    have hwd : f.representative w ∈ d.source := by
      have hwde : e w ∈ d.source := hwq.2
      rw [heq] at hwde
      exact hwde
    change ((w ∈ U ∧ f.representative w ∈ Ω) ∧ w ∈ ball 0 R) ↔ (d (e w)).re < 0
    rw [heq]
    exact ⟨fun h => (hside _ hwd).mp h.1.2,
      fun h => ⟨⟨hwV.1,(hside _ hwd).mpr h⟩,hwV.2⟩⟩
  have hcomp := MCWDClassification.component_closure_germ_of_local_open_halfplane a c hpc hcside hp
  have hgerm : ∀ᶠ w in 𝓝 p,
      w ∈ closure C ∩ f.representative ⁻¹' A ↔ f.representative w ∈ A := by
    filter_upwards [hcomp,(f.forwardComponent z n).isOpen.mem_nhds hpU,isOpen_ball.mem_nhds hpB]
      with w hw hwU hwB
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    apply hw.mpr
    apply isOpen_ball.closure_inter
    refine ⟨?_,hwB⟩
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV]
    exact ⟨hwU,hAΩ h⟩
  obtain ⟨t,hpt,ht0,htA⟩ := MCWDClassification.target_straight_endpoint_germ_half_axis hpb hstraight
  let v := e.trans t
  have hpv : p ∈ v.source := ⟨hpe0,by change e p ∈ t.source; rw [heq]; exact hpt⟩
  have hv0 : v p = 0 := by change t (e p) = 0; rw [heq,ht0]
  obtain ⟨B,hB,hBo,hpB0⟩ := _root_.mem_nhds_iff.mp hgerm
  let q0 := v.restr B
  refine ⟨q0,?_,hv0,?_⟩
  · rw [v.restr_source' B hBo]; exact ⟨hpv,hpB0⟩
  · intro w hw
    have hwv := (v.restr_source' B hBo ▸ hw).1
    have hwB0 := (v.restr_source' B hBo ▸ hw).2
    have hwt : f.representative w ∈ t.source := by
      have hwt0 : e w ∈ t.source := hwv.2
      rw [heq] at hwt0
      exact hwt0
    have hlocal : w ∈ closure C ∩ f.representative ⁻¹' A ↔ f.representative w ∈ A := hB hwB0
    change (w ∈ closure C ∩ f.representative ⁻¹' A) ↔
      (t (e w)).re = 0 ∧ (t (e w)).im ≤ 0
    rw [heq]
    exact hlocal.trans (htA _ hwt)

end WanderingDynamics.PlaneMeromorphicMap

