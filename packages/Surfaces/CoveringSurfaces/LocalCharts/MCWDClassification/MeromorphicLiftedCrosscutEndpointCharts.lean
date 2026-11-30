module
public import MCWDClassification.ClosedCutLiftedArcCharts

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap

/-- One fixed closed target arc with its finite endpoint set has, on every
constructed good radial cut, an actual compact lifted carrier and a finite
endpoint set. Away from endpoints it has analytic/real charts on that SAME
carrier. At cutting-circle endpoints it has a derived ambient half-axis
chart. This does not yet classify its components as finitely many intervals;
target-boundary endpoint half-charts and exclusion of cycles remain separate.
All source charts and exceptional-radius nullity are constructed. -/
theorem forwardComponent_fixed_arc_compact_cut_endpoint_charts
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ)
    (A P : Set ℂ) (hA : IsClosed A) (hAΩ : A ⊆ closure Ω) (hP : P.Finite)
    (hinterior : A \ P ⊆ Ω)
    (harcs : ∀ y ∈ A \ P, FunctionTheory.HasRegularAnalyticArcAt (A \ P) y)
    (havoid : Disjoint A
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    ∃ N : Set ℝ, volume N = 0 ∧ (0 : ℝ) ∈ N ∧
      ∀ R, 0 < R → R ∉ N →
        let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
        let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
        let K := closure C ∩ f.representative ⁻¹' A
        let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
        IsCompact K ∧ E.Finite ∧ E ⊆ K ∧
        (∀ p ∈ K, p ∉ E → p ∈ C ∧ FunctionTheory.HasRegularAnalyticArcAt K p) ∧
        (∀ p : K, (p : ℂ) ∉ E →
          ∃ e : OpenPartialHomeomorph K ℝ, p ∈ e.source) ∧
        ∀ p ∈ K ∩ sphere (0 : ℂ) R,
          f.representative p ∉ P ∧
          ∃ q : OpenPartialHomeomorph ℂ ℂ, p ∈ q.source ∧ q p = 0 ∧
            ∀ w ∈ q.source, w ∈ K ↔ (q w).re = 0 ∧ (q w).im ≤ 0 := by
  classical
  obtain ⟨N,hN,hzero,hgood⟩ :=
    f.forwardComponent_finite_target_arcs_null_transverse_radii hn hz n hΩk hΩV
      {A} P hP (by simpa using hA) (by simpa using hAΩ)
      (by simpa using harcs) (by simpa using havoid)
  refine ⟨N,hN,hzero,?_⟩
  intro R hR hRN
  let U := (f.forwardComponent z n : Set ℂ)
  let W := U ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' A
  let E := (K ∩ f.representative ⁻¹' P) ∪ (K ∩ sphere (0 : ℂ) R)
  have hW : IsOpen W := f.forwardComponent_target_preimage_isOpen hz n hΩ
  have hC : IsOpen C := (hW.inter isOpen_ball).connectedComponentIn
  obtain ⟨hCk,hCr,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hAk : IsCompact A := hΩk.of_isClosed_subset hA hAΩ
  have hK : IsCompact K := MCWDClassification.compact_regular_closed_target_preimage f hCk hCr hAk
  have hKU : K ⊆ U := by
    intro p hp
    have hpclW : p ∈ closure W := closure_mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left) hp.1
    rw [f.forwardComponent_compact_target_preimage_closure hn hz n Ω hΩk hΩV] at hpclW
    exact hpclW.1
  have hdata := hgood R hRN A (Finset.mem_singleton_self A)
  have hEs : E ⊆ K := union_subset inter_subset_left inter_subset_left
  have hEf : E.Finite := by
    apply Set.Finite.union
    · exact (f.finite_preimage_compact_regular hn hCk hCr hP).subset
        (fun p hp => ⟨hp.1.1,hp.2⟩)
    · exact hdata.1.subset (fun p hp => ⟨⟨hKU hp.1,hp.1.2⟩,hp.2⟩)
  have hregular : ∀ p ∈ K, p ∉ E → p ∈ C ∧ FunctionTheory.HasRegularAnalyticArcAt K p := by
    intro p hp hpE
    have hpP : f.representative p ∉ P := fun h => hpE (Or.inl ⟨hp,h⟩)
    have hpR : p ∉ sphere (0 : ℂ) R := fun h => hpE (Or.inr ⟨hp,h⟩)
    have hpW : p ∈ W := ⟨hKU hp,hinterior ⟨hp.2,hpP⟩⟩
    have hpC : p ∈ C := by
      by_contra hnot
      have hpfront : p ∈ frontier C := by rw [hC.frontier_eq]; exact ⟨hp.1,hnot⟩
      exact hpR (f.forwardComponent_target_radial_cut_relative_frontier hz n hΩ a R ⟨hpfront,hpW⟩)
    have hd : deriv f.representative p ≠ 0 := by
      intro he
      exact disjoint_left.mp havoid hp.2 ⟨p,⟨hKU hp,he⟩,rfl⟩
    exact ⟨hpC,MCWDClassification.closed_cut_target_preimage_regular_at_interior hC hP hpC
      (f.analyticOnNhd_regularSet p (hCr hp.1)) hd hpP (harcs _ ⟨hp.2,hpP⟩)⟩
  refine ⟨hK,hEf,hEs,hregular,?_,?_⟩
  · intro p hpE
    exact MCWDClassification.real_chart_on_subtype_of_regular_analytic_arc p
      (hregular p p.property hpE).2
  · intro p hp
    have hpfull : p ∈ (U ∩ f.representative ⁻¹' A) ∩ sphere (0 : ℂ) R :=
      ⟨⟨hKU hp.1,hp.1.2⟩,hp.2⟩
    obtain ⟨hpP,htrans⟩ := hdata.2 p hpfull
    have hpW : p ∈ W := ⟨hKU hp.1,hinterior ⟨hp.1.2,hpP⟩⟩
    exact ⟨hpP,MCWDClassification.closed_radial_cut_preimage_half_axis_at_circle
      (f.forwardComponent z n).isOpen hW inter_subset_left hP a hR hp.1.1 hpW hp.2 hpP
      (f.analyticOnNhd_regularSet p (hCr hp.1.1)).continuousAt htrans⟩

end WanderingDynamics.PlaneMeromorphicMap
