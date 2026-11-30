module
public import MCWDClassification.BolschMovingCutOpenness
public import TauCeti.MeasureTheory.Integral.CircleLIntegral

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal

namespace MCWDClassification

/-- Existing product-measure measurability gives measurability in radius of
Tau Ceti's circle lower integral. -/
theorem bolsch_measurable_circleLIntegral {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (c : ℂ) :
    Measurable (fun r : ℝ => TauCeti.circleLIntegral ρ c r) := by
  simp_rw [TauCeti.circleLIntegral_def]
  have hm : Measurable (fun p : ℝ × ℝ => ρ (circleMap c p.1 p.2)) := by
    apply hρ.comp
    apply Continuous.measurable
    unfold circleMap
    fun_prop
  exact ENNReal.measurable_ofReal.mul hm.lintegral_prod_right'

/-- Closure of the actual radius fibres is jointly Borel. The proof uses
countably many open distance tubes, rather than assuming a measurable
family of boundaries. -/
theorem bolsch_radial_cut_closure_graph_measurable {G : Set ℂ} (hG : IsOpen G) (b c : ℂ) :
    MeasurableSet {p : ℝ × ℂ | p.2 ∈ closure
      (connectedComponentIn (G ∩ ball c p.1) b)} := by
  let U : ℕ → Set (ℝ × ℂ) := fun n =>
    {p | ∃ w, w ∈ connectedComponentIn (G ∩ ball c p.1) b ∧
      dist p.2 w < 1 / ((n : ℝ) + 1)}
  have hU (n : ℕ) : IsOpen (U n) := by
    have heq : U n = ⋃ w : ℂ,
        {p : ℝ × ℂ | w ∈ connectedComponentIn (G ∩ ball c p.1) b} ∩
        {p : ℝ × ℂ | dist p.2 w < 1 / ((n : ℝ) + 1)} := by
      ext p
      simp only [U, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [heq]
    apply isOpen_iUnion
    intro w
    have hc := (bolsch_radial_cut_graph_isOpen hG b c).preimage
      (show Continuous (fun p : ℝ × ℂ => (p.1, w)) by fun_prop)
    exact hc.inter (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
  have heq : {p : ℝ × ℂ | p.2 ∈ closure (connectedComponentIn (G ∩ ball c p.1) b)} =
      ⋂ n : ℕ, U n := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hp n
      exact Metric.mem_closure_iff.mp hp _ (by positivity)
    · intro hp
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨w, hw, hwd⟩ := hp n
      exact ⟨w, hw, hwd.trans hn⟩
  rw [heq]
  exact MeasurableSet.iInter (fun n => (hU n).measurableSet)

/-- The ACTUAL relative frontier of the connected cut is a jointly Borel
set of radius and plane position. -/
theorem bolsch_radial_cut_relative_frontier_graph_measurable {G : Set ℂ}
    (hG : IsOpen G) (b c : ℂ) :
    MeasurableSet {p : ℝ × ℂ |
      p.2 ∈ frontier (connectedComponentIn (G ∩ ball c p.1) b) ∩ G} := by
  have heq : {p : ℝ × ℂ |
      p.2 ∈ frontier (connectedComponentIn (G ∩ ball c p.1) b) ∩ G} =
      ({p : ℝ × ℂ | p.2 ∈ closure (connectedComponentIn (G ∩ ball c p.1) b)} \
        {p : ℝ × ℂ | p.2 ∈ connectedComponentIn (G ∩ ball c p.1) b}) ∩
        {p : ℝ × ℂ | p.2 ∈ G} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_sdiff, frontier,
      (hG.inter isOpen_ball).connectedComponentIn.interior_eq]
  rw [heq]
  exact ((bolsch_radial_cut_closure_graph_measurable hG b c).diff
    (bolsch_radial_cut_graph_isOpen hG b c).measurableSet).inter
      (hG.measurableSet.preimage measurable_snd)

/-- Read the moving boundary at the point's own radius. This is a single
measurable plane weight, so the existing polar Fubini theorem applies to it
without postulating measurable boundary slices. -/
theorem bolsch_actual_boundary_weight_measurable {G : Set ℂ} (hG : IsOpen G)
    (b c : ℂ) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    Measurable ({z : ℂ | z ∈ frontier
      (connectedComponentIn (G ∩ ball c (dist z c)) b) ∩ G}.indicator ρ) := by
  have hf : Continuous (fun z : ℂ => (dist z c, z)) :=
    (continuous_id.dist continuous_const).prodMk continuous_id
  have hs := (bolsch_radial_cut_relative_frontier_graph_measurable hG b c).preimage
    hf.measurable
  exact hρ.indicator hs

/-- On each positive cutting circle, the fixed measurable weight reads the
EXACT actual relative frontier weight, not a larger substitute region. -/
theorem bolsch_actual_boundary_weight_circle_integral (G : Set ℂ) (b c : ℂ)
    (ρ : ℂ → ℝ≥0∞) (r : ℝ) :
    TauCeti.circleLIntegral ({z : ℂ | z ∈ frontier
      (connectedComponentIn (G ∩ ball c (dist z c)) b) ∩ G}.indicator ρ) c r =
    TauCeti.circleLIntegral ((frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G).indicator ρ) c r := by
  classical
  apply TauCeti.circleLIntegral_congr
  intro _ z hz
  have hd : dist z c = r := mem_sphere.mp hz
  by_cases hzA : z ∈ frontier (connectedComponentIn (G ∩ ball c r) b) ∩ G
  · have hzB : z ∈ {w : ℂ | w ∈ frontier
        (connectedComponentIn (G ∩ ball c (dist w c)) b) ∩ G} := by
      simpa only [mem_ofPred_eq, hd] using hzA
    rw [indicator_of_mem hzB, indicator_of_mem hzA]
  · have hzB : z ∉ {w : ℂ | w ∈ frontier
        (connectedComponentIn (G ∩ ball c (dist w c)) b) ∩ G} := by
      simpa only [mem_ofPred_eq, hd] using hzA
    rw [indicator_of_notMem hzB, indicator_of_notMem hzA]

end MCWDClassification
