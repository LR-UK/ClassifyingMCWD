module
public import MCWDClassification.CoordinateLeafArcs
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace MCWDClassification

/-- Inverse-coordinate segments with coalescing endpoints eventually lie
in any open neighbourhood of their common limiting point. -/
theorem eventually_coordinate_segment_subset
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (a b : ℕ → ℂ) (q : ℂ) (hq : q ∈ Ω)
    (haΩ : ∀ n, a n ∈ Ω) (hbΩ : ∀ n, b n ∈ Ω)
    (ha : Tendsto a atTop (𝓝 q)) (hb : Tendsto b atTop (𝓝 q))
    (U : Set ℂ) (hU : IsOpen U) (hqU : ψ q ∈ U) :
    ∀ᶠ n in atTop, ψ '' segment ℝ (a n) (b n) ⊆ U := by
  have hv : ψ ⁻¹' U ∈ 𝓝[Ω] q := (hψ q hq).eventually (hU.mem_nhds hqU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hv
  filter_upwards [ha.eventually (ball_mem_nhds q hε),
    hb.eventually (ball_mem_nhds q hε)] with n han hbn
  rintro x ⟨w, hw, rfl⟩
  exact hball ⟨(convex_ball q ε).segment_subset han hbn hw,
    hΩ.segment_subset (haΩ n) (hbΩ n) hw⟩

/--Source: source/MCWD.pdf.                    
                                                                         
                                                    -/
theorem eventually_coordinate_segments_subset_on_compact
    {X : Type*} [MetricSpace X] (K : Set X) (hK : IsCompact K)
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (ψ : ℂ → ℂ) (hψ : ContinuousOn ψ Ω)
    (A B : ℕ → X → ℂ) (f : X → ℂ) (hf : ContinuousOn f K)
    (hA : TendstoUniformlyOn A f atTop K) (hB : TendstoUniformlyOn B f atTop K)
    (hAΩ : ∀ n, MapsTo (A n) K Ω) (hBΩ : ∀ n, MapsTo (B n) K Ω)
    (hfΩ : MapsTo f K Ω) (U : Set ℂ) (hU : IsOpen U)
    (hfU : MapsTo (ψ ∘ f) K U) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ψ '' segment ℝ (A n x) (B n x) ⊆ U := by
  by_contra hnot
  have hfreq := not_eventually.mp hnot
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop hfreq
  have hex : ∀ n, ∃ x ∈ K, ¬ ψ '' segment ℝ (A (k n) x) (B (k n) x) ⊆ U := by
    intro n
    simpa only [not_forall, exists_prop] using hbad n
  choose x hx hfail using hex
  obtain ⟨q, hq, j, hj, hxq⟩ := hK.tendsto_subseq hx
  have hkj : Tendsto (fun n => k (j n)) atTop atTop := hk.tendsto_atTop.comp hj.tendsto_atTop
  have hAU : TendstoUniformlyOn (fun n => A (k (j n))) f atTop K :=
    fun u hu => hkj.eventually (hA u hu)
  have hBU : TendstoUniformlyOn (fun n => B (k (j n))) f atTop K :=
    fun u hu => hkj.eventually (hB u hu)
  have hxw : Tendsto (fun n => x (j n)) atTop (𝓝[K] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxq, Eventually.of_forall (fun n => hx (j n))⟩
  have ha := hAU.tendsto_comp (hf q hq) hxw
  have hb := hBU.tendsto_comp (hf q hq) hxw
  have he := eventually_coordinate_segment_subset Ω hΩ ψ hψ
    (fun n => A (k (j n)) (x (j n))) (fun n => B (k (j n)) (x (j n)))
    (f q) (hfΩ hq) (fun n => hAΩ _ (hx (j n))) (fun n => hBΩ _ (hx (j n)))
    ha hb U hU (hfU hq)
  obtain ⟨n, hn⟩ := he.exists
  exact hfail (j n) hn

end MCWDClassification

