module
public import MCWDClassification.HolomorphicLocalPower
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
open Set Function Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The real level of a complex power is star-convex at its critical point. -/
theorem starConvex_power_im_zero (n : ℕ) :
    StarConvex ℝ (0 : ℂ) {z : ℂ | (z ^ n).im = 0} := by
  intro y hy a b ha hb hab
  change (y ^ n).im = 0 at hy
  change ((a • (0 : ℂ) + b • y) ^ n).im = 0
  simp only [smul_zero, zero_add, smul_pow, Complex.smul_im, hy, smul_zero]

/-- A power-level set cut by a disc centred at its critical point is
connected, including all branches meeting at that point. -/
theorem isConnected_power_im_zero_ball (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsConnected ({z : ℂ | (z ^ n).im = 0} ∩ ball (0 : ℂ) r) := by
  have hz : (0 : ℂ) ∈ {z : ℂ | (z ^ n).im = 0} := by
    by_cases hn : n = 0 <;> simp [hn]
  exact ((starConvex_power_im_zero n).inter
    ((convex_ball (0 : ℂ) r).starConvex (mem_ball_self hr))).isPathConnected
      ⟨hz, mem_ball_self hr⟩ |>.isConnected

/-- A local power coordinate supplies connected level neighbourhoods.
This includes critical points; no nonzero derivative is required of f. -/
theorem isConnected_holomorphic_level_in_power_chart
    (f : ℂ → ℂ) (a : ℂ) (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ)
    (hform : ∀ z ∈ e.source, f z = f a + (e z) ^ n)
    {r : ℝ} (hr : 0 < r) (hball : ball (0 : ℂ) r ⊆ e.target) :
    IsConnected ({z : ℂ | (f z).im = (f a).im} ∩
      (e.source ∩ e ⁻¹' ball (0 : ℂ) r)) := by
  have heq : {z : ℂ | (f z).im = (f a).im} ∩
      (e.source ∩ e ⁻¹' ball (0 : ℂ) r) =
      e.symm '' ({w : ℂ | (w ^ n).im = 0} ∩ ball (0 : ℂ) r) := by
    ext z
    constructor
    · rintro ⟨hf, hz, hb⟩
      refine ⟨e z, ⟨?_, hb⟩, e.left_inv hz⟩
      change ((e z) ^ n).im = 0
      have hv : (f a).im + ((e z) ^ n).im = (f a).im := by
        simpa only [Set.mem_ofPred_eq, hform z hz, Complex.add_im] using hf
      linarith
    · rintro ⟨w, ⟨hw, hb⟩, rfl⟩
      have hwt := hball hb
      have hs := e.symm.map_source hwt
      refine ⟨?_, hs, ?_⟩
      · change (f (e.symm w)).im = (f a).im
        rw [hform _ hs, e.right_inv hwt, Complex.add_im]

        rw [show (w ^ n).im = 0 from hw, add_zero]
      · change e (e.symm w) ∈ ball (0 : ℂ) r
        simpa only [e.right_inv hwt] using hb
  rw [heq]
  exact (isConnected_power_im_zero_ball n hr).image e.symm
    (e.symm.continuousOn.mono (fun w hw => hball hw.2))

/-- Arbitrarily small connected level neighbourhoods at any nonconstant
holomorphic germ, obtained from its actual local power coordinate. -/
theorem exists_connected_holomorphic_level_neighbourhood
    (f : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnc : ¬ ∃ c : ℂ, f =ᶠ[𝓝 a] (fun _ => c))
    (U : Set ℂ) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      IsConnected ({z : ℂ | (f z).im = (f a).im} ∩ V) := by
  obtain ⟨n, e, hn, hae, he0, hform⟩ := exists_local_power_coordinate f a hf hnc
  let E := e.restr U
  have hEs : E.source = e.source ∩ U := e.restr_source' U hU
  have haE : a ∈ E.source := by rw [hEs]; exact ⟨hae, haU⟩
  have hE0 : E a = 0 := he0
  have ht0 : (0 : ℂ) ∈ E.target := hE0 ▸ E.map_source haE
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp E.open_target 0 ht0
  refine ⟨E.source ∩ E ⁻¹' ball (0 : ℂ) r,
    E.isOpen_inter_preimage isOpen_ball, ⟨haE, ?_⟩, ?_, ?_⟩
  · change E a ∈ ball (0 : ℂ) r
    rw [hE0]
    exact mem_ball_self hr
  · intro z hz
    have hs : z ∈ e.source ∩ U := hEs ▸ hz.1
    exact hs.2
  · apply isConnected_holomorphic_level_in_power_chart f a n E _ hr hball
    intro z hz
    have hs : z ∈ e.source ∩ U := hEs ▸ hz
    exact hform z hs.1

end MCWDClassification
