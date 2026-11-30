module
public import MCWDClassification.TranslationModels
public import MCWDClassification.ConvexCoordinateSlices
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
open Set Metric
namespace MCWDClassification

/-- A compact set in a horizontal strip has a compact convex neighbourhood
strictly inside that strip. This supplies room for a common coordinate region
around a compact family, rather than separate pointwise neighbourhoods. -/
theorem exists_compact_convex_region_in_strip
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    {a b : ℝ} (hKab : ∀ z ∈ K, a < z.im ∧ z.im < b) :
    ∃ S : Set ℂ, IsCompact S ∧ Convex ℝ S ∧ K ⊆ interior S ∧
      S ⊆ {z : ℂ | a < z.im ∧ z.im < b} := by
  obtain ⟨zlo, hzlo, hlo⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨zhi, hzhi, hhi⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
  obtain ⟨zn, hzn, hn⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  let R := ‖zn‖ + 1
  have hR : ∀ z ∈ K, ‖z‖ < R := fun z hz => (hn hz).trans_lt (lt_add_one _)
  let l := (a + zlo.im) / 2
  let r := (zhi.im + b) / 2
  have hal : a < l := by dsimp [l]; linarith [(hKab zlo hzlo).1]
  have hlz : l < zlo.im := by dsimp [l]; linarith [(hKab zlo hzlo).1]
  have hzr : zhi.im < r := by dsimp [r]; linarith [(hKab zhi hzhi).2]
  have hrb : r < b := by dsimp [r]; linarith [(hKab zhi hzhi).2]
  let S : Set ℂ := closedBall 0 R ∩ {z | l ≤ z.im ∧ z.im ≤ r}
  have hc : IsClosed {z : ℂ | l ≤ z.im ∧ z.im ≤ r} :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const)
  have hv : Convex ℝ {z : ℂ | l ≤ z.im ∧ z.im ≤ r} :=
    (convex_halfSpace_im_ge l).inter (convex_halfSpace_im_le r)
  refine ⟨S, (isCompact_closedBall 0 R).inter_right hc,
    (convex_closedBall 0 R).inter hv, ?_, ?_⟩
  · have hopen : IsOpen (ball (0 : ℂ) R ∩ {z : ℂ | l < z.im ∧ z.im < r}) :=
      isOpen_ball.inter ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    have hs : ball (0 : ℂ) R ∩ {z : ℂ | l < z.im ∧ z.im < r} ⊆ S :=
      fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.1.le, hz.2.2.le⟩
    intro z hz
    apply interior_maximal hs hopen
    exact ⟨mem_ball_zero_iff.mpr (hR z hz), hlz.trans_le (hlo hz), (hhi hz).trans_lt hzr⟩
  · intro z hz
    exact ⟨hal.trans_le hz.2.1, hz.2.2.trans_lt hrb⟩

/-- The same simultaneous compact convex region in the half-plane model. -/
theorem exists_compact_convex_region_in_halfPlane
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hKH : K ⊆ translationHalfPlane) :
    ∃ S : Set ℂ, IsCompact S ∧ Convex ℝ S ∧ K ⊆ interior S ∧
      S ⊆ translationHalfPlane := by
  obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
  have hb : ∀ w ∈ K, 0 < w.im ∧ w.im < z.im + 1 := by
    intro w hw
    exact ⟨hKH hw, (hm hw).trans_lt (lt_add_one _)⟩
  obtain ⟨S, hc, hv, hi, hs⟩ := exists_compact_convex_region_in_strip K hK hne hb
  exact ⟨S, hc, hv, hi, fun w hw => (hs hw).1⟩

end MCWDClassification
