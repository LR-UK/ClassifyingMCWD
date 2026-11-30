module
public import MCWDClassification.AnnularProjectedMultiplicity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- Distinct points of a fibre of a locally injective map on a compact
metric space have a uniform positive separation. -/
theorem uniform_fibre_separation_of_locallyInjective
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    (f : X → Y) (hi : IsLocallyInjective f) :
    ∃ ε > 0, ∀ x y, x ≠ y → f x = f y → ε ≤ dist x y := by
  choose U hU hxU hUi using hi
  have hcover : (univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  refine ⟨ε, hε, ?_⟩
  intro x y hxy hf
  by_contra h
  have hdist : dist y x < ε := by simpa only [dist_comm] using lt_of_not_ge h
  obtain ⟨i, hi⟩ := hball x (mem_univ x)
  exact hxy (hUi i (hi (mem_ball_self hε)) (hi hdist) hf)

/-- The set of distinct repeated parameter pairs is compact: local
injectivity excludes a whole neighbourhood of the diagonal. -/
theorem isCompact_distinct_repeat_pairs
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hi : IsLocallyInjective f) :
    IsCompact {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2} := by
  obtain ⟨ε, hε, hsep⟩ := uniform_fibre_separation_of_locallyInjective f hi
  have heq : {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2} =
      {p : X × X | ε ≤ dist p.1 p.2} ∩ {p : X × X | f p.1 = f p.2} := by
    ext p
    constructor
    · rintro ⟨hne, he⟩
      exact ⟨hsep p.1 p.2 hne he, he⟩
    · rintro ⟨hd, he⟩
      refine ⟨?_, he⟩
      intro hp
      change ε ≤ dist p.1 p.2 at hd
      rw [hp, dist_self] at hd
      exact (not_le.mpr hε) hd
  rw [heq]
  exact ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))).isCompact

/-- A repeated value has a pair of distinct visits of least distance.
This prepares the removal of repeated traversals of the projected arc. -/
theorem exists_minimal_distinct_repeat_pair
    {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hi : IsLocallyInjective f)
    (hrepeat : ∃ x y, x ≠ y ∧ f x = f y) :
    ∃ x y, x ≠ y ∧ f x = f y ∧
      ∀ a b, a ≠ b → f a = f b → dist x y ≤ dist a b := by
  have hne : {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2}.Nonempty := by
    obtain ⟨x, y, hn, he⟩ := hrepeat
    exact ⟨(x, y), hn, he⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_distinct_repeat_pairs f hf hi).exists_isMinOn hne
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨p.1, p.2, hp.1, hp.2, ?_⟩
  intro a b hn he
  exact hmin (show (a, b) ∈ {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2} from ⟨hn, he⟩)


/-- A pair with least positive parameter separation cuts out a traversal
whose only repeated values are its two endpoints. -/
theorem minimal_repeat_interval_eq_or_endpoints
    {Y : Type*} (f : ℝ → Y) {x y : ℝ}
    (hmin : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y,
      a ≠ b → f a = f b → y - x ≤ |b - a|)
    {a b : ℝ} (ha : a ∈ Icc x y) (hb : b ∈ Icc x y)
    (he : f a = f b) :
    a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hd := hmin a ha b hb (ne_of_lt hab) he
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)] at hd
    exact Or.inr (Or.inl ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2]⟩)
  · exact Or.inl hab
  · have hd := hmin a ha b hb (ne_of_gt hab) he
    rw [abs_of_nonpos (by linarith : b - a ≤ 0)] at hd
    exact Or.inr (Or.inr ⟨by linarith [hb.1, ha.2], by linarith [hb.1, ha.2]⟩)

/-- Every continuous locally injective interval map with a repeated value
contains a closed subinterval on which only the endpoints repeat. -/
theorem exists_simple_closed_subinterval
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : Icc (0 : ℝ) 1 → Y) (hf : Continuous f) (hi : IsLocallyInjective f)
    (hrepeat : ∃ x y, x ≠ y ∧ f x = f y) :
    ∃ x y : Icc (0 : ℝ) 1, x < y ∧ f x = f y ∧
      ∀ a b, x ≤ a → a ≤ y → x ≤ b → b ≤ y → f a = f b →
        a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  obtain ⟨x, y, hn, he, hm⟩ := exists_minimal_distinct_repeat_pair f hf hi hrepeat
  have hs : ∃ x y : Icc (0 : ℝ) 1, x < y ∧ f x = f y ∧
      ∀ a b, a ≠ b → f a = f b → dist x y ≤ dist a b := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨x, y, h, he, hm⟩
    · refine ⟨y, x, h, he.symm, ?_⟩
      intro a b hab habf
      simpa only [dist_comm y x] using hm a b hab habf
  obtain ⟨x, y, hxy, he, hm⟩ := hs
  refine ⟨x, y, hxy, he, ?_⟩
  intro a b hxa hay hxb hby habf
  have hxyR : (x : ℝ) < (y : ℝ) := hxy
  have hxaR : (x : ℝ) ≤ (a : ℝ) := hxa
  have hayR : (a : ℝ) ≤ (y : ℝ) := hay
  have hxbR : (x : ℝ) ≤ (b : ℝ) := hxb
  have hbyR : (b : ℝ) ≤ (y : ℝ) := hby
  rcases lt_trichotomy a b with hab | hab | hab
  · have hd := hm a b (ne_of_lt hab) habf
    have habR : (a : ℝ) < (b : ℝ) := hab
    simp only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (le_of_lt (sub_neg.mpr hxyR)),
      abs_of_nonpos (le_of_lt (sub_neg.mpr habR))] at hd
    exact Or.inr (Or.inl ⟨Subtype.ext (by linarith), Subtype.ext (by linarith)⟩)
  · exact Or.inl hab
  · have hd := hm a b (ne_of_gt hab) habf
    have habR : (b : ℝ) < (a : ℝ) := hab
    simp only [Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (le_of_lt (sub_neg.mpr hxyR)),
      abs_of_nonneg (le_of_lt (sub_pos.mpr habR))] at hd
    exact Or.inr (Or.inr ⟨Subtype.ext (by linarith), Subtype.ext (by linarith)⟩)
end MCWDClassification


