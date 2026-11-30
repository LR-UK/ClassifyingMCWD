module
public import MCWDClassification.ActualWholeEdgeCircleSides
public import MCWDClassification.RetainedAxisEdgeReversal
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The original full displaced bank outside the two OPEN endpoint disks
is exactly its retained middle interval. The cuts may come from another
checked factory: whole-edge crossing uniqueness identifies them with the
actual radial selectors. The chart, signed offset and parameters stay unchanged. -/
theorem actual_whole_bank_middle_carrier
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ h : ℝ,|h| ≤ η → ∀ l r : ℝ,l ∈ Icc a b → r ∈ Icc a b →
      inverseAxisBank e d h l ∈ sphere (inverseAxisBank e d 0 a) ρ →
      inverseAxisBank e d h r ∈ sphere (inverseAxisBank e d 0 b) ρ →
      (∀ t ∈ Icc a b,
        (inverseAxisBank e d h t ∈ ball (inverseAxisBank e d 0 a) ρ ↔ t < l) ∧
        (inverseAxisBank e d h t ∈ ball (inverseAxisBank e d 0 b) ρ ↔ r < t)) ∧
      (inverseAxisBank e d h '' Icc a b) \
          (ball (inverseAxisBank e d 0 a) ρ ∪ ball (inverseAxisBank e d 0 b) ρ) =
        inverseAxisBank e d h '' Icc l r ∧
      (inverseAxisBank e d h '' Icc a b) ∩ sphere (inverseAxisBank e d 0 a) ρ =
        {inverseAxisBank e d h l} ∧
      (inverseAxisBank e d h '' Icc a b) ∩ sphere (inverseAxisBank e d 0 b) ρ =
        {inverseAxisBank e d h r} := by
  have hrev (h t : ℝ) : inverseAxisBank e (-d) h t = inverseAxisBank e d h (-t) := by
    simpa only [neg_neg] using inverseAxisBank_neg_neg_param e d h (-t)
  have htRev : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t ht
    have hh := htarget (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa only [← inverseAxisOffsetCoord_neg_neg_param d 0 (-t),neg_neg] using hh
  obtain ⟨R₀,hR₀,hcut₀⟩ := actual_axis_bank_coherent_whole_edge_circle_sides e hei hd hab htarget
  obtain ⟨R₁,hR₁,hcut₁⟩ := actual_axis_bank_coherent_whole_edge_circle_sides e hei
    (neg_ne_zero.mpr hd) (neg_lt_neg hab) htRev
  refine ⟨min R₀ R₁,lt_min hR₀ hR₁,?_⟩
  intro ρ hρ
  obtain ⟨u₀,t₀,v₀,η₀,τ₀,_,_,_,_,hη₀,_,_,_,_,_,hdata₀⟩ :=
    hcut₀ ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨u₁,t₁,v₁,η₁,τ₁,_,_,_,_,hη₁,_,_,_,_,_,hdata₁⟩ :=
    hcut₁ ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  refine ⟨min η₀ η₁,lt_min hη₀ hη₁,?_⟩
  intro h hh l r hl hr hls hrs
  have hb₀ := hdata₀ h (hh.trans (min_le_left _ _))
  have hb₁ := hdata₁ h (hh.trans (min_le_right _ _))
  have hlτ : l = τ₀ h := ((hb₀.2.2.2.2.1 l hl).2.1).mp hls
  have hrrev : -r ∈ Icc (-b) (-a) := ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩
  have hrsrev : inverseAxisBank e (-d) h (-r) ∈ sphere (inverseAxisBank e (-d) 0 (-b)) ρ := by
    simpa only [hrev,neg_neg] using hrs
  have hrτ : -r = τ₁ h := ((hb₁.2.2.2.2.1 (-r) hrrev).2.1).mp hrsrev
  have hsides (t : ℝ) (ht : t ∈ Icc a b) :
      (inverseAxisBank e d h t ∈ ball (inverseAxisBank e d 0 a) ρ ↔ t < l) ∧
      (inverseAxisBank e d h t ∈ ball (inverseAxisBank e d 0 b) ρ ↔ r < t) := by
    constructor
    · simpa only [← hlτ] using (hb₀.2.2.2.2.1 t ht).1
    · have hh := (hb₁.2.2.2.2.1 (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩).1
      simpa only [hrev,neg_neg,← hrτ,neg_lt_neg_iff] using hh
  refine ⟨hsides,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hn⟩
      have hnl : ¬ t < l := fun hlt => hn (Or.inl ((hsides t ht).1.mpr hlt))
      have hnr : ¬ r < t := fun hlt => hn (Or.inr ((hsides t ht).2.mpr hlt))
      exact ⟨t,⟨le_of_not_gt hnl,le_of_not_gt hnr⟩,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      have htfull : t ∈ Icc a b := ⟨hl.1.trans ht.1,ht.2.trans hr.2⟩
      refine ⟨⟨t,htfull,rfl⟩,?_⟩
      rintro (hball | hball)
      · exact (not_lt_of_ge ht.1) ((hsides t htfull).1.mp hball)
      · exact (not_lt_of_ge ht.2) ((hsides t htfull).2.mp hball)
  · simpa only [← hlτ] using hb₀.2.2.2.2.2.1
  · ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hs⟩
      have hsrev : inverseAxisBank e (-d) h (-t) ∈ sphere (inverseAxisBank e (-d) 0 (-b)) ρ := by
        simpa only [hrev,neg_neg] using hs
      have heq := (hb₁.2.2.2.2.1 (-t) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩).2.1.mp hsrev
      have htr : t = r := by linarith
      simp only [htr,mem_singleton_iff]
    · intro hz
      rw [mem_singleton_iff] at hz
      subst z
      exact ⟨⟨r,hr,rfl⟩,hrs⟩
end MCWDClassification
