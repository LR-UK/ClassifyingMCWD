module
public import MCWDClassification.Prop52TrimmedAnnulusRadii
public import MCWDClassification.Prop52LargeEssentialAnnulusModulus
public import MCWDClassification.Prop52TwoCollarRadialEnclosure

/-! The classical fixed-centre annulus estimate, through McMullen's
normal-family/uniform-collar proof. All analytic, winding, Jordan placement
and fixed additive-loss obligations are discharged from the actual map. -/
@[expose] public section
open Set Function Metric Complex
noncomputable section
namespace MCWDClassification

/-- A sufficiently large annulus embedded essentially about0 contains a
concentric round subannulus with ONE uniform bounded modulus loss.
The constants are independent of the embedding and its radii. -/
theorem exists_uniform_fixed_centre_round_subannulus :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (f : ℂ → ℂ) (α β : ℝ),
      0 < α → α < β → T < roundAnnulusModulus α β →
      DifferentiableOn ℂ f {z | α < ‖z‖ ∧ ‖z‖ < β} →
      InjOn f {z | α < ‖z‖ ∧ ‖z‖ < β} →
      (∀ z, α < ‖z‖ ∧ ‖z‖ < β → f z ≠ 0) →
      (∃ q : ℝ, α < q ∧ q < β ∧
        (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) q)) →
      ∃ r s : ℝ, 0 < r ∧ r < s ∧
        {z : ℂ | r < ‖z‖ ∧ ‖z‖ < s} ⊆ f '' {z : ℂ | α < ‖z‖ ∧ ‖z‖ < β} ∧
        roundAnnulusModulus α β ≤ roundAnnulusModulus r s+C := by
  obtain ⟨M,hM,hcollar⟩ := exists_uniform_scaled_annular_circle_collar
  obtain ⟨T,hT,hcompare⟩ := exists_large_essential_annulus_modulus_comparison
  have hM₀ : 0 < M := lt_trans (by norm_num) hM
  have hM₁ : 1 < M := lt_trans (by norm_num) hM
  let C₀ := 4*Real.log M/(2*Real.pi)
  let C₁ := Real.log 16/(2*Real.pi)
  have hC₀ : 0 < C₀ := div_pos (mul_pos (by norm_num) (Real.log_pos hM₁)) Real.two_pi_pos
  have hC₁ : 0 < C₁ := div_pos (Real.log_pos (by norm_num)) Real.two_pi_pos
  refine ⟨C₀+C₁,C₀+C₁+T+1,by positivity,by positivity,?_⟩
  intro f α β hα hαβ hlarge hf hi hne hcore
  have hβ : 0 < β := hα.trans hαβ
  have hwide : α*M^4 < β := prop52_wide_of_modulus_trim_threshold α β M hα hβ hM₀ (by linarith)
  let a := α*M^2
  let b := β/M^2
  obtain ⟨ha,hαa,hab,hbβ,hαaM,haMβ,hαbM,hbMβ,hmod⟩ :=
    prop52_trimmed_annulus_radius_data α β M hα hβ hM₁ hwide
  have hb : 0 < b := ha.trans hab
  have hmod' : roundAnnulusModulus a b = roundAnnulusModulus α β-C₀ := hmod
  have htrimT : T < roundAnnulusModulus a b := by rw [hmod']; linarith
  have htrimC : C₁ < roundAnnulusModulus a b := by rw [hmod']; linarith
  let S : Set ℂ := {z | α < ‖z‖ ∧ ‖z‖ < β}
  have hSo : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hband : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ S :=
    fun z hz => ⟨hαa.trans_le hz.1,hz.2.trans_lt hbβ⟩
  have hsub : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ⊆ S :=
    fun z hz => hband ⟨hz.1.le,hz.2.le⟩
  obtain ⟨q₀,hαq,hqβ,hsep₀⟩ := hcore
  have hcoreat (c : ℝ) (hc : α < c ∧ c < β) :
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) c) :=
    (prop52_univalent_annulus_core_separation f α β hf hi hne q₀ c
      (hα.trans hαq) (hα.trans hc.1) hαq hqβ hc.1 hc.2).mp hsep₀
  have h0a := hcoreat a ⟨hαa,hab.trans hbβ⟩
  have h0b := hcoreat b ⟨hαa.trans hab,hbβ⟩
  have hca := hcollar f α β a ha hαaM haMβ hf hi
    (fun z hz hz' => hne z ⟨hz,hz'⟩) h0a
  have hcb := hcollar f α β b hb hαbM hbMβ hf hi
    (fun z hz hz' => hne z ⟨hz,hz'⟩) h0b
  have hA : 0 < ‖f (a : ℂ)‖ := norm_pos_iff.mpr (hne _ (by
    simpa only [Complex.norm_of_nonneg (r := a) ha.le] using (show α < a ∧ a < β from ⟨hαa,hab.trans hbβ⟩)))
  have hB : 0 < ‖f (b : ℂ)‖ := norm_pos_iff.mpr (hne _ (by
    simpa only [Complex.norm_of_nonneg (r := b) hb.le] using (show α < b ∧ b < β from ⟨hαa.trans hab,hbβ⟩)))
  obtain ⟨r,s,hr,hs,hbig,hsmall⟩ := prop52_two_collar_radial_enclosure
    f S hSo hf hi hne a b ha hab hband h0a h0b ‖f (a : ℂ)‖ ‖f (b : ℂ)‖ hA hB hca hcb
  let q := (a+b)/2
  have hqa : a < q := by dsimp [q]; linarith
  have hqb : q < b := by dsimp [q]; linarith
  have hq : 0 < q := ha.trans hqa
  have hqmem : (q : ℂ) ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    change a < ‖(q : ℂ)‖ ∧ ‖(q : ℂ)‖ < b
    simpa only [Complex.norm_of_nonneg hq.le] using (show a < q ∧ q < b from ⟨hqa,hqb⟩)
  have htarget : r/4 < 4*s :=
    (hbig (mem_image_of_mem f hqmem)).1.trans (hbig (mem_image_of_mem f hqmem)).2
  have hm : MapsTo f {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}
      {z : ℂ | r/4 < ‖z‖ ∧ ‖z‖ < 4*s} := fun z hz => hbig (mem_image_of_mem f hz)
  have hcompare' := hcompare f a b (r/4) (4*s) ha hab (by positivity) htarget htrimT
    (hf.mono hsub) (hi.mono hsub) hm
    ⟨q,hqa,hqb,hcoreat q ⟨hαa.trans hqa,hqb.trans hbβ⟩⟩
  rw [prop52_round_modulus_fourfold_enclosure r s hr hs] at hcompare'
  have hpos : 0 < roundAnnulusModulus r s := by
    change roundAnnulusModulus a b ≤ roundAnnulusModulus r s+C₁ at hcompare'
    linarith
  have hrs : r < s := by
    by_contra hn
    have hlog : Real.log (s/r) ≤ 0 := Real.log_nonpos (div_nonneg hs.le hr.le)
      ((div_le_one hr).mpr (le_of_not_gt hn))
    have hnmod : roundAnnulusModulus r s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog Real.two_pi_pos.le
    linarith
  refine ⟨r,s,hr,hrs,(hsmall hrs).trans (image_mono hsub),?_⟩
  rw [hmod'] at hcompare'
  change roundAnnulusModulus α β-C₀ ≤ roundAnnulusModulus r s+C₁ at hcompare'
  linarith

end MCWDClassification

