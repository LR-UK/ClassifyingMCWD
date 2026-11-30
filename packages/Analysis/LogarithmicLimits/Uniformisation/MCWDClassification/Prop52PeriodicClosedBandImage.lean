module
public import MCWDClassification.Prop52ActualFundamentalJordanCurves
public import MCWDClassification.Prop52PartialAnnulusGeometry

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The actual complex translation period restricts to each horizontal line. -/
theorem prop52_horizontal_periodic_of_complex_period
    (p : ℂ → ℂ) (t a b y : ℝ) (hy : y ∈ Icc a b)
    (hper : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p (z+(t : ℂ)) = p z) :
    Periodic (fun s : ℝ => p ((s : ℂ)+(y : ℂ)*Complex.I)) t := by
  intro s
  have heq : (((s+t : ℝ) : ℂ)+(y : ℂ)*Complex.I) =
      ((s : ℂ)+(y : ℂ)*Complex.I)+(t : ℂ) := by push_cast;ring
  change p (((s+t : ℝ) : ℂ)+(y : ℂ)*Complex.I) = p ((s : ℂ)+(y : ℂ)*Complex.I)
  rw [heq]
  exact hper _ (by simpa using hy.1) (by simpa using hy.2)
/-- A periodic closed horizontal band has a COMPACT actual plane image,
equal to the image of one closed fundamental rectangle. Only continuity on
the band and its actual period relation are used. -/
theorem prop52_periodic_closed_band_compact_image
    (p : ℂ → ℂ) (t a b : ℝ) (ht : 0 < t)
    (hp : ContinuousOn p {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hper : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p (z+(t : ℂ)) = p z) :
    IsCompact (p '' {z : ℂ | a ≤ z.im ∧ z.im ≤ b}) ∧
      p '' {z : ℂ | a ≤ z.im ∧ z.im ≤ b} =
        p '' (Icc (0 : ℝ) t ×ℂ Icc a b) := by
  have hsub : (Icc (0 : ℝ) t ×ℂ Icc a b) ⊆ {z : ℂ | a ≤ z.im ∧ z.im ≤ b} :=
    fun _ hz => hz.2
  have him : p '' {z : ℂ | a ≤ z.im ∧ z.im ≤ b} =
      p '' (Icc (0 : ℝ) t ×ℂ Icc a b) := by
    apply Subset.antisymm
    · rintro w ⟨z,hz,rfl⟩
      let q : ℝ → ℂ := fun s => p ((s : ℂ)+(z.im : ℂ)*Complex.I)
      have hqper : Periodic q t := prop52_horizontal_periodic_of_complex_period p t a b z.im hz hper
      have hqz : q z.re = p z := by
        dsimp only [q]
        rw [Complex.re_add_im]
      have hzrange : p z ∈ range q := ⟨z.re,hqz⟩
      have hzimage : p z ∈ q '' Icc (0 : ℝ) t := by
        have hImage : q '' Icc (0 : ℝ) t = range q := by simpa only [zero_add] using hqper.image_Icc ht 0
        rw [hImage]
        exact hzrange
      obtain ⟨s,hs,hps⟩ := hzimage
      refine ⟨(s : ℂ)+(z.im : ℂ)*Complex.I,?_,hps⟩
      simpa only [mem_Icc,mem_ofPred_eq,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
        mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add] using And.intro hs hz
    · exact image_mono hsub
  refine ⟨?_,him⟩
  rw [him]
  exact (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hp.mono hsub)

/-- The open band's closure is the actual closed band. -/
theorem prop52_closure_horizontal_band (a b : ℝ) (hab : a < b) :
    closure {z : ℂ | a < z.im ∧ z.im < b} = {z : ℂ | a ≤ z.im ∧ z.im ≤ b} := by
  have h := Complex.closure_reProdIm (univ : Set ℝ) (Ioo a b)
  rw [closure_univ,closure_Ioo hab.ne] at h
  have hO : (univ : Set ℝ) ×ℂ Ioo a b = {z : ℂ | a < z.im ∧ z.im < b} := by
    ext z
    simp only [Complex.mem_reProdIm,mem_univ,true_and,mem_Ioo,mem_ofPred_eq]
  have hQ : (univ : Set ℝ) ×ℂ Icc a b = {z : ℂ | a ≤ z.im ∧ z.im ≤ b} := by
    ext z
    simp only [Complex.mem_reProdIm,mem_univ,true_and,mem_Icc,mem_ofPred_eq]
  rwa [hO,hQ] at h

/-- Closure of the ACTUAL open-band image is the actual compact closed-band
image. This supplies both boundary values without presupposing an extension
of the quotient coordinate beyond its source. -/
theorem prop52_closure_periodic_band_image
    (p : ℂ → ℂ) (t a b : ℝ) (ht : 0 < t) (hab : a < b)
    (hp : ContinuousOn p {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hper : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → p (z+(t : ℂ)) = p z) :
    closure (p '' {z : ℂ | a < z.im ∧ z.im < b}) =
      p '' {z : ℂ | a ≤ z.im ∧ z.im ≤ b} := by
  have hc := (prop52_periodic_closed_band_compact_image p t a b ht hp hper).1
  apply Subset.antisymm
  · exact closure_minimal (image_mono fun _ hz => ⟨hz.1.le,hz.2.le⟩) hc.isClosed
  · have hpc : ContinuousOn p (closure {z : ℂ | a < z.im ∧ z.im < b}) := by
      rw [prop52_closure_horizontal_band a b hab]
      exact hp
    simpa only [prop52_closure_horizontal_band a b hab] using hpc.image_closure
end MCWDClassification
