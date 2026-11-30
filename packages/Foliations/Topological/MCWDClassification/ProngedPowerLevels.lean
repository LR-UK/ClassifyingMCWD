module
public import MCWDClassification.ProngedModels

/-! # Even-pronged models and harmonic power levels

Source: source/MCWD.pdf, the singular-foliation preliminaries and local
holomorphic models. These lemmas identify the literal square/power pullback
plaques with path components of imaginary-part levels.
-/
@[expose] public section
open Set
noncomputable section
namespace MCWDClassification.ProngedModels

/-- The even power written as the square of a power. -/
theorem pow_two_mul (z : ℂ) (n : ℕ) : z ^ (2 * n) = (z ^ n) ^ 2 := by
  rw [Nat.mul_comm 2 n, pow_mul]

/-- The carrier of the 2n-pronged model is the n-th-power preimage of the square. -/
theorem prongDomain_even (n : ℕ) :
    prongDomain (2 * n) = (fun z : ℂ => z ^ n) ⁻¹' modelSquare := by
  ext z
  change z ^ (2 * n) ∈ oneProngDomain ↔ z ^ n ∈ modelSquare
  rw [pow_two_mul]
  change z ^ n ∈ prongDomain 2 ↔ z ^ n ∈ modelSquare
  rw [prongDomain_two]

/-- The raw pullback of a one-pronged leaf has at most two power heights. -/
theorem raw_even_height {n : ℕ} {z w : ℂ}
    (hw : w ∈ rawProngLevel (2 * n) z) :
    (w ^ n).im = (z ^ n).im ∨ (w ^ n).im = -(z ^ n).im := by
  obtain ⟨a, ha, b, hb, haz, hbw, him⟩ := hw
  rw [pow_two_mul] at haz hbw
  rcases eq_or_eq_neg_of_sq_eq_sq haz with h | h <;>
    rcases eq_or_eq_neg_of_sq_eq_sq hbw with j | j
  all_goals simp only [h, j, Complex.neg_im] at him
  all_goals first | (left; linarith) | (right; linarith)

/-- Even-pronged leaves are precisely the local path components of
the imaginary-part levels of the n-th power map. -/
theorem prongLeaf_even {n : ℕ} {z : ℂ} (hz : z ∈ prongDomain (2 * n)) :
    prongLeaf (2 * n) z =
      pathComponentIn
        {w : ℂ | w ^ n ∈ modelSquare ∧ (w ^ n).im = (z ^ n).im} z := by
  have hzQ : z ^ n ∈ modelSquare := by
    have := hz
    rwa [prongDomain_even] at this
  have hheight : ∀ w ∈ prongLeaf (2 * n) z, (w ^ n).im = (z ^ n).im := by
    have hfinite : ((fun w : ℂ => (w ^ n).im) '' prongLeaf (2 * n) z).Finite := by
      apply (show ({(z ^ n).im, -(z ^ n).im} : Set ℝ).Finite by simp).subset
      rintro a ⟨b, hb, rfl⟩
      have hraw : b ∈ rawProngLevel (2 * n) z :=
        pathComponentIn_subset (F := rawProngLevel (2 * n) z) (x := z) hb
      rcases raw_even_height hraw with h | h
      · simp [h]
      · simp [h]
    have hpre : IsPreconnected
        ((fun w : ℂ => (w ^ n).im) '' prongLeaf (2 * n) z) :=
      (isPathConnected_prongLeaf (2 * n) hz).isConnected.isPreconnected.image _
        (Complex.continuous_im.comp (continuous_id.pow n)).continuousOn
    have hsub : ((fun w : ℂ => (w ^ n).im) '' prongLeaf (2 * n) z).Subsingleton := by
      intro a ha b hb
      by_contra hne
      exact hfinite.not_infinite (hpre.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩)
    intro w hw
    exact hsub ⟨w, hw, rfl⟩ ⟨z, mem_prongLeaf (2 * n) hz, rfl⟩
  apply Subset.antisymm
  · apply (isPathConnected_prongLeaf (2 * n) hz).subset_pathComponentIn
      (mem_prongLeaf (2 * n) hz)
    intro w hw
    refine ⟨?_, hheight w hw⟩
    have := prongLeaf_subset (2 * n) z hw
    rwa [prongDomain_even] at this
  · apply pathComponentIn_mono
    intro w hw
    refine ⟨z ^ n, hzQ, w ^ n, hw.1, ?_, ?_, hw.2.symm⟩ <;>
      exact (pow_two_mul _ _).symm

end MCWDClassification.ProngedModels
