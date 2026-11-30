module
public import MCWDClassification.TranslatedArcConnectedUnion
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Two consecutive affine-coordinate arcs cover a local horizontal slice
at every point of the first arc except its initial endpoint. -/
theorem adjacent_translated_arcs_local_slice
    {X : Type*} [TopologicalSpace X]
    (P : ℤ → Icc (0 : ℝ) 1 → X) (q : X → ℂ) (hq : Continuous q)
    (c : ℂ) (t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + (((n : ℝ) + (s : ℝ)) * t : ℝ))
    (n : ℤ) (U : Set X) (hU : IsOpen U) (hi : InjOn q U)
    (hPU : ∀ s, P n s ∈ U) (hnext : ∀ s, P (n + 1) s ∈ U)
    (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) :
    ∃ V : Set X, IsOpen V ∧ P n s ∈ V ∧
      {x | (q x).im = (q (P n s)).im} ∩ V ⊆ range (P n) ∪ range (P (n + 1)) := by
  let Q : X → ℝ := fun x => ((q x).re - c.re) / t
  have hQ : Continuous Q := ((Complex.continuous_re.comp hq).sub continuous_const).div_const t
  have hQP (m : ℤ) (v : Icc (0 : ℝ) 1) : Q (P m v) = (m : ℝ) + (v : ℝ) := by
    dsimp [Q]
    rw [hcoord]
    simp only [Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
    exact mul_div_cancel_right₀ _ ht
  have hrecover (x : X) : (q x).re = c.re + Q x * t := by
    dsimp [Q]
    rw [div_mul_cancel₀ _ ht]
    ring
  let V := U ∩ Q ⁻¹' Ioo (n : ℝ) ((n : ℝ) + 2)
  refine ⟨V, hU.inter (isOpen_Ioo.preimage hQ), ⟨hPU s, ?_⟩, ?_⟩
  · change (n : ℝ) < Q (P n s) ∧ Q (P n s) < (n : ℝ) + 2
    rw [hQP]
    constructor <;> linarith [s.property.2]
  · rintro x ⟨hxlevel, hxU, hxQ⟩
    change (q x).im = (q (P n s)).im at hxlevel
    have hxim : (q x).im = c.im := by
      rw [hcoord] at hxlevel
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hxlevel
    have hxlo : (n : ℝ) < Q x := hxQ.1
    have hxhi : Q x < (n : ℝ) + 2 := hxQ.2
    by_cases hle : Q x ≤ (n : ℝ) + 1
    · let v : Icc (0 : ℝ) 1 := ⟨Q x - (n : ℝ), by constructor <;> linarith⟩
      have hv : Q (P n v) = Q x := by rw [hQP]; dsimp [v]; ring
      have heq : P n v = x := by
        apply hi (hPU v) hxU
        apply Complex.ext
        · rw [hrecover (P n v), hv, ← hrecover x]
        · rw [hcoord]; simpa using hxim.symm
      exact Or.inl ⟨v, heq⟩
    · let v : Icc (0 : ℝ) 1 := ⟨Q x - ((n : ℝ) + 1), by constructor <;> linarith⟩
      have hv : Q (P (n + 1) v) = Q x := by rw [hQP]; dsimp [v]; push_cast; ring
      have heq : P (n + 1) v = x := by
        apply hi (hnext v) hxU
        apply Complex.ext
        · rw [hrecover (P (n + 1) v), hv, ← hrecover x]
        · rw [hcoord]; simpa using hxim.symm
      exact Or.inr ⟨v, heq⟩

/-- Endpoint gluing supplies the missing initial-endpoint neighbourhood.
Thus coordinate neighbourhoods containing each adjacent pair give local
level coverage at every point of the translated union. -/
theorem translated_arcs_local_level_coverage
    {X : Type*} [TopologicalSpace X]
    (P : ℤ → Icc (0 : ℝ) 1 → X)
    (hjoin : ∀ n, P n ⟨1, by simp⟩ = P (n + 1) ⟨0, by simp⟩)
    (q : X → ℂ) (hq : Continuous q) (c : ℂ) (t : ℝ) (ht : t ≠ 0)
    (hcoord : ∀ n s, q (P n s) = c + (((n : ℝ) + (s : ℝ)) * t : ℝ))
    (hregions : ∀ n, ∃ U : Set X, IsOpen U ∧ InjOn q U ∧
      (∀ s, P n s ∈ U) ∧ (∀ s, P (n + 1) s ∈ U)) :
    ∀ n s, ∃ V : Set X, IsOpen V ∧ P n s ∈ V ∧
      {x | (q x).im = (q (P n s)).im} ∩ V ⊆ ⋃ m, range (P m) := by
  have hpos (n : ℤ) (s : Icc (0 : ℝ) 1) (hs : 0 < (s : ℝ)) :
      ∃ V : Set X, IsOpen V ∧ P n s ∈ V ∧
        {x | (q x).im = (q (P n s)).im} ∩ V ⊆ ⋃ m, range (P m) := by
    obtain ⟨U, hU, hi, hPU, hnU⟩ := hregions n
    obtain ⟨V, hV, hx, hsub⟩ := adjacent_translated_arcs_local_slice P q hq c t ht hcoord
      n U hU hi hPU hnU s hs
    refine ⟨V, hV, hx, hsub.trans ?_⟩
    exact union_subset (subset_iUnion (fun m => range (P m)) n)
      (subset_iUnion (fun m => range (P m)) (n + 1))
  intro n s
  by_cases hs : 0 < (s : ℝ)
  · exact hpos n s hs
  · have hs0 : s = ⟨0, by simp⟩ := Subtype.ext (by linarith [s.property.1])
    have heq : P (n - 1) ⟨1, by simp⟩ = P n s := by simpa [hs0] using hjoin (n - 1)
    simpa only [heq] using hpos (n - 1) ⟨1, by simp⟩ (by norm_num)

end MCWDClassification
