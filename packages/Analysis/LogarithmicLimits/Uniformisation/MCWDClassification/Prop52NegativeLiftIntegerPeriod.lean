module
public import MCWDClassification.Prop52ActualFullProjectionLog
public import MCWDClassification.Prop52RoundExponentialPreimages
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section
open Set Function Filter Metric Complex Topology
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The integer exponential period of an actual continuous lift is
constant throughout a connected translation-invariant domain. This is
covering uniqueness, with no nonzero/primitive/sign assertion hidden in it. -/
theorem prop52_negative_exponential_lift_integer_period
    (U : TopologicalSpace.Opens ℂ) (hUc : IsPreconnected (U : Set ℂ))
    (h0 : (0 : ℂ) ∈ U) (s t : ℝ) (ht : 0 < t)
    (hshift : ∀ ζ ∈ U, ζ+(s : ℂ) ∈ U)
    (p Φ : ℂ → ℂ) (hΦ : ContinuousOn Φ U)
    (hE : ∀ ζ ∈ U, translationExp t (-Φ ζ) = p ζ)
    (hp : ∀ ζ ∈ U, p (ζ+(s : ℂ)) = p ζ) :
    ∃ j : ℤ, ∀ ζ ∈ U, Φ (ζ+(s : ℂ)) = Φ ζ + ((j • t : ℝ) : ℂ) := by
  let : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  have hbase : translationExp t (-Φ ((s : ℂ))) = translationExp t (-Φ 0) := by
    rw [hE _ (by simpa only [zero_add] using hshift 0 h0), hE _ h0]
    simpa only [zero_add] using hp 0 h0
  obtain ⟨k, hk⟩ := (translationExp_eq_iff t ht.ne' _ _).mp hbase
  let j : ℤ := -k
  have hj0 : Φ (s : ℂ) = Φ 0 + ((j • t : ℝ) : ℂ) := by
    dsimp only [j]
    rw [neg_zsmul, Complex.ofReal_neg]
    linear_combination -hk
  let c : ℂ := -((2*Real.pi/t : ℝ) : ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (div_ne_zero Real.two_pi_pos.ne' ht.ne'))) Complex.I_ne_zero
  let shift : U → U := fun ζ => ⟨(ζ : ℂ)+(s : ℂ), hshift ζ ζ.property⟩
  have hshc : Continuous shift := (continuous_subtype_val.add_const _).subtype_mk _
  have hΦc : Continuous (fun ζ : U => Φ ζ) := hΦ.domRestrict
  let A : U → ℂ := fun ζ => c*Φ (shift ζ)
  let B : U → ℂ := fun ζ => c*(Φ ζ + ((j • t : ℝ) : ℂ))
  have hAc : Continuous A := continuous_const.mul (hΦc.comp hshc)
  have hBc : Continuous B := continuous_const.mul (hΦc.add_const _)
  have hexp (w : ℂ) : Complex.exp (c*w) = translationExp t (-w) := by
    rw [prop52_negative_exponential_eq]
    congr 1
    dsimp only [c]
    ring
  have hAB : A = B := by
    apply Complex.isCoveringMap_exp.eq_of_comp_eq hAc hBc ?_ ⟨0,h0⟩ ?_
    · funext ζ
      apply Subtype.ext
      change Complex.exp (A ζ) = Complex.exp (B ζ)
      change Complex.exp (c*Φ (shift ζ)) = Complex.exp (c*(Φ ζ+((j • t : ℝ) : ℂ)))
      rw [hexp, hexp, prop52_negative_exponential_periodic t ht.ne' (Φ ζ) j]
      exact (hE _ (shift ζ).property).trans ((hp ζ ζ.property).trans (hE _ ζ.property).symm)
    · change c*Φ ((0 : ℂ)+(s : ℂ)) = c*(Φ 0+((j • t : ℝ) : ℂ))
      rw [zero_add, hj0]
  refine ⟨j, ?_⟩
  intro ζ hζ
  exact mul_left_cancel₀ hc (congrFun hAB ⟨ζ,hζ⟩)
end MCWDClassification
