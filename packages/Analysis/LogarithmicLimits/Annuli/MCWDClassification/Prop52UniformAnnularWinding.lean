module
public import MCWDClassification.Prop52AnnularLimitWinding
public import Mathlib.Analysis.SpecificLimits.Basic

/-! The large-annulus nonzero-index step in the same normal-family proof.
The index is derived from normalized separated maps, not assumed. -/
@[expose] public section
open Set Filter Metric Function Complex OnePoint Topology unitInterval
open scoped Topology
noncomputable section
namespace MCWDClassification
open RiemannDynamics

/-- The actual unit circle regarded as a subset of the punctured plane
is compact, and its complex image is exactly the usual unit sphere. -/
theorem punctured_unit_circle_compact_image :
    IsCompact {z : ({0}ᶜ : Set ℂ) | ‖(z : ℂ)‖ = 1} ∧
      (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) '' {z | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 1 := by
  have he : (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) '' {z | ‖(z : ℂ)‖ = 1} = sphere (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change ‖(z : ℂ)‖ = 1 at hz
      simpa only [mem_sphere, dist_zero_right] using hz
    · intro hw
      have hwn : ‖w‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hw
      exact ⟨⟨w, norm_ne_zero_iff.mp (by rw [hwn]; norm_num)⟩, hwn, rfl⟩
  exact ⟨IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [he]; exact isCompact_sphere _ _), he⟩

/-- There is one source size for which EVERY normalized separated univalent
annular map has nonzero core winding. This is the needed large-modulus
consequence of RD winding stability and the actual annular classification. -/
theorem exists_uniform_annular_nonzero_core_winding :
    ∃ M : ℝ, 4 < M ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      InjOn f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} →
      (∀ z, 1/M < ‖z‖ → ‖z‖ < M → f z ≠ 0) → f 1 = 1 →
      (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) →
      ∀ γ : C(I, ℂ), (∀ t, γ t = f (Complex.exp (2*Real.pi*Complex.I*(t : ℝ)))) →
        windingNumber γ 0 ≠ 0 := by
  classical
  let K : Set ({0}ᶜ : Set ℂ) := {z | ‖(z : ℂ)‖ = 1}
  have hK : IsCompact K := punctured_unit_circle_compact_image.1
  have hKne : K.Nonempty := ⟨⟨1, by simp⟩, by simp [K]⟩
  have himage (f : ℂ → ℂ) : ((fun z : ({0}ᶜ : Set ℂ) => f z) '' K) =
      f '' sphere (0 : ℂ) 1 := by
    rw [← punctured_unit_circle_compact_image.2, image_image]
  by_contra h
  have hbad : ∀ M : ℝ, 4 < M → ∃ (f : ℂ → ℂ) (γ : C(I, ℂ)),
      (DifferentiableOn ℂ f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
       InjOn f {z | 1/M < ‖z‖ ∧ ‖z‖ < M} ∧
       (∀ z, 1/M < ‖z‖ → ‖z‖ < M → f z ≠ 0) ∧ f 1 = 1 ∧
       (0 : ℂ) ∈ TauCeti.filledHull (f '' sphere (0 : ℂ) 1) ∧
       (∀ t, γ t = f (Complex.exp (2*Real.pi*Complex.I*(t : ℝ))))) ∧
      windingNumber γ 0 = 0 := by
    intro M hM
    by_contra hh
    apply h
    refine ⟨M, hM, ?_⟩
    intro f hf hi hne hnorm hsep γ hmodel hzero
    exact hh ⟨f, γ, ⟨hf, hi, hne, hnorm, hsep, hmodel⟩, hzero⟩
  let m : ℕ → ℝ := fun n => (n : ℝ)+5
  have hm : ∀ n, 4 < m n := fun n => by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose f γ hprop hzero using fun n => hbad (m n) (hm n)
  let r : ℕ → ℝ := fun n => 1/m n
  let a : ℕ → ℝ := fun n => 2/m n
  let b : ℕ → ℝ := fun n => m n/2
  have hmp : ∀ n, 0 < m n := fun n => lt_trans (by norm_num) (hm n)
  have hra : ∀ n, r n < a n := fun n =>
    (div_lt_div_iff_of_pos_right (hmp n)).mpr (by norm_num)
  have hap : ∀ n, 0 < a n := fun n => div_pos (by norm_num) (hmp n)
  have hab : ∀ n, a n ≤ b n := by
    intro n
    change 2/m n ≤ m n/2
    apply (div_le_div_iff₀ (hmp n) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith [hm n]
  have hbR : ∀ n, b n < m n := fun n => by dsimp [b]; linarith [hmp n]
  have hmt : Tendsto m atTop atTop := tendsto_atTop_add_const_right atTop 5 tendsto_natCast_atTop_atTop
  have hat : Tendsto a atTop (𝓝 0) := hmt.const_div_atTop 2
  have hbt : Tendsto b atTop atTop := hmt.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  obtain ⟨φ, g, hφ, hconv⟩ := exists_spherical_limit_expanding_annuli
    f r a b m hra hap hab hbR hat hbt
    (fun n => (hprop n).1) (fun n => (hprop n).2.1) (fun n => (hprop n).2.2.1)
  have hclass := normalized_spherical_limit_expanding_annuli
    (fun n => f (φ n)) (fun n => r (φ n)) (fun n => a (φ n))
    (fun n => b (φ n)) (fun n => m (φ n))
    (fun n => hra (φ n)) (fun n => hbR (φ n))
    (hat.comp hφ.tendsto_atTop) (hbt.comp hφ.tendsto_atTop)
    (fun n => (hprop (φ n)).1) (fun n => (hprop (φ n)).2.1)
    (fun n => (hprop (φ n)).2.2.1) (fun n => (hprop (φ n)).2.2.2.1)
    g hconv hK hKne (.of_forall fun n => by
      rw [himage]
      exact (hprop (φ n)).2.2.2.2.1)
  have hevent := eventually_winding_one_or_neg_one_of_classified_limit g hconv hclass
    (fun n => γ (φ n)) (fun n => (hprop (φ n)).2.2.2.2.2)
  rcases hevent with hevent | hevent
  · obtain ⟨n, hn⟩ := hevent.exists
    rw [hzero (φ n)] at hn
    norm_num at hn
  · obtain ⟨n, hn⟩ := hevent.exists
    rw [hzero (φ n)] at hn
    norm_num at hn

end MCWDClassification

