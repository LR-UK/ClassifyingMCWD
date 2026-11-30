module
public import MCWDClassification.Prop52ExpandingAnnulusSelection

/-! Subsequence extraction on the actual expanding annuli. Radial
corrections are eliminated from the final convergence statement. -/
@[expose] public section
open Set Filter Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Univalent nonvanishing holomorphic maps on annuli whose inner and
outer boundaries approach the two missing ends have an actual spherical
locally uniformly convergent subsequence on the punctured plane. -/
theorem exists_spherical_limit_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (ha : ∀ n, 0 < a n)
    (hab : ∀ n, a n ≤ b n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0) :
    ∃ (φ : ℕ → ℕ) (g : C(({0}ᶜ : Set ℂ), ℂ̂)), StrictMono φ ∧
      TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) =>
        ((f (φ n) z : ℂ) : ℂ̂)) g atTop := by
  let : LocallyCompactSpace ({0}ᶜ : Set ℂ) :=
    isClosed_singleton.isOpen_compl.locallyCompactSpace
  let F : ℕ → C(({0}ᶜ : Set ℂ), ℂ̂) := fun n =>
    ⟨fun z => ((f n (puncturedRadialClamp (a n) (b n) z) : ℂ) : ℂ̂),
      OnePoint.continuous_coe.comp (continuous_comp_puncturedRadialClamp
        (ha n).le (hab n) (hr n) (hR n) (hf n).continuousOn)⟩
  obtain ⟨φ, g, hφ, hg⟩ := exists_locallyUniform_subsequence_of_local_normality
    (F := F) (isNormalAt_radial_extensions_expanding_annuli
      f r a b R hr hR hat hbt hf hi hne)
  refine ⟨φ, g, hφ, ?_⟩
  intro V hV z
  obtain ⟨T, hT, hVT⟩ := hg V hV z
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2
  let l := ‖(z : ℂ)‖ / 2
  let u := ‖(z : ℂ)‖ + 1
  have hl : 0 < l := by dsimp [l]; positivity
  let U : Set ({0}ᶜ : Set ℂ) := {w | l < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ < u}
  have hU : U ∈ 𝓝 z := by
    apply ((isOpen_lt continuous_const continuous_subtype_val.norm).inter
      (isOpen_lt continuous_subtype_val.norm continuous_const)).mem_nhds
    change l < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < u
    dsimp [l, u]
    constructor <;> linarith
  have hn : ∀ᶠ n in atTop, a (φ n) < l ∧ u < b (φ n) :=
    hφ.tendsto_atTop.eventually (((tendsto_order.mp hat).2 l hl).and (hbt.eventually (eventually_gt_atTop u)))
  refine ⟨T ∩ U, inter_mem hT hU, ?_⟩
  filter_upwards [hVT, hn] with n hn hn'
  intro w hw
  have he : puncturedRadialClamp (a (φ n)) (b (φ n)) w = w :=
    puncturedRadialClamp_eq _ _ _ (hn'.1.le.trans hw.2.1.le)
      (hw.2.2.le.trans hn'.2.le)
  have h := hn w hw.1
  change (g w, ((f (φ n) (puncturedRadialClamp (a (φ n)) (b (φ n)) w) : ℂ) : ℂ̂)) ∈ V at h
  rwa [he] at h

end MCWDClassification


