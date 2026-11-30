module
public import MCWDClassification.Prop52ExpandingAnnulusOmittedLimits
public import MCWDClassification.Prop52PuncturedFiniteChartConvergence
public import MCWDClassification.AnnulusBoundaryCollars

/-! Injectivity passes to a nonconstant finite limit on expanding annuli.
Every finite collection of marked points is enclosed in one fixed annulus,
where the existing Tau Ceti Hurwitz theorem applies. -/
@[expose] public section
open Set Filter Metric Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A nonconstant complex locally uniform limit of univalent maps on
expanding annuli is injective on the entire punctured plane. -/
theorem injective_limit_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n) (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (g : ({0}ᶜ : Set ℂ) → ℂ)
    (hconv : TendstoLocallyUniformly (fun n (z : ({0}ᶜ : Set ℂ)) => f n z) g atTop)
    (hnc : ∀ p : ℂ, ¬ ∀ z, g z = p) : Injective g := by
  classical
  let c : ({0}ᶜ : Set ℂ) := ⟨1, by simp⟩
  obtain ⟨d, hd⟩ := not_forall.mp (hnc (g c))
  let G : ℂ → ℂ := fun z => if hz : z ≠ 0 then g ⟨z, hz⟩ else 0
  have hGz (z : ({0}ᶜ : Set ℂ)) : G z = g z := by
    dsimp only [G]
    split_ifs with hz
    · rfl
    · exact (hz z.2).elim
  have hGc : G ∘ (Subtype.val : ({0}ᶜ : Set ℂ) → ℂ) = g := funext hGz
  have hFG : TendstoLocallyUniformlyOn f G atTop ({0}ᶜ : Set ℂ) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hGc]
    exact hconv
  intro x y hxy
  let K : Set ℂ := {(x : ℂ), (y : ℂ), (c : ℂ), (d : ℂ)}
  have hK : IsCompact K := (toFinite K).isCompact
  have hKne : K.Nonempty := ⟨x, by simp [K]⟩
  have hKzero : ∀ w ∈ K, w ≠ 0 := by
    intro w hw
    simp only [K, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact x.2
    · exact y.2
    · exact c.2
    · exact d.2
  obtain ⟨wlo, hwlo, hlo⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  obtain ⟨whi, hwhi, hhi⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let l := ‖wlo‖ / 2
  let u := ‖whi‖ + 1
  have hlo₀ : 0 < ‖wlo‖ := norm_pos_iff.mpr (hKzero wlo hwlo)
  have hl : 0 < l := half_pos hlo₀
  have hu : 0 < u := by dsimp [u]; positivity
  let U : Set ℂ := {w | l < ‖w‖ ∧ ‖w‖ < u}
  have hKU : K ⊆ U := by
    intro w hw
    have h₁ : ‖wlo‖ ≤ ‖w‖ := hlo hw
    have h₂ : ‖w‖ ≤ ‖whi‖ := hhi hw
    change ‖wlo‖ / 2 < ‖w‖ ∧ ‖w‖ < ‖whi‖ + 1
    constructor <;> linarith
  have hUD : U ⊆ ({0}ᶜ : Set ℂ) := fun w hw => norm_pos_iff.mp (hl.trans hw.1)
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hev : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) U ∧ InjOn (f n) U := by
    filter_upwards [(tendsto_order.mp hat).2 l hl,
      hbt.eventually (eventually_gt_atTop u)] with n hn hn'
    have hs : U ⊆ {w | r n < ‖w‖ ∧ ‖w‖ < R n} :=
      fun w hw => ⟨(hr n).trans (hn.trans hw.1), hw.2.trans (hn'.trans (hR n))⟩
    exact ⟨(hf n).mono hs, (hi n).mono hs⟩
  have hinj : InjOn G U := (TauCeti.hurwitz_injOn hUo
    (isPreconnected_round_annulus l u hl hu) (hev.mono fun _ h => h.1)
    (hFG.mono hUD) (hev.mono fun _ h => h.2)).resolve_right (by
      intro hc
      obtain ⟨p, hp⟩ := hc
      apply hd
      calc
        g d = G d := (hGz d).symm
        _ = p := hp _ (hKU (by simp [K]))
        _ = G c := (hp _ (hKU (by simp [K]))).symm
        _ = g c := hGz c)
  apply Subtype.ext
  apply hinj (hKU (by simp [K])) (hKU (by simp [K]))
  simpa only [hGz] using hxy

end MCWDClassification

