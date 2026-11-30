module
public import MCWDClassification.Prop52CompactTargetSelection
public import MCWDClassification.Prop52RadialClamp

/-! Actual spherical compactness for univalent maps on expanding annuli.
The radial clamping data below are explicit continuous selection devices.
No nonconstant-limit or annular inscription conclusion is assumed. -/
@[expose] public section
open Set Filter Function Complex OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains

/-- A finite tail of maps which agrees locally with a normal family is
normal at the point. -/
theorem isNormalAt_range_of_tail_local_agreement {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {F G : ℕ → X → Y} {x : X}
    (N : ℕ) (hN : IsNormalAt (range (fun n => G (n + N))) x)
    {U : Set X} (hU : U ∈ 𝓝 x)
    (heq : ∀ n, U.EqOn (G (n + N)) (F (n + N))) :
    IsNormalAt (range F) x := by
  apply isNormalAt_range_of_tail N
  obtain ⟨V, hV, hNV⟩ := hN
  refine ⟨V ∩ U, inter_mem hV hU, ?_⟩
  apply (hNV.mono inter_subset_left).of_forall_exists_eqOn
  rintro g ⟨n, rfl⟩
  exact ⟨G (n + N), mem_range_self _, fun y hy => heq n hy.2⟩

/-- Explicit radial extensions of holomorphic univalent nonvanishing maps
on expanding open annuli form a locally normal family on the punctured
plane. The clamping radii tend to the two missing ends. -/
theorem isNormalAt_radial_extensions_expanding_annuli
    (f : ℕ → ℂ → ℂ) (r a b R : ℕ → ℝ)
    (hr : ∀ n, r n < a n)
    (hR : ∀ n, b n < R n)
    (hat : Tendsto a atTop (𝓝 0)) (hbt : Tendsto b atTop atTop)
    (hf : ∀ n, DifferentiableOn ℂ (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hi : ∀ n, InjOn (f n) {z | r n < ‖z‖ ∧ ‖z‖ < R n})
    (hne : ∀ n z, r n < ‖z‖ → ‖z‖ < R n → f n z ≠ 0)
    (z : ({0}ᶜ : Set ℂ)) :
    IsNormalAt (range (fun (n : ℕ) (x : ({0}ᶜ : Set ℂ)) =>
      ((f n (puncturedRadialClamp (a n) (b n) x) : ℂ) : ℂ̂))) z := by
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.2
  let l := ‖(z : ℂ)‖ / 2
  let u := ‖(z : ℂ)‖ + 1
  have hl : 0 < l := by dsimp [l]; positivity
  have hbounds : ∀ᶠ n in atTop, a n < l ∧ u < b n :=
    ((tendsto_order.mp hat).2 l hl).and (hbt.eventually (eventually_gt_atTop u))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbounds
  let U : Set ℂ := {w | l < ‖w‖ ∧ ‖w‖ < u}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : (z : ℂ) ∈ U := by dsimp [U, l, u]; constructor <;> linarith
  have hsub (n : ℕ) : U ⊆ {w | r (n+N) < ‖w‖ ∧ ‖w‖ < R (n+N)} := by
    intro w hw
    have hn := hN (n+N) (by omega)
    exact ⟨(hr _).trans (hn.1.trans hw.1), hw.2.trans (hn.2.trans (hR _))⟩
  have hraw : IsNormalAt (range (fun n w => ((f (n+N) w : ℂ) : ℂ̂))) (z : ℂ) := by
    apply isNormalAt_of_univalent_one_omitted_value hUo
    · rintro _ ⟨n, rfl⟩
      exact ((hf _).mono (hsub n)).sphereHolomorphicOn hUo
    · rintro _ ⟨n, rfl⟩ x hx y hy he
      exact hi _ (hsub n hx) (hsub n hy) (OnePoint.coe_injective he)
    · rintro _ ⟨n, rfl⟩ w hw
      exact ⟨by simpa using hne (n+N) w (hsub n hw).1 (hsub n hw).2,
        OnePoint.coe_ne_infty _⟩
    · exact hzU
  have hpull := isNormalAt_range_comp continuous_subtype_val hraw
  apply isNormalAt_range_of_tail_local_agreement
    (G := fun n (w : ({0}ᶜ : Set ℂ)) => ((f n (w : ℂ) : ℂ) : ℂ̂)) N hpull
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hUo.mem_nhds hzU))
  intro n w hw
  have hn := hN (n+N) (by omega)
  dsimp only
  rw [puncturedRadialClamp_eq _ _ w (hn.1.le.trans hw.1.le) (hw.2.le.trans hn.2.le)]

end MCWDClassification






