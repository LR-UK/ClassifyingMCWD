module
public import MCWDClassification.CompactDiscDisplacement
public import MCWDClassification.InjectivityDisplacement
public import MCWDClassification.Systems

@[expose] public section
open Set Function Filter Topology
open scoped ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Final squeeze in Proposition 3.4. Nontrivial small deck maps and
bounded lifts imply vanishing injectivity radii. Their construction from
the initial orbit's radii is a separate preceding step of the proof. -/
theorem injectivityRadius_tendsto_zero_of_small_deck_maps
    (F : HyperbolicSystem) (nk : ℕ → ℕ)
    (p : ∀ n, DiscCover (F.U (nk n))) (e : ∀ n, discDeckGroup (p n))
    (hne : ∀ n, e n ≠ 1)
    (hzero : Tendsto (fun n => (e n).val.val discZero) atTop (𝓝 discZero))
    (x : ℕ → unitDisc) (R : ℝ)
    (hx : ∀ n, RiemannDynamics.hyperbolicDistDisk 0 (x n : ℂ) ≤ R) :
    Tendsto (fun n => injectivityRadius (p n) ((p n).projection (x n))) atTop (𝓝 0) := by
  have hd := disc_displacement_tendsto_zero_of_small_fixedPointFree
    (fun n => (e n).val) (fun n a => discDeckGroup_fixed_point_free (p n) (e n) (hne n) a)
    hzero x R hx
  have ht : Tendsto (fun n => ENNReal.ofReal
      (RiemannDynamics.hyperbolicDistDisk (x n : ℂ) ((e n).val.val (x n) : ℂ) / 2))
      atTop (𝓝 0) := by
    simpa only [zero_div, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd.div_const 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => bot_le) (fun n => injectivityRadius_le_half_deck_displacement
      (p n) (e n) (hne n) (x n))

end MCWDClassification
