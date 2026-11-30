module
public import MCWDClassification.SmallDeckRadiusLimit
public import MCWDClassification.NontrivialLifts

@[expose] public section
open Set Function Filter Topology
open scoped ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/--Source: source/MCWD.pdf.                    
                                                                       
                                                                         
                         -/
theorem exists_small_deck_maps_of_radius_tendsto_zero
    (F : HyperbolicSystem) (nk : ℕ → ℕ) (p : ∀ n, DiscCover (F.U (nk n)))
    (hnot : ∀ n, ¬ SimplyConnectedSpace (F.U (nk n)))
    (hz : Tendsto (fun n => injectivityRadius (p n) ((p n).projection discZero))
      atTop (𝓝 0)) :
    ∃ e : ∀ n, discDeckGroup (p n), (∀ n, e n ≠ 1) ∧
      Tendsto (fun n => (e n).val.val discZero) atTop (𝓝 discZero) := by
  choose b hb hneq hpos hmin using fun n =>
    exists_minimising_nontrivial_lift (p n) (hnot n) discZero
  have hr (n : ℕ) : injectivityRadius (p n) ((p n).projection discZero) =
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ) / 2) :=
    lemma_2_11 (p n) (hnot n) _ rfl (b n) (hb n) (hneq n) (hmin n)
  have heq (n : ℕ) : (injectivityRadius (p n) ((p n).projection discZero)).toReal =
      RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ) / 2 := by
    rw [hr, ENNReal.toReal_ofReal (div_nonneg
      (RiemannDynamics.hyperbolicDistDisk_nonneg _ _) (by norm_num))]
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  simp only [Function.comp_def, heq, ENNReal.toReal_zero] at ht
  have hd : Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk 0 (b n : ℂ))
      atTop (𝓝 0) := by
    simpa using ht.mul_const 2
  have hbconv : Tendsto b atTop (𝓝 discZero) := by
    let : MetricSpace unitDisc := discMetricSpace
    let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
    apply tendsto_iff_dist_tendsto_zero.mpr
    change Tendsto (fun n => RiemannDynamics.hyperbolicDistDisk (b n : ℂ) 0) atTop (𝓝 0)
    simpa only [RiemannDynamics.hyperbolicDistDisk_comm] using hd
  choose e he using fun n => exists_discDeckGroup_element (p n) discZero (b n) (hb n).symm
  refine ⟨e, ?_, ?_⟩
  · intro n hn
    apply hneq n
    rw [← he n, hn]
    rfl
  · have hefun : (fun n => (e n).val.val discZero) = b := funext he
    rw [hefun]
    exact hbconv

end MCWDClassification
