module
public import MCWDClassification.BlaschkeModelCriticalPoint
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification

/-- Properness lets one put the whole inverse image of a small closed
target disc inside any open neighbourhood of its central fibre. Reuses
Mathlib's closed-map kernel-image theorem. -/
theorem exists_closed_disc_preimage_subset_of_proper
    (f : ball (0 : ℂ) 1 → ball (0 : ℂ) 1) (hp : IsProperMap f)
    (v : ball (0 : ℂ) 1) (V : Set (ball (0 : ℂ) 1)) (hV : IsOpen V)
    (hfibre : ∀ x, f x = v → x ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall (v : ℂ) ε ⊆ ball 0 1 ∧
      ∀ x, (f x : ℂ) ∈ closedBall (v : ℂ) ε → x ∈ V := by
  have hk : IsOpen (kernImage f V) :=
    isClosedMap_iff_kernImage.mp hp.isClosedMap hV
  have hv : v ∈ kernImage f V := fun x hx => hfibre x hx
  have hplane : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' kernImage f V) :=
    isOpen_ball.isOpenMap_subtype_val _ hk
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hplane v ⟨v, hv, rfl⟩
  have hs : closedBall (v : ℂ) (δ / 2) ⊆
      (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' kernImage f V :=
    fun z hz => hball ((mem_closedBall.mp hz).trans_lt (half_lt_self hδ))
  refine ⟨δ / 2, half_pos hδ, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := hs hz
    exact w.property
  · intro x hx
    obtain ⟨w, hw, he⟩ := hs hx
    apply hw
    exact Subtype.ext he.symm

/-- The whole small critical-value preimage stays in a chosen coordinate
neighbourhood of the unique critical point, not merely its component. -/
theorem exists_model_critical_preimage_subset
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {V : Set ℂ} (hV : IsOpen V) (hcV : (modelBlaschkeCritical a : ℂ) ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ⊆ ball 0 1 ∧
      ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹'
        closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε ⊆ V := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  let c : ball (0 : ℂ) 1 := ⟨(modelBlaschkeCritical a : ℂ),
    mem_ball_zero_iff.mpr (modelBlaschkeCritical_norm_lt_one ha ha1)⟩
  let F := (modelBlaschke a haa).discMap
  let v := F c
  have hvc : (v : ℂ) = modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) :=
    modelBlaschke_eval a haa _
  obtain ⟨ε, hε, hεD, hεV⟩ := exists_closed_disc_preimage_subset_of_proper
    F (modelBlaschke_isProperMap a haa) v
    ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' V)
    (hV.preimage continuous_subtype_val) (by
      intro x hx
      have he := congrArg Subtype.val hx
      change (modelBlaschke a haa).eval x = (modelBlaschke a haa).eval c at he
      rw [modelBlaschke_eval, modelBlaschke_eval] at he
      have hxc := (modelBlaschkeCritical_fibre ha ha1
        (mem_ball_zero_iff.mp x.property).le).mp he
      change (x : ℂ) ∈ V
      rw [hxc]
      exact hcV)
  refine ⟨ε, hε, ?_, ?_⟩
  · simpa only [hvc] using hεD
  · rintro z ⟨hz, hzf⟩
    change modelBlaschkeEval a z ∈
      closedBall (modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)) ε at hzf
    apply hεV (⟨z, hz⟩ : ball (0 : ℂ) 1)
    simpa only [F, FunctionTheory.FiniteBlaschkeProduct.coe_discMap,
      modelBlaschke_eval, hvc] using hzf

end MCWDClassification
