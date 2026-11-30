module
public import MCWDClassification.BlaschkeModelFibreCardinality
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The actual local inverse charts at every noncritical model point. -/
theorem modelBlaschkeEval_localHomeomorph_regular
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsLocalHomeomorphOn (modelBlaschkeEval a)
      (ball (0 : ℂ) 1 \ {(modelBlaschkeCritical a : ℂ)}) := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  intro z hz
  have hd := (modelBlaschkeEval_deriv_ne_zero_iff ha ha1
    (mem_ball_zero_iff.mp hz.1).le).mpr hz.2
  have hf := modelBlaschkeEval_analyticOnNhd haa z (ball_subset_closedBall hz.1)
  have hs := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  exact ⟨hs.toOpenPartialHomeomorph (modelBlaschkeEval a),
    hs.mem_toOpenPartialHomeomorph_source, rfl⟩

/-- Away from its single critical value the actual degree-two family is a
covering. Reuses Mathlib's closed-map, finite-fibre covering theorem. -/
theorem modelBlaschke_disc_coveringOn_regular_values
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    let haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
    IsCoveringMapOn (modelBlaschke a haa).discMap
      {y : ball (0 : ℂ) 1 | (y : ℂ) ≠
        modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)} := by
  dsimp only
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  let F := (modelBlaschke a haa).discMap
  let S : Set (ball (0 : ℂ) 1) := {y | (y : ℂ) ≠
    modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)}
  have hinc : IsLocalHomeomorph (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hcomp : IsLocalHomeomorphOn
      (modelBlaschkeEval a ∘ (Subtype.val : ball (0 : ℂ) 1 → ℂ)) (F ⁻¹' S) := by
    apply (modelBlaschkeEval_localHomeomorph_regular ha ha1).comp
      (hinc.isLocalHomeomorphOn.mono (subset_univ _))
    intro x hx
    refine ⟨x.property, ?_⟩
    intro hxc
    apply hx
    change (modelBlaschke a haa).eval x = _
    rw [modelBlaschke_eval, hxc]
  have hfun : modelBlaschkeEval a ∘ (Subtype.val : ball (0 : ℂ) 1 → ℂ) =
      (Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ F := by
    funext x
    exact (modelBlaschke_eval a haa x).symm
  rw [hfun] at hcomp
  have hlocal : IsLocalHomeomorphOn F (F ⁻¹' S) :=
    hcomp.of_comp_left (hinc.isLocalHomeomorphOn.mono (subset_univ _))
      (fun x _ => (modelBlaschke a haa).continuous_discMap.continuousAt)
  exact (modelBlaschke_isProperMap a haa).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun y _ => modelBlaschke_disc_fibre_finite a haa y) hlocal

end MCWDClassification
