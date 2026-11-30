module
public import MCWDClassification.CoverLoopBounds

@[expose] public section
open Set Function
open scoped Manifold unitInterval
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

omit [T1Space M] in
/-- A loop with a lift ending away from its initial point cannot be null-homotopic.
This is the covering-homotopy observation in the upper bound of Lemma 2.11. -/
theorem loop_nontrivial_of_lift_end_ne (p : DiscCover M) {a b : unitDisc}
    (Γ : Path a b) (hba : b ≠ a)
    (γ : Path (p.projection a) (p.projection a))
    (hΓ : ∀ t : I, p.projection (Γ t) = γ t) :
    ¬ γ.Homotopic (Path.refl (p.projection a)) := by
  intro h
  have hΓeq : Γ.toContinuousMap = p.covering.liftPath γ.toContinuousMap a γ.source :=
    (p.covering.eq_liftPath_iff' γ.source).mpr ⟨funext hΓ, Γ.source⟩
  have hc : p.covering.liftPath (Path.refl (p.projection a)).toContinuousMap a rfl =
      ContinuousMap.const I a := p.covering.liftPath_const rfl
  have hh := p.covering.liftPath_apply_one_eq_of_homotopicRel h a γ.source rfl
  rw [← hΓeq, hc] at hh
  change Γ 1 = a at hh
  rw [Γ.target] at hh
  exact hba hh

/-- Projection packages a path between two points in one fibre as a based loop. -/
def projectedLoop (p : DiscCover M) {a b : unitDisc} (Γ : Path a b)
    (hb : p.projection b = p.projection a) : Path (p.projection a) (p.projection a) where
  toFun t := p.projection (Γ t)
  continuous_toFun := p.continuous.comp Γ.continuous
  source' := by rw [Γ.source]
  target' := by rw [Γ.target, hb]

/-- Half the length of any path joining distinct points in one fibre bounds
the injectivity radius above. -/
theorem injectivityRadius_le_half_liftLength (p : DiscCover M) {a b : unitDisc}
    (Γ : Path a b) (hb : p.projection b = p.projection a) (hba : b ≠ a) :
    injectivityRadius p (p.projection a) ≤ discPathLength Γ / 2 := by
  let γ := projectedLoop p Γ hb
  have hγ := loop_nontrivial_of_lift_end_ne p Γ hba γ (fun _ => rfl)
  have hlen := hyperbolicPathLength_eq_of_lift p γ Γ (fun _ => rfl)
  simpa only [hlen] using injectivityRadius_le_loop p γ hγ

end MCWDClassification

