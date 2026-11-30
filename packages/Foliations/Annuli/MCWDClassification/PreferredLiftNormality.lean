module
public import MCWDClassification.PointedDiscNormality
public import MCWDClassification.PreferredLiftSystem

@[expose] public section
open Set Function Filter Metric
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- Preferred lifted iterates remain holomorphic and fix zero. -/
theorem pointed_lifted_iterate (L : PreferredDiscLift F z) (j n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (liftedDiscIterate L.map j n) ∧
      liftedDiscIterate L.map j n discZero = discZero := by
  induction n with
  | zero => exact ⟨mdifferentiable_id, rfl⟩
  | succ n ih =>
    constructor
    · exact (L.holomorphic (j + n)).comp ih.1
    · change L.map (j + n) (liftedDiscIterate L.map j n discZero) = discZero
      rw [ih.2, L.map_zero]

/-- Nonemptiness of each family of limit functions in Lemma 4.1,
obtained by the manuscript's Montel argument. This does not yet assert
uniqueness, convergence of the full sequence, or the derivative limits. -/
theorem exists_lifted_iterate_limit (L : PreferredDiscLift F z) (j : ℕ) :
    ∃ (k : ℕ → ℕ) (G : ℂ → ℂ), StrictMono k ∧
      TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (liftedDiscIterate L.map j (k n) u : ℂ)))
        G atTop (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧
      MapsTo G (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ G 0 = 0 := by
  exact pointed_discMaps_subsequence (fun n => liftedDiscIterate L.map j n)
    (fun n => (L.pointed_lifted_iterate j n).1)
    (fun n => (L.pointed_lifted_iterate j n).2)

end PreferredDiscLift
end MCWDClassification
