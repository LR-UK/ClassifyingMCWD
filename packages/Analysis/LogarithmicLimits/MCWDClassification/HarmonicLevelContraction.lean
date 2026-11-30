module
public import MCWDClassification.ClosedDiscGroupOrbits
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The actual harmonic level relation equals contraction of pairs downstairs,
using geometric convergence of the preferred deck groups and limit maps. -/
theorem PreferredDiscLift.level_eq_iff_orbitDistance_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map 0 n) G atTop)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (u : F.U 0 → ℝ)
    (hlevels : ∀ a b, u ((L.cover 0).projection a) = u ((L.cover 0).projection b) ↔
      ∃ γ : H, γ.val.val (G a) = G b) (x y : F.U 0) :
    u x = u y ↔ Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
  obtain ⟨a, rfl⟩ := (L.cover 0).surjective x
  obtain ⟨b, rfl⟩ := (L.cover 0).surjective y
  have ht (v : unitDisc) :=
    (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ v)
  have hd := orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit F
    ((L.cover 0).projection a) ((L.cover 0).projection b) L.cover
    (fun n => liftedDiscIterate L.map 0 n a)
    (fun n => liftedDiscIterate L.map 0 n b) (G a) (G b)
    (fun n => L.lifted_orbit_projects n a)
    (fun n => L.lifted_orbit_projects n b) (ht a) (ht b) H hgroups
  exact eq_comm.trans ((hlevels b a).trans hd.symm)

/-- Connected components of levels are contracting when equal levels
characterize zero limiting distance. No identification of disconnected
components of a level is made. -/
theorem levelComponents_contract (F : HyperbolicSystem) (u : F.U 0 → ℝ)
    (hu : ∀ x y, u x = u y →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)) :
    ∀ a x y, x ∈ levelComponent u a → y ∈ levelComponent u a →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
  intro a x y hx hy
  exact hu x y ((levelComponent_subset u a hx).trans (levelComponent_subset u a hy).symm)

/-- An analytic foliation by these connected level components satisfies
the contracting-leaf distance clause of Definition 1.7. -/
theorem foliation_contracts_of_level_components
    (F : HyperbolicSystem) (u : F.U 0 → ℝ) (C : SingularAnalyticFoliation (F.U 0))
    (hC : ∀ a, C.leaf a = levelComponent u a)
    (hu : ∀ x y, u x = u y →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)) :
    ∀ a x y, x ∈ C.leaf a → y ∈ C.leaf a →
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) := by
  intro a x y hx hy
  exact levelComponents_contract F u hu a x y (hC a ▸ hx) (hC a ▸ hy)

end MCWDClassification
