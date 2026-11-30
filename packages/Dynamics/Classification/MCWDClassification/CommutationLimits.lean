module
public import MCWDClassification.EventualGeometricLimits
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Commutation passes to limits of eventually commuting approximations. -/
theorem commute_of_tendsto_eventually {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {u v : ℕ → G} {a b : G}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hc : ∀ᶠ n in atTop, Commute (u n) (v n)) : Commute a b := by
  have heq : (fun n => v n * u n) =ᶠ[atTop] (fun n => u n * v n) :=
    hc.mono (fun _ h => h.eq.symm)
  exact tendsto_nhds_unique (hu.mul hv) ((hv.mul hu).congr' heq)

/-- Geometric limits of eventually abelian subgroups are abelian. This is
used only after the approximating subgroup classification is proved. -/
theorem geometric_limit_commute_of_eventually_commuting_groups
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : ℕ → Subgroup G) (D : Set G)
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set G)) D)
    (hc : ∀ᶠ n in atTop, ∀ e f : H n, Commute e.val f.val)
    (a b : G) (ha : a ∈ D) (hb : b ∈ D) : Commute a b := by
  have hh := (eventuallyGeometricallyConverges_subgroups_iff H D).mp hlim
  obtain ⟨u, hu, htu⟩ := hh.2 a ha
  obtain ⟨v, hv, htv⟩ := hh.2 b hb
  exact commute_of_tendsto_eventually htu htv
    (hc.mono (fun n h => h ⟨u n, hu n⟩ ⟨v n, hv n⟩))

/-- Algebraically convergent representations inherit commutation of any
fixed pair of words from eventual commutation in their image groups. -/
theorem algebraic_limit_commute_of_eventually_commuting_images
    {A G : Type*} [Group A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G]
    (ρ : ℕ → A →* G) (ρLimit : A →* G)
    (hlim : ∀ w, Tendsto (fun n => ρ n w) atTop (𝓝 (ρLimit w)))
    (hc : ∀ᶠ n in atTop, ∀ e f : (ρ n).range, Commute e.val f.val)
    (u v : A) : Commute (ρLimit u) (ρLimit v) := by
  apply commute_of_tendsto_eventually (hlim u) (hlim v)
  exact hc.mono (fun n h => h ⟨ρ n u, ⟨u, rfl⟩⟩ ⟨ρ n v, ⟨v, rfl⟩⟩)

end MCWDClassification
