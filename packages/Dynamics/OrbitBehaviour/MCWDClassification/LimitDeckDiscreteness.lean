module
public import MCWDClassification.DeckTorsionFree
public import MCWDClassification.VanishingRadiusNondiscreteReduction
public import MCWDClassification.EssentiallyThickDiscreteLimit

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- Vanishing radii force a nondiscrete limit group. The first-exit
argument now uses proved torsion-freeness of the actual deck groups. -/
theorem limit_nondiscrete_of_vanishing_radius
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut))
    (hr : Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) :
    ¬ DiscreteTopology Γ :=
  L.limit_nondiscrete_of_vanishing_radius_of_torsionFree Γ hg
    (fun n => discDeckGroup_torsionFree (L.cover n)) hr

/-- The discreteness equivalence in Lemma 4.3, original line 786. -/
theorem limit_discrete_iff_essentiallyThick
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    DiscreteTopology Γ ↔ F.EssentiallyThick := by
  constructor
  · intro hd hthin
    exact L.limit_nondiscrete_of_vanishing_radius Γ hg
      ((L.essentiallyThin_iff_radius_tendsto_zero hs).1 hthin) hd
  · intro hthick
    exact L.limit_discrete_of_essentiallyThick hs hthick Γ hg

/-- Equivalent radius formulation of the discreteness clause in Lemma 4.3. -/
theorem limit_discrete_iff_radius_not_tendsto_zero
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z))
    (Γ : ClosedSubgroup DiscAut)
    (hg : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) (Γ : Set DiscAut)) :
    DiscreteTopology Γ ↔
      ¬ Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) := by
  rw [L.limit_discrete_iff_essentiallyThick hs Γ hg]
  exact not_congr (L.essentiallyThin_iff_radius_tendsto_zero hs)
end MCWDClassification.PreferredDiscLift
