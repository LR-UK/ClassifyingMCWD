module
public import MCWDClassification.Prop52ConstructedCoordinateData
public import MCWDClassification.SmallDiscAutomorphisms
public import MCWDClassification.FuchsianCommutingNeighborhood
public import MCWDClassification.DeckTorsionFree

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The existing compactness/Hurwitz argument also applies at two moving
points tending to0, allowing identity terms in the sequence. This is needed
for possible identifications on the small real fundamental segment. -/
theorem prop52_discAut_tendsto_one_of_moving_points
    (e : ℕ → DiscAut) (x : ℕ → unitDisc)
    (hx : Tendsto x atTop (𝓝 discZero))
    (hy : Tendsto (fun n => (e n).val (x n)) atTop (𝓝 discZero))
    (hfree : ∀ n, e n ≠ 1 → ∀ a, (e n).val a ≠ a) :
    Tendsto e atTop (𝓝 1) := by
  rw [Filter.tendsto_def]
  intro S hS
  by_contra hnot
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hnot)
  have hne (n : ℕ) : e (k n) ≠ 1 := by
    intro heq
    exact hbad n (heq ▸ mem_of_mem_nhds hS)
  obtain ⟨g, j, hj, he⟩ := discAut_tendsto_subseq_of_moving_point_images
    (e ∘ k) (x ∘ k) discZero discZero (hx.comp hk.tendsto_atTop)
    (hy.comp hk.tendsto_atTop)
  have hx' := hx.comp (hk.comp hj).tendsto_atTop
  have hy' := hy.comp (hk.comp hj).tendsto_atTop
  have hpair : Tendsto (fun n => (((e ∘ k) ∘ j) n, (x ∘ k ∘ j) n)) atTop (𝓝 (g, discZero)) := by
    rw [nhds_prod_eq]
    exact he.prodMk hx'
  have hval := (continuous_discAut_apply.tendsto (g, discZero)).comp hpair
  have hzero : g.val discZero = discZero := tendsto_nhds_unique hval hy'
  have hg : g = 1 := discAut_limit_eq_one_of_fixed_point ((e ∘ k) ∘ j) g he
    (fun n a => hfree (k (j n)) (hne (j n)) a) discZero hzero
  rw [hg] at he
  obtain ⟨n, hn⟩ := (he.eventually hS).exists
  exact hbad (j n) hn

namespace PreferredDiscLift.Prop52FullCoordinateData

/-- Actual deck corrections identifying points whose lifts tend to0 are
small, including corrections which are already identity. -/
theorem deck_corrections_tendsto_one
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (e : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (x : ℕ → unitDisc)
    (hx : Tendsto x atTop (𝓝 discZero))
    (hy : Tendsto (fun n => (e n).val.val (x n)) atTop (𝓝 discZero)) :
    Tendsto (fun n => (e n).val) atTop (𝓝 1) := by
  apply prop52_discAut_tendsto_one_of_moving_points (fun n => (e n).val) x hx hy
  intro n hne a
  exact discDeckGroup_fixed_point_free (P.cover (n + A.cutoff)) (e n)
    (fun heq => hne (congrArg Subtype.val heq)) a

/-- The previously proved uniform Fuchsian commutation neighbourhood applies
to actual small corrections and the SAME constructed minimizing generator.
This is the local group input for identifying the projected fundamental loop. -/
theorem deck_corrections_eventually_commute
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    (e : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (x : ℕ → unitDisc)
    (hx : Tendsto x atTop (𝓝 discZero))
    (hy : Tendsto (fun n => (e n).val.val (x n)) atTop (𝓝 discZero)) :
    ∀ᶠ n in atTop, Commute (e n).val (C.generator n).val := by
  obtain ⟨V, hV, hcomm⟩ := exists_fuchsian_commuting_neighborhood
  have he := deck_corrections_tendsto_one e x hx hy
  filter_upwards [he.eventually hV, C.generator_limit.eventually hV] with n hn hγn
  exact hcomm (discDeckClosedSubgroup (P.cover (n + A.cutoff)))
    ⟨discDeckGroup_discrete _, discDeckGroup_torsionFree _⟩
    (e n).val (e n).property (C.generator n).val (C.generator n).property hn hγn

end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification

