module
public import MCWDClassification.GeometricCoverFibres
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.LiftedContractionConverse

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Closed subgroups of disc automorphisms have closed orbits, by compactness
of automorphisms with convergent point images. No group classification is needed. -/
theorem closed_discSubgroup_orbit (H : ClosedSubgroup DiscAut) (b : unitDisc) :
    IsClosed {a : unitDisc | ∃ γ : H, γ.val.val b = a} := by
  apply IsSeqClosed.isClosed
  intro y a hy hya
  choose e he using hy
  have hev : Tendsto (fun n => (e n).val.val b) atTop (𝓝 a) := by
    simpa only [he] using hya
  obtain ⟨g, k, hk, hg⟩ := discAut_tendsto_subseq_of_moving_point_images
    (fun n => (e n).val) (fun _ => b) b a tendsto_const_nhds hev
  have hgH : g ∈ H := H.isClosed'.mem_of_tendsto hg
    (Eventually.of_forall fun n => (e (k n)).property)
  refine ⟨⟨g, hgH⟩, ?_⟩
  have ht : Tendsto (fun n => (e (k n)).val.val b) atTop (𝓝 (g.val b)) :=
    (continuous_discAut_apply.tendsto (g, b)).comp
      (hg.prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique ht (hev.comp hk.tendsto_atTop)

/-- General closed-limit-group version of the shared-orbit contraction criterion.
The geometric convergence is the actual deck-group convergence; no translation
model or elementary-group premise occurs. -/
theorem orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit
    (F : HyperbolicSystem) (z w : F.U 0) (p : ∀ n, DiscCover (F.U n))
    (x y : ℕ → unitDisc) (a b : unitDisc)
    (hpx : ∀ n, (p n).projection (x n) = F.orbit z n)
    (hpy : ∀ n, (p n).projection (y n) = F.orbit w n)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (p n) : Set DiscAut)) H) :
    Tendsto (fun n => F.orbitDistance n z w) atTop (𝓝 0) ↔
      ∃ γ : H, γ.val.val b = a := by
  have hg := (eventuallyGeometricallyConverges_subgroups_iff
    (fun n => discDeckGroup (p n)) H).mp hgroups
  exact orbitDistance_tendsto_zero_iff_mem_geometric_fibre_limit F z w p x a hpx hx
    {v | ∃ γ : H, γ.val.val b = v} ⟨b, 1, rfl⟩ (closed_discSubgroup_orbit H b)
    (geometric_cover_fibres_of_deck_groups F w p y b hpy hy H hg)

/-- Global contraction puts the entire time-zero limit-map image in the
limit deck group's orbit of zero. Excluding an open orbit remains separate. -/
theorem PreferredDiscLift.limit_range_in_zero_orbit_of_global
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : unitDisc → unitDisc)
    (hG : TendstoLocallyUniformly (fun n => liftedDiscIterate L.map 0 n) G atTop)
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (L.cover n) : Set DiscAut)) H)
    (hF : F.GloballyContracting) :
    ∀ x, ∃ γ : H, γ.val.val discZero = G x := by
  intro x
  have hx := (tendstoLocallyUniformlyOn_univ.mpr hG).tendsto_at (mem_univ x)
  have hz : Tendsto (fun n => liftedDiscIterate L.map 0 n discZero)
      atTop (𝓝 discZero) := by
    simpa only [L.iterate_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => discZero) atTop (𝓝 discZero))
  exact (orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit F
    ((L.cover 0).projection x) ((L.cover 0).projection discZero) L.cover
    (fun n => liftedDiscIterate L.map 0 n x)
    (fun n => liftedDiscIterate L.map 0 n discZero) (G x) discZero
    (fun n => L.lifted_orbit_projects n x)
    (fun n => L.lifted_orbit_projects n discZero) hx hz H hgroups).mp
    (hF _ _)

end MCWDClassification


