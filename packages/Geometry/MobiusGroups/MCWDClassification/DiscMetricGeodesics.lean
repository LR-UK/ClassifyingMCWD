module
public import MCWDClassification.DiscMetricLineDiameter
public import MCWDClassification.DiscAutomorphismValueDirection

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Every complete isometrically parametrised hyperbolic disc line is an
automorphic image of the real diameter. -/
theorem disc_metric_line_range (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t) :
    ∃ r : DiscAut, Set.range g = r.val '' discRealDiameter := by
  let e := discAutValueDirectionHomeomorph.symm (g 0, 1)
  have he0 : e.val discZero = g 0 := by
    have he := congrArg Prod.fst (discAutValueDirectionHomeomorph.apply_symm_apply (g 0, 1))
    simpa only [discAutValueDirectionHomeomorph_apply] using he
  let h : ℝ → unitDisc := fun t => e.val.symm (g t)
  have hd : ∀ s t, RiemannDynamics.hyperbolicDistDisk (h s : ℂ) (h t : ℂ) = dist s t := by
    intro s t
    exact (holomorphic_disc_homeomorph_distance e.val.symm e.property.2 e.property.1
      (g s) (g t)).trans (hg s t)
  have hzero : (h 0 : ℂ) = 0 := by
    have hz : h 0 = discZero := by
      dsimp [h]
      rw [← he0, Homeomorph.symm_apply_apply]
    simpa [discZero] using congrArg (fun z : unitDisc => (z : ℂ)) hz
  obtain ⟨r, hr⟩ := disc_metric_line_through_zero_range h hd hzero
  refine ⟨e * r, ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    have ht : h t ∈ r.val '' discRealDiameter := by rw [← hr]; exact ⟨t, rfl⟩
    obtain ⟨y, hy, hyt⟩ := ht
    refine ⟨y, hy, ?_⟩
    change e.val (r.val y) = g t
    rw [hyt]
    exact e.val.apply_symm_apply (g t)
  · rintro ⟨y, hy, rfl⟩
    have hy' : r.val y ∈ Set.range h := by rw [hr]; exact ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hy'
    refine ⟨t, ?_⟩
    have hh := congrArg e.val ht
    simpa [h] using hh

/-- Preserving a complete metric geodesic yields the verified boundary-pair
commutation case, with no separate endpoint hypothesis. -/
theorem fuchsian_subgroup_commute_of_preserved_metric_line
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (K : Subgroup DiscAut) (hKH : K ≤ H.toSubgroup)
    (g : ℝ → unitDisc)
    (hg : ∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t)
    (hp : ∀ e : K, MapsTo e.val.val (Set.range g) (Set.range g)) :
    ∀ e f : K, Commute e.val f.val := by
  obtain ⟨r, hr⟩ := disc_metric_line_range g hg
  apply fuchsian_subgroup_commute_of_preserved_diameter_image H hH K hKH r
  simpa only [← hr] using hp

end MCWDClassification
