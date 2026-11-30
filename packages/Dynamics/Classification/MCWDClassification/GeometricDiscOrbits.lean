module
public import MCWDClassification.GeometricLimits
public import MCWDClassification.DiscAutomorphismActionCompactness

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

/-- Geometric convergence of automorphism families passes to their orbits
of convergent moving points. Joint evaluation gives approximation; compactness
of automorphisms with convergent moving-point images gives the reverse
limit inclusion. This is the orbit-convergence step at lines 862--870. -/
theorem GeometricallyConverges.disc_orbits
    (A : ℕ → Set DiscAut) (B : Set DiscAut)
    (hA : GeometricallyConverges A B)
    (x : ℕ → unitDisc) (a : unitDisc) (hx : Tendsto x atTop (𝓝 a)) :
    GeometricallyConverges
      (fun n => {y : unitDisc | ∃ g ∈ A n, g.val (x n) = y})
      {y : unitDisc | ∃ g ∈ B, g.val a = y} := by
  constructor
  · intro k hk y b hy hyt
    choose e he hval using hy
    have hxe : Tendsto (fun n => (e n).val (x (k n))) atTop (𝓝 b) := by
      simpa only [hval] using hyt
    obtain ⟨g, j, hj, hej⟩ := discAut_tendsto_subseq_of_moving_point_images
      e (x ∘ k) a b (hx.comp hk.tendsto_atTop) hxe
    have hg : g ∈ B := hA.1 (k ∘ j) (hk.comp hj) (e ∘ j) g
      (fun n => he (j n)) hej
    have hev : Tendsto (fun n => (e (j n)).val (x (k (j n)))) atTop (𝓝 (g.val a)) :=
      (continuous_discAut_apply.tendsto (g, a)).comp
        (hej.prodMk_nhds (hx.comp (hk.comp hj).tendsto_atTop))
    have hyj : Tendsto (fun n => (e (j n)).val (x (k (j n)))) atTop (𝓝 b) :=
      hxe.comp hj.tendsto_atTop
    exact ⟨g, hg, tendsto_nhds_unique hev hyj⟩
  · rintro b ⟨g, hg, rfl⟩
    obtain ⟨e, he, het⟩ := hA.2 g hg
    refine ⟨fun n => (e n).val (x n), fun n => ⟨e n, he n, rfl⟩, ?_⟩
    exact (continuous_discAut_apply.tendsto (g, a)).comp (het.prodMk_nhds hx)

end MCWDClassification
