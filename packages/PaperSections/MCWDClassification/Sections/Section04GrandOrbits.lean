module
public import MCWDClassification.GrandOrbitThick
public import MCWDClassification.GrandOrbitNowhereDensity
public import MCWDClassification.GrandOrbitNondiscrete

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                     
                                                                 -/
theorem proposition_4_8 (F : HyperbolicSystem) (z : F.U 0) (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyEventuallyIsometric ∨ F.InfinitesimallySemiContracting) :
    ∃ (G : ℕ → unitDisc → unitDisc) (Γ : ClosedSubgroup DiscAut),
      (∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k) ∧ G k discZero = discZero ∧
        (¬ ∃ c : unitDisc, ∀ x, G k x = c) ∧
        TendstoLocallyUniformly (fun n => liftedDiscIterate L.map k n) (G k) atTop) ∧
      EventuallyGeometricallyConverges (fun n => (discDeckGroup (L.cover n) : Set DiscAut))
        (Γ : Set DiscAut) ∧
      (∀ a : unitDisc, closure (F.grandOrbit ((L.cover 0).projection a)) =
        (L.cover 0).projection '' ((G 0) ⁻¹' {v | ∃ γ : Γ, γ.val.val (G 0 a) = v})) ∧
      (F.EssentiallyThick → ∀ w : F.U 0, IsDiscrete (F.grandOrbit w)) ∧
      (F.EssentiallyThin → ∀ w : F.U 0, ¬ IsDiscrete (F.grandOrbit w) ∧
        interior (closure (F.grandOrbit w)) = ∅) := by
  have hs : Summable (fun n => 1 - F.distortion n z) := by
    rcases hF with ⟨N, hN⟩ | hh
    · apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    · exact (hh z).1
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨G, H, hG, hg, hcl, _⟩ := L.exists_grandOrbit_closure_model hnc
  exact ⟨G, H, hG, hg, hcl,
    (fun ht w => L.grandOrbit_isDiscrete_of_essentiallyThick hnc ht w),
    (fun ht w => ⟨L.grandOrbit_not_isDiscrete_of_essentiallyThin hnc ht w,
      L.grandOrbit_nowhere_dense_of_essentiallyThin hnc ht w⟩)⟩

end MCWDClassification
