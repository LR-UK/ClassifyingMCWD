module
public import MCWDClassification.UncountableRegularLeaves
public import MCWDClassification.HolomorphicLevelPerfect

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The open image of a nonconstant holomorphic potential contains a point
outside any countable family of vertical levels and any specified horizontal
level. This is the coordinate selection for the third dynamical mode. -/
theorem exists_disc_potential_point_avoiding_levels
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c)
    (S : Set ℝ) (hS : S.Countable) (c : ℝ) :
    ∃ a : unitDisc, (q a).re ∉ S ∧ (q a).im ≠ c := by
  have hi : ∃ a : unitDisc, (q a).im ≠ c := by
    by_contra h
    push Not at h
    exact hn (disc_holomorphic_constant_of_im_constant q hq c h)
  let V : Set ℂ := range q ∩ {w | w.im ≠ c}
  have hV : IsOpen V := by
    apply IsOpen.inter
    · simpa only [image_univ] using
        (disc_nonconstant_potential_isOpenMap q hq hn) univ isOpen_univ
    · exact (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  have hne : V.Nonempty := by
    obtain ⟨a, ha⟩ := hi
    exact ⟨q a, mem_range_self a, ha⟩
  have hW : IsOpen (Complex.re '' V) := Complex.isOpenMap_re V hV
  have hunc : ¬ (Complex.re '' V).Countable :=
    not_countable_of_open_real_chart _ (hne.image Complex.re) _ hW (Homeomorph.refl _)
  have hex : ∃ t ∈ Complex.re '' V, t ∉ S := by
    by_contra h
    push Not at h
    exact hunc (hS.mono h)
  obtain ⟨t, ⟨w, ⟨⟨a, rfl⟩, ha⟩, rfl⟩, ht⟩ := hex
  exact ⟨a, ht, ha⟩

end MCWDClassification
