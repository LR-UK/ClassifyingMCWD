module
public import MCWDClassification.LiftedLeafStabilizer

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- In the real-translation coordinate, an element of the model group
cannot identify distinct points on the same transverse level. This is the
nonidentification step supplied by the author for Definition 1.7. -/
theorem translation_orbit_eq_of_same_transverse_level
    (φ : unitDisc → ℂ) (hi : Injective φ) (H : Set DiscAut)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (γ.val x) = φ x + (t : ℂ))
    (γ : DiscAut) (hγ : γ ∈ H) (x y : unitDisc)
    (hxy : γ.val x = y) (hre : (φ x).re = (φ y).re) : x = y := by
  obtain ⟨t, ht⟩ := htrans γ hγ
  have he : φ y = φ x + (t : ℂ) := by simpa only [hxy] using ht x
  have ht0 : t = 0 := by
    have hh := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re] at hh
    linarith
  apply hi
  simpa only [ht0, Complex.ofReal_zero, add_zero] using he.symm

/-- Once the deck group is contained in the translation model group,
the projection is injective on every transverse model leaf. -/
theorem cover_injOn_transverse_leaf_of_deck_inclusion
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (φ : unitDisc → ℂ) (hi : Injective φ) (H : Set DiscAut)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (γ.val x) = φ x + (t : ℂ))
    (hdeck : ∀ γ : discDeckGroup p, γ.val ∈ H) (a : unitDisc) :
    InjOn p.projection (levelComponent (fun x => (φ x).re) a) := by
  intro x hx y hy hxy
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p x y hxy
  apply translation_orbit_eq_of_same_transverse_level φ hi H htrans γ.val (hdeck γ) x y hγ
  exact (levelComponent_subset (fun z => (φ z).re) a hx).trans
    (levelComponent_subset (fun z => (φ z).re) a hy).symm

/-- A single cutoff works simultaneously for all pairs on model transverse
leaves once every subsequent deck group is contained in the model group. -/
theorem transverse_model_pair_distinct_after_cutoff
    {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
    [∀ n, ChartedSpace ℂ (M n)] [∀ n, IsManifold 𝓘(ℂ) 1 (M n)]
    (p : ∀ n, DiscCover (M n)) (φ : unitDisc → ℂ) (hi : Injective φ)
    (H : Set DiscAut)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (γ.val x) = φ x + (t : ℂ))
    (N : ℕ) (hdeck : ∀ n ≥ N, ∀ γ : discDeckGroup (p n), γ.val ∈ H)
    (a x y : unitDisc)
    (hx : x ∈ levelComponent (fun v => (φ v).re) a)
    (hy : y ∈ levelComponent (fun v => (φ v).re) a)
    (hne : (p N).projection x ≠ (p N).projection y) :
    ∀ n ≥ N, (p n).projection x ≠ (p n).projection y := by
  intro n hn heq
  have hxy := cover_injOn_transverse_leaf_of_deck_inclusion
    (p n) φ hi H htrans (hdeck n hn) a hx hy heq
  exact hne (congrArg (p N).projection hxy)

end MCWDClassification
