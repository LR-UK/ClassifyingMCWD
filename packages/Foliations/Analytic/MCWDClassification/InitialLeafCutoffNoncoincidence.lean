module
public import MCWDClassification.TransverseDeckNonidentification
public import MCWDClassification.FoliationDynamicsPredicates
public import MCWDClassification.PreferredLiftData

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Transfer the author's common-cutoff nonidentification from the model
coordinate to pairs on the initial projected transverse leaves. Stabilized
lifts track the actual surface orbits, including the finite initial segment. -/
theorem PreferredDiscLift.initial_leaf_noncoincidence_at_cutoff
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (Q : unitDisc → unitDisc) (φ : unitDisc → ℂ) (hi : Injective φ)
    (H : Set DiscAut)
    (htrans : ∀ γ ∈ H, ∃ t : ℝ, ∀ v : unitDisc,
      φ (γ.val v) = φ v + (t : ℂ))
    (N : ℕ) (hdeck : ∀ n ≥ N, ∀ γ : discDeckGroup (P.cover n), γ.val ∈ H)
    (hproj : ∀ n ≥ N, ∀ v : unitDisc,
      (P.cover n).projection (Q v) = F.orbit ((P.cover 0).projection v) n)
    (C : SingularAnalyticFoliation (F.U 0))
    (hleaf : ∀ a, C.leaf ((P.cover 0).projection a) =
      (P.cover 0).projection '' levelComponent (fun v => (φ (Q v)).re) a) :
    ∀ a x, x ∈ C.leaf a → ∀ y, y ∈ C.leaf a →
      F.orbit x N ≠ F.orbit y N → ¬ F.EventuallyCoincident x y := by
  intro a x hx y hy hne
  obtain ⟨a₀, rfl⟩ := (P.cover 0).surjective a
  rw [hleaf] at hx hy
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  rintro ⟨k, hk⟩
  let n := max N k
  have hn : N ≤ n := le_max_left N k
  have heq := F.orbit_eq_of_le hk (le_max_right N k)
  rw [← hproj n hn x₀, ← hproj n hn y₀] at heq
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element (P.cover n) (Q x₀) (Q y₀) heq
  have hre : (φ (Q x₀)).re = (φ (Q y₀)).re :=
    (levelComponent_subset (fun v => (φ (Q v)).re) a₀ hx₀).trans
      (levelComponent_subset (fun v => (φ (Q v)).re) a₀ hy₀).symm
  have hQ := translation_orbit_eq_of_same_transverse_level φ hi H htrans
    γ.val (hdeck n hn γ) (Q x₀) (Q y₀) hγ hre
  apply hne
  rw [← hproj N le_rfl x₀, ← hproj N le_rfl y₀, hQ]

end MCWDClassification
