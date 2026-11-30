module
public import MCWDClassification.SystemOpenMaps
public import MCWDClassification.OrbitDistanceEquicontinuity

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The transverse interval for an actual compact forward image. The
non-single-leaf condition is derived from nonempty interior and openness
of the actual orbit map, not assumed for the image. -/
theorem orbit_saturation_coordinate_interval
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hn : ¬ ∃ c : ℂ, ∀ a, h a = c)
    (u : C(F.U n, ℝ)) (hu : ∀ a, u ((P.cover n).projection a) = (h a).im)
    (D : SingularAnalyticFoliation (F.U n))
    (hD : ∀ a, D.leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (h b).im) a)
    {K : Set (F.U 0)} (hK : IsCompact K) (hc : IsConnected K)
    (hi : (interior K).Nonempty)
    (hlevel : ∀ x ∈ K, D.leaf (F.orbit x n) = levelComponent u (F.orbit x n)) :
    IsConnected (D.saturation ((fun x => F.orbit x n) '' K)) ∧
    ∃ a b : ℝ, a < b ∧
      u '' D.saturation ((fun x => F.orbit x n) '' K) = Icc a b ∧
      (∃ x ∈ K, u (F.orbit x n) = a) ∧
      (∃ y ∈ K, u (F.orbit y n) = b) := by
  have hf := F.continuous_orbit n
  have hKi := hK.image hf
  have hci := hc.image (fun x => F.orbit x n) hf.continuousOn
  have hnot := P.orbit_image_not_contained_in_projected_leaf n h hh hn u hu D hD hi
  have hli : ∀ y ∈ (fun x => F.orbit x n) '' K, D.leaf y = levelComponent u y := by
    rintro y ⟨x, hx, rfl⟩
    exact hlevel x hx
  obtain ⟨a, b, hab, heq, ⟨x, ⟨x₀, hx₀, rfl⟩, hxa⟩,
      ⟨y, ⟨y₀, hy₀, rfl⟩, hyb⟩⟩ :=
    D.saturation_coordinate_interval_nondegenerate u hli hKi hci u.continuous.continuousOn hnot
  exact ⟨D.isConnected_saturation hci, a, b, hab, heq,
    ⟨x₀, hx₀, hxa⟩, ⟨y₀, hy₀, hyb⟩⟩

end MCWDClassification.PreferredDiscLift
