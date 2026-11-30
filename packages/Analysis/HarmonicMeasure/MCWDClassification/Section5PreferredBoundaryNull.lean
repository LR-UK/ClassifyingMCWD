module
public import MCWDClassification.Section5BoundaryValueNull
public import MCWDClassification.Section5PreferredLimitInner
public import MCWDClassification.DiscAutomorphismFixedEquation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex AreaDeficit.Surfaces MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
namespace MCWDClassification

/-- The boundary-nullness statement holds simultaneously for every point of
any countable subset of the unit circle. -/
theorem bounded_disc_map_radial_limits_avoid_countable_boundary_ae
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (hzero : f 0 = 0)
    (S : Set ℂ) (hS : S.Countable) (hSnorm : ∀ ξ ∈ S, ‖ξ‖ = 1) :
    ∀ᵐ θ : ℝ, ∀ w : ℂ,
      Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) → w ∉ S := by
  let : Countable S := hS.to_subtype
  have hall : ∀ᵐ θ : ℝ, ∀ ξ : S, ∀ w : ℂ,
      Tendsto (fun r : Ico (0 : ℝ) 1 => f ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) → w ≠ (ξ : ℂ) :=
    ae_all_iff.mpr (fun ξ => bounded_disc_map_radial_limits_avoid_boundary_point_ae
      f hf hbound hzero (hSnorm ξ ξ.property))
  filter_upwards [hall] with θ hθ
  intro w hw hwS
  exact hθ ⟨w, hwS⟩ w hw rfl

/-- The already checked three-fixed-points criterion gives finiteness of the
boundary fixed set of every nonidentity disc automorphism. -/
theorem finite_discBoundaryFixedPoints (e : DiscAut) (he : e ≠ 1) :
    (discBoundaryFixedPoints e).Finite := by
  classical
  by_cases hne : (discBoundaryFixedPoints e).Nonempty
  · obtain ⟨a, ha⟩ := hne
    by_cases hb : ∃ b ∈ discBoundaryFixedPoints e, b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      apply ((Set.finite_singleton b).insert a).subset
      intro c hc
      have h := discBoundaryFixedPoints_no_three_distinct e he a b c ha hb hc
      rcases h with h | h | h
      · exact (hba h.symm).elim
      · exact Set.mem_insert_iff.mpr (Or.inl h.symm)
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h.symm)
    · apply (Set.finite_singleton a).subset
      intro c hc
      exact Set.mem_singleton_iff.mpr (not_ne_iff.mp (fun hca => hb ⟨c, hc, hca⟩))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.finite_empty

/-- Actual preferred inner limits avoid the boundary fixed points of any
specified nonidentity automorphism almost everywhere. Hence they avoid the
common boundary fixed set of the nontrivial limit group in Theorem 5.5. -/
theorem PreferredDiscLift.ae_inner_limits_avoid_boundary_fixed_points
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (G : ℕ → ℂ → ℂ)
    (hGhol : ∀ k, DifferentiableOn ℂ (G k) (ball 0 1))
    (hGmap : ∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball 0 1))
    (hGzero : ∀ k, G k 0 = 0)
    (hcompat : ∀ k (x : unitDisc), G k x = G (k + 1) (P.map k x : ℂ))
    (hTail : TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1))
    (e : DiscAut) (he : e ≠ 1) (k : ℕ) :
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      w ∉ (Subtype.val : ClosedDisc → ℂ) '' discBoundaryFixedPoints e ∧
      Tendsto (fun r : Ico (0 : ℝ) 1 => G k ((r : ℂ) * circleMap 0 1 θ))
        radialApproach (𝓝 w) := by
  let S : Set ℂ := (Subtype.val : ClosedDisc → ℂ) '' discBoundaryFixedPoints e
  have hSc : S.Countable := ((finite_discBoundaryFixedPoints e he).image _).countable
  have hSn : ∀ ξ ∈ S, ‖ξ‖ = 1 := by
    rintro ξ ⟨a, ha, rfl⟩
    exact ha.1
  have havoid := bounded_disc_map_radial_limits_avoid_countable_boundary_ae
    (G k) (hGhol k) (fun x hx => (mem_ball_zero_iff.mp (hGmap k hx)).le)
    (hGzero k) S hSc hSn
  filter_upwards [P.ae_unimodular_radial_limits_of_preferred_limits
    hF hthin hp G hGhol hGmap hcompat hTail k, havoid] with θ hθ havoidθ
  obtain ⟨w, hn, hw⟩ := hθ
  exact ⟨w, hn, havoidθ w hw, hw⟩

end MCWDClassification
