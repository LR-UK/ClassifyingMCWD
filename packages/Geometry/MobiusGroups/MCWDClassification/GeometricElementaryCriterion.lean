module
public import MCWDClassification.DiscMetricGeodesics
public import MCWDClassification.ElementaryImageLimits

@[expose] public section
open Set Metric Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The geometric elementary alternatives in the disc model: a fixed point
in the closed-disc compactification or a preserved complete metric geodesic.
This definition does not assert the external small-element theorem. -/
def DiscGeometricElementary (K : Subgroup DiscAut) : Prop :=
  (∃ p : ClosedDisc, ∀ e : K, discAutClosedSelfMap e.val p = p) ∨
  ∃ g : ℝ → unitDisc,
    (∀ s t, RiemannDynamics.hyperbolicDistDisk (g s : ℂ) (g t : ℂ) = dist s t) ∧
    ∀ e : K, MapsTo e.val.val (Set.range g) (Set.range g)

/-- A common point in the closed disc is either an interior fixed point or
an actual circle fixed point, giving the explicit elementary data. -/
theorem elementaryData_of_closedDisc_fixed_point (K : Subgroup DiscAut)
    (p : ClosedDisc) (hp : ∀ e : K, discAutClosedSelfMap e.val p = p) :
    DiscElementaryData K := by
  have hn : ‖(p : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.property
  rcases lt_or_eq_of_le hn with hn | hn
  · let z : unitDisc := ⟨p, mem_ball_zero_iff.mpr hn⟩
    apply Or.inl
    refine ⟨z, ?_⟩
    intro e
    have h := hp e
    change discAutClosedSelfMap e.val (discIntoClosedDisc z) = discIntoClosedDisc z at h
    rw [discAutClosedSelfMap_agrees] at h
    apply Subtype.ext
    exact congrArg (fun q : ClosedDisc => (q : ℂ)) h
  · let a : Circle := ⟨p, mem_sphere_zero_iff_norm.mpr hn⟩
    apply Or.inr ∘ Or.inl
    refine ⟨a, ?_⟩
    intro e
    exact congrArg (fun q : ClosedDisc => (q : ℂ)) (hp e)

/-- The geometric criterion supplies all required fixed-point/endpoint data. -/
theorem DiscGeometricElementary.to_elementaryData (K : Subgroup DiscAut)
    (he : DiscGeometricElementary K) : DiscElementaryData K := by
  rcases he with ⟨p, hp⟩ | ⟨g, hg, hp⟩
  · exact elementaryData_of_closedDisc_fixed_point K p hp
  · obtain ⟨r, hr⟩ := disc_metric_line_range g hg
    apply elementaryData_of_preserved_diameter_image K r
    simpa only [← hr] using hp

/-- Torsion-free Fuchsian subgroups satisfying the geometric criterion commute. -/
theorem fuchsian_subgroup_geometricElementary_commute
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (K : Subgroup DiscAut) (hKH : K ≤ H.toSubgroup) (he : DiscGeometricElementary K) :
    ∀ e f : K, Commute e.val f.val :=
  fuchsian_subgroup_elementaryData_commute H hH K hKH (he.to_elementaryData K)

/-- Consumer for the explicit geometric alternatives of the candidate external
lemma. The premise is not asserted here; the external proof remains outstanding. -/
theorem fuchsian_limit_commute_of_geometric_alternatives
    {A : Type*} [Group A]
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (ρLimit : A →* DiscAut)
    (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (hlim : ∀ w, Tendsto (fun n => ρ n w) atTop (𝓝 (ρLimit w)))
    (w : A) (hne : ∀ n, ρ n w ≠ 1)
    (halt : ∀ᶠ n in atTop, ρ n w = 1 ∨ DiscGeometricElementary (ρ n).range ∨
      ∃ z : unitDisc, (ρ n w).val z = z) :
    ∀ u v : A, Commute (ρLimit u) (ρLimit v) := by
  apply fuchsian_algebraic_limit_commute_of_elementaryData H hH ρ ρLimit hρ hlim
  apply eventually_elementaryData_of_fuchsian_alternatives H hH ρ hρ w hne
  filter_upwards [halt] with n hn
  rcases hn with hn | hn | hn
  · exact Or.inl hn
  · exact Or.inr (Or.inl (hn.to_elementaryData _))
  · exact Or.inr (Or.inr hn)

end MCWDClassification
