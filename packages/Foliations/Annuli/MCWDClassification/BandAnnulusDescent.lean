module
public import MCWDClassification.DownstairsBandRegion
public import MCWDClassification.BandStripNormalization
public import MCWDClassification.BandStabilizerInputs
public import MCWDClassification.LiftedStripAnnulusCoordinate

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Assemble the source proof's band construction into an actual annulus
coordinate downstairs. The covering component and nontrivial stabilizer
are derived from the band coordinate and a nonidentity deck return. -/
theorem coordinate_band_descends_to_annulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : M → ℝ) (hucont : Continuous u)
    (q : unitDisc → ℂ) (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hu : ∀ x, u (p.projection x) = (q x).im)
    (A : TopologicalSpace.Opens unitDisc) (l r : ℝ) (hlr : l < r)
    (E : A ≃ₜ openHorizontalBand l r)
    (hE : ∀ x : A, (E x : ℂ) = q x) (a : unitDisc) (ha : a ∈ A)
    (γ : discDeckGroup p) (hne : γ ≠ 1) (hret : γ.val.val a ∈ A)
    (htrans : ∀ δ : discDeckGroup p, ∃ t : ℝ, ∀ x : unitDisc,
      q (δ.val.val x) = q x + (t : ℂ)) :
    ∃ B : TopologicalSpace.Opens M,
      (B : Set M) = connectedComponentIn {y | l < u y ∧ u y < r} (p.projection a) ∧
      IsConnected (B : Set M) ∧ p.projection '' (A : Set unitDisc) = B ∧
      ∃ (t ρ : ℝ) (e : OpenPartialHomeomorph B ℂ),
        0 < t ∧ 0 < ρ ∧ ρ < 1 ∧ e.source = univ ∧
        e.target = {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < 1} ∧
        (∀ x : liftedOpenRegion p B a,
          e ⟨p.projection x, connectedComponentIn_subset
            (p.projection ⁻¹' (B : Set M)) a x.property⟩ =
            translationExp t (q x - (⟨0, l⟩ : ℂ))) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
        roundAnnulusModulus ρ 1 = (r - l) / t := by
  obtain ⟨B, hB, hc, hab, hA, him⟩ := exists_downstairs_band_lifted_region
    p u hucont q hq.continuous hu A l r E hE a ha
  subst A
  have hh := (horizontal_band_coordinate_holomorphic_both_ways q hq
    (liftedOpenRegion p B a) l r E hE).1
  obtain ⟨F, hF, hFhol⟩ := normalize_holomorphic_band_coordinate
    (liftedOpenRegion p B a) l r E hh q hE
  let : Nontrivial (discRegionStabilizer p
      (connectedComponentIn (p.projection ⁻¹' (B : Set M)) a)) :=
    nontrivial_lifted_region_stabilizer_of_return p B a hab γ hne hret
  refine ⟨B, hB, hc, him, ?_⟩
  apply lifted_strip_coordinate_gives_annulus p B hc a hab (r - l) (sub_pos.mpr hlr)
    F hFhol (fun x => q x - (⟨0, l⟩ : ℂ)) (fun x => (hF x).symm)
  intro δ
  obtain ⟨t, ht⟩ := htrans δ.val
  refine ⟨t, ?_⟩
  intro x _
  rw [ht]
  abel

end MCWDClassification
