module
public import MCWDClassification.HolomorphicLiftedRegionProjection
public import MCWDClassification.OpenStripAnnulusCoordinate
public import MCWDClassification.RegionTranslationPeriod

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Descend a holomorphic strip coordinate on an actual lifted region.
The positive period and exact covering-fibre relation are derived from
its deck stabilizer. Construction of the strip coordinate is a separate
geometric obligation, not asserted by this theorem. -/
theorem lifted_strip_coordinate_gives_annulus
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (A : TopologicalSpace.Opens M) (hc : IsConnected (A : Set M))
    (a : unitDisc) (ha : p.projection a ∈ A)
    (height : ℝ) (hh : 0 < height)
    (E : liftedOpenRegion p A a ≃ₜ openTranslationStrip height)
    (hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E)
    (q : unitDisc → ℂ) (hq : ∀ x : liftedOpenRegion p A a, q x = (E x : ℂ))
    [Nontrivial (discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' (A : Set M)) a))]
    (htrans : ∀ γ : discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' (A : Set M)) a),
      ∃ t : ℝ, ∀ x ∈ connectedComponentIn (p.projection ⁻¹' (A : Set M)) a,
        q (γ.val.val.val x) = q x + (t : ℂ)) :
    ∃ (t r : ℝ) (e : OpenPartialHomeomorph A ℂ),
      0 < t ∧ 0 < r ∧ r < 1 ∧ e.source = univ ∧
      e.target = {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1} ∧
      (∀ x : liftedOpenRegion p A a,
        e ⟨p.projection x, (connectedComponentIn_subset (p.projection ⁻¹' (A : Set M)) a x.property)⟩ = translationExp t (q x)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target ∧
      roundAnnulusModulus r 1 = height / t := by
  have hqi : IsEmbedding (fun x : connectedComponentIn (p.projection ⁻¹' (A : Set M)) a => q x) := by
    have hemb := (Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : openTranslationStrip height → ℂ)).comp E.isEmbedding
    have heq : (fun x : liftedOpenRegion p A a => q x) = Subtype.val ∘ E := funext hq
    change IsEmbedding (fun x : liftedOpenRegion p A a => q x)
    rw [heq]
    exact hemb
  obtain ⟨t, ht, hperiod⟩ := exists_positive_lifted_region_fibre_period p A a ha q hqi htrans
  obtain ⟨f, hf, hfquot, hfloc, hfhol⟩ :=
    exists_holomorphic_lifted_open_region_projection p A hc a ha
  have hEi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E.symm := by
    apply mdifferentiable_lift hE E.isLocalHomeomorph E.symm.continuous
    have hid : (E ∘ E.symm) = (id : openTranslationStrip height → openTranslationStrip height) := funext E.apply_symm_apply
    rw [hid]
    exact mdifferentiable_id
  let g : C(openTranslationStrip height, A) := f.comp ⟨E.symm, E.symm.continuous⟩
  have hgperiod : ∀ b c : openTranslationStrip height, g b = g c ↔
      ∃ n : ℤ, (c : ℂ) = (b : ℂ) + ((n • t : ℝ) : ℂ) := by
    intro b c
    change f (E.symm b) = f (E.symm c) ↔ _
    rw [Subtype.ext_iff, hf, hf]
    rw [hperiod _ (E.symm b).property _ (E.symm c).property]
    simp only [hq, E.apply_symm_apply]
  obtain ⟨r, e, hr, hr1, hes, het, heq, hehol, heihol, hmod⟩ :=
    open_strip_quotient_coordinate_and_modulus height hh g
      (hfquot.comp E.symm.isQuotientMap) (hfloc.comp E.symm.isLocalHomeomorph)
      (hfhol.comp hEi) t ht hgperiod
  refine ⟨t, r, e, ht, hr, hr1, hes, het, ?_, hehol, heihol, hmod⟩
  intro x
  have hfx : f x = ⟨p.projection x, connectedComponentIn_subset (p.projection ⁻¹' (A : Set M)) a x.property⟩ := Subtype.ext (hf x)
  have hx := heq (E x)
  change e (f (E.symm (E x))) = translationExp t (E x : ℂ) at hx
  simpa only [E.symm_apply_apply, hfx, hq] using hx

end MCWDClassification
