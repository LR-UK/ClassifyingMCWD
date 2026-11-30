module
public import MCWDClassification.ThinContractingPairs

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A nonconstant holomorphic disc potential has an uncountable connected
horizontal level, using a regular point and its existing real chart. -/
theorem exists_uncountable_disc_levelComponent (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c) :
    ∃ a : unitDisc, ¬ (levelComponent (fun b => (q b).im) a).Countable := by
  obtain ⟨a, ha⟩ := exists_regular_disc_potential_point q hq hn
  let j := unitDisc.openPartialHomeomorphSubtypeCoe ⟨a⟩
  have hj : j.symm (a : ℂ) = a := j.left_inv (by simp [j])
  have hs : (a : ℂ) ∈ j.symm.source := by
    change (a : ℂ) ∈ j.target
    simp [j]
  have hrel : ∀ w ∈ j.symm.source,
      (q (j.symm w)).im = (planeExtension q w).im := by
    intro w hw
    have hv : (j.symm w : ℂ) = w := j.right_inv hw
    calc
      (q (j.symm w)).im = (planeExtension q (j.symm w : ℂ)).im := by
        rw [planeExtension_coe]
      _ = (planeExtension q w).im := by rw [hv]
  have ha' := (planeExtension_differentiableOn hq).analyticOnNhd isOpen_ball a a.property
  have h := descended_regular_levelComponent_not_countable j.symm
    (planeExtension q) (fun b => (q b).im) (a : ℂ) hs ha' ha hrel
  rw [hj] at h
  exact ⟨a, h⟩

/-- Countable sets have countable preimages under a universal disc covering,
since each covering fibre is discrete in the second-countable disc. -/
theorem countable_disc_cover_preimage
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (S : Set M) (hS : S.Countable) :
    (p.projection ⁻¹' S).Countable := by
  have hf (y : M) : (p.projection ⁻¹' {y}).Countable := by
    let : DiscreteTopology (p.projection ⁻¹' {y}) := (p.covering y).1
    let : Countable (p.projection ⁻¹' {y}) :=
      TopologicalSpace.separableSpace_iff_countable.mp inferInstance
    exact Set.to_countable _
  have hu := hS.biUnion (fun y _ => hf y)
  apply hu.mono
  intro a ha
  exact mem_iUnion.mpr ⟨p.projection a, mem_iUnion.mpr ⟨ha, rfl⟩⟩

/-- A projected horizontal coordinate leaf contains a nonexceptional pair.
The coordinate need not descend as a globally defined surface function. -/
theorem HyperbolicSystem.exists_noncoincident_projected_im_leaf
    (F : HyperbolicSystem) (p : DiscCover (F.U 0)) (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c) :
    ∃ a : unitDisc, ∃ y ∈ p.projection '' levelComponent (fun b => (q b).im) a,
      ¬ F.EventuallyCoincident (p.projection a) y := by
  obtain ⟨a, ha⟩ := exists_uncountable_disc_levelComponent q hq hn
  have hi : ¬ (p.projection '' levelComponent (fun b => (q b).im) a).Countable := by
    intro hc
    exact ha ((countable_disc_cover_preimage p _ hc).mono
      (fun b hb => mem_image_of_mem p.projection hb))
  obtain ⟨y, hy, hne⟩ := F.exists_noncoincident_mem_of_uncountable (p.projection a) _ hi
  exact ⟨a, y, hy, hne⟩

/-- The same selection on a transverse leaf, by rotating the potential. -/
theorem HyperbolicSystem.exists_noncoincident_projected_re_leaf
    (F : HyperbolicSystem) (p : DiscCover (F.U 0)) (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c) :
    ∃ a : unitDisc, ∃ y ∈ p.projection '' levelComponent (fun b => (q b).re) a,
      ¬ F.EventuallyCoincident (p.projection a) y := by
  have hrot : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun a => Complex.I * q a) :=
    ((show Differentiable ℂ (fun z : ℂ => Complex.I * z) from
      differentiable_id.const_mul Complex.I).mdifferentiable).comp hq
  have hnrot : ¬ ∃ c : ℂ, ∀ a, Complex.I * q a = c := by
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨-Complex.I * c, ?_⟩
    intro a
    rw [← hc a]
    simp [← mul_assoc]
  simpa [Complex.mul_im] using
    F.exists_noncoincident_projected_im_leaf p (fun a => Complex.I * q a) hrot hnrot

end MCWDClassification
