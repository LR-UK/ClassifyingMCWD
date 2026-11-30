module
public import MCWDClassification.Sections.Section02Injectivity
public import MCWDClassification.DiscAutomorphismValueDirection

@[expose] public section
open Set Function
open scoped Manifold unitInterval ENNReal
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Moving a radial geodesic by a holomorphic disc automorphism gives a
path realising the hyperbolic distance between arbitrary disc points. -/
theorem exists_disc_path_realising_distance (a b : unitDisc) :
    ∃ Γ : Path a b, discPathLength Γ =
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ)) := by
  let e := discAutValueDirectionHomeomorph.symm (a, 1)
  have he0 : e.val discZero = a := by
    have h := congrArg Prod.fst (discAutValueDirectionHomeomorph.apply_symm_apply (a, 1))
    simpa only [discAutValueDirectionHomeomorph_apply] using h
  let R := discRadialPath (e.val.symm b)
  let Γ : Path a b :=
    { toFun := fun t => e.val (R t)
      continuous_toFun := e.val.continuous.comp R.continuous
      source' := by rw [R.source, he0]
      target' := by rw [R.target, Homeomorph.apply_symm_apply] }
  have hlen : discPathLength Γ = discPathLength R := by
    let : PseudoMetricSpace unitDisc := discMetricSpace.toPseudoMetricSpace
    let : PseudoEMetricSpace unitDisc := PseudoMetricSpace.toPseudoEMetricSpace
    let : WeakPseudoEMetricSpace unitDisc := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
    change eVariationOn (Γ : I → unitDisc) univ = eVariationOn (R : I → unitDisc) univ
    apply variation_eq_of_pairwise_edist_eq
    intro s _ t _
    rw [edist_dist, edist_dist]
    congr 1
    exact holomorphic_disc_homeomorph_distance e.val e.property.1 e.property.2 (R s) (R t)
  refine ⟨Γ, ?_⟩
  rw [hlen, discRadialPath_length]
  congr 1
  have h := holomorphic_disc_homeomorph_distance e.val e.property.1 e.property.2
    discZero (e.val.symm b)
  rw [he0, Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- The injectivity-radius upper bound used in Proposition 3.4 follows
by projecting a geodesic joining distinct points in the same fibre. -/
theorem injectivityRadius_le_half_fibre_distance
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (a b : unitDisc)
    (hb : p.projection b = p.projection a) (hba : b ≠ a) :
    injectivityRadius p (p.projection a) ≤
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) / 2) := by
  obtain ⟨Γ, hΓ⟩ := exists_disc_path_realising_distance a b
  have h := injectivityRadius_le_half_liftLength p Γ hb hba
  rw [hΓ] at h
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using h

/-- A nonidentity deck transformation is fixed-point-free, so its
hyperbolic displacement bounds the injectivity radius at every point. -/
theorem injectivityRadius_le_half_deck_displacement
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (e : discDeckGroup p)
    (he : e ≠ 1) (a : unitDisc) :
    injectivityRadius p (p.projection a) ≤
      ENNReal.ofReal (RiemannDynamics.hyperbolicDistDisk (a : ℂ) (e.val.val a : ℂ) / 2) :=
  injectivityRadius_le_half_fibre_distance p a (e.val.val a) (e.property a)
    (discDeckGroup_fixed_point_free p e he a)

end MCWDClassification
