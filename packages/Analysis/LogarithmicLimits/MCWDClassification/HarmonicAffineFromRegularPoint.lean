module
public import MCWDClassification.RegularPointSection

@[expose] public section
open Set Function Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Persistence of a nonzero transverse derivative near a smooth point. -/
theorem exists_regular_neighbourhood
    (u : ℂ → ℝ) (z e : ℂ) (hu : ContDiffAt ℝ 2 u z)
    (he : fderiv ℝ u z e ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 z) :
    ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      ∀ w ∈ W, fderiv ℝ u w e ≠ 0 := by
  have hc : ContinuousAt (fun w => fderiv ℝ u w e) z :=
    (hu.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  obtain ⟨W, hWsub, hWo, hzW⟩ := mem_nhds_iff.mp (inter_mem hU (hc.eventually_ne he))
  exact ⟨W, hWo, hzW, fun w hw => (hWsub hw).1, fun w hw => (hWsub hw).2⟩

/-- Forward uniqueness at lines 1135--1137, starting from equal level fibres
and a regular point. The smooth section and local factor are constructed
inside the proof by a transverse inverse function theorem. -/
theorem affine_relation_of_harmonic_levels_at_regular_point
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hlevels : ∀ x ∈ U, ∀ y ∈ U, u x = u y → v x = v y)
    (z : ℂ) (hz : z ∈ U)
    (hreg : fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0) :
    ∃ a b : ℝ, EqOn v (fun w => a * u w + b) U := by
  have hchoose : ∃ e : ℂ, (e = 1 ∨ e = Complex.I) ∧ fderiv ℝ u z e ≠ 0 := by
    rcases hreg with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨Complex.I, Or.inr rfl, h⟩
  obtain ⟨e, hecoord, he⟩ := hchoose
  have huz : ContDiffAt ℝ 2 u z := (hu z hz).1
  obtain ⟨W, hWo, hzW, hWU, hWreg⟩ :=
    exists_regular_neighbourhood u z e huz he U (hUo.mem_nhds hz)
  obtain ⟨s, a, b, hzI, hsz, hs, hsW, hright⟩ :=
    exists_smooth_section_on_interval u z e huz he W (hWo.mem_nhds hzW)
  let V := W ∩ u ⁻¹' Ioo a b
  have hVo : IsOpen V :=
    (hu.contDiffOn.continuousOn.mono hWU).isOpen_inter_preimage hWo isOpen_Ioo
  have hzV : z ∈ V := ⟨hzW, hzI⟩
  have hVU : V ⊆ U := fun w hw => hWU hw.1
  have hsV : MapsTo s (Ioo a b) V := by
    intro t ht
    exact ⟨hsW ht, by simpa [hright t ht] using ht⟩
  apply affine_relation_of_harmonic_levels_and_section u v U V (Ioo a b) s hU hVo
    ⟨z, hzV⟩ hVU isOpen_Ioo (isConnected_Ioo (hzI.1.trans hzI.2))
    (fun w hw => hw.2) hsV hright hs hu hv
  · intro x hx y hy hxy
    exact hlevels x (hVU hx) y (hVU hy) hxy
  · intro w hw
    rcases hecoord with rfl | rfl
    · exact Or.inl (hWreg w hw.1)
    · exact Or.inr (hWreg w hw.1)

/-- A nonconstant differentiable function on a connected plane domain has
a point with a nonzero coordinate derivative. -/
theorem exists_regular_point_of_nonconstant
    (u : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : DifferentiableOn ℝ u U)
    (hnon : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y) :
    ∃ z ∈ U, fderiv ℝ u z 1 ≠ 0 ∨ fderiv ℝ u z Complex.I ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : EqOn (fderiv ℝ u) 0 U := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ u z w = 0
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      fderiv ℝ u z w = fderiv ℝ u z (w.re • (1 : ℂ) + w.im • Complex.I) :=
        congrArg (fderiv ℝ u z) hw
      _ = 0 := by
        rw [map_add, map_smul, map_smul, (h z hz).1, (h z hz).2]
        simp
  obtain ⟨x, hx, y, hy, hxy⟩ := hnon
  exact hxy (hUo.is_const_of_fderiv_eq_zero hU hu hzero hx hy)

/-- The forward affine-uniqueness implication on a connected plane domain,
following the manuscript's regular-point factorisation, harmonic chain
rule, and identity theorem. No local section or factor is an input. -/
theorem affine_relation_of_nonconstant_harmonic_levels
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hnon : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y)
    (hlevels : ∀ x ∈ U, ∀ y ∈ U, u x = u y → v x = v y) :
    ∃ a b : ℝ, EqOn v (fun w => a * u w + b) U := by
  obtain ⟨z, hz, hreg⟩ := exists_regular_point_of_nonconstant u U hUo hU
    (hu.contDiffOn.differentiableOn (by norm_num)) hnon
  exact affine_relation_of_harmonic_levels_at_regular_point u v U hUo hU hu hv
    hlevels z hz hreg

end MCWDClassification
