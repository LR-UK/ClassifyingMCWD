module
public import MCWDClassification.RegularHarmonicPotential
public import MCWDClassification.HarmonicAffineFromRegularPoint

@[expose] public section
open Set Function Filter Metric InnerProductSpace
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Constancy on connected level components within U gives a local scalar
factor near a regular harmonic point. All leaves are restricted to U. -/
theorem exists_local_levels_of_harmonic_leaf_constancy
    (u v : ℂ → ℝ) (z e : ℂ) (hu : HarmonicAt u z)
    (he : fderiv ℝ u z e ≠ 0) (U : Set ℂ) (hU : U ∈ 𝓝 z)
    (hleaf : ∀ x ∈ U, ∀ y ∈ connectedComponentIn ({w | u w = u x} ∩ U) x,
      v y = v x) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, u x = u y → v x = v y := by
  obtain ⟨r, q, hr, hbU, hq, hd, hread⟩ :=
    exists_regular_harmonic_imaginary_potential u z e hu he U hU
  obtain ⟨V, hVo, hzV, hVb, hf⟩ := exists_regular_potential_connected_fibres
    q z (hq z (mem_ball_self hr)) hd (ball z r) isOpen_ball (mem_ball_self hr)
  have hVU := hVb.trans hbU
  refine ⟨V, hVo, hzV, hVU, ?_⟩
  intro x hx y hy hxy
  have hconn : IsPreconnected ({w | u w = u x} ∩ V) := by
    have heq : {w | u w = u x} ∩ V = {w | (q w).im = (q x).im} ∩ V := by
      ext w
      constructor <;> rintro ⟨h, hw⟩
      · exact ⟨by simpa only [mem_ofPred_eq, hread w (hVb hw), hread x (hVb hx)] using h, hw⟩
      · exact ⟨by simpa only [mem_ofPred_eq, hread w (hVb hw), hread x (hVb hx)] using h, hw⟩
    rw [heq]
    exact hf x
  have hsub : {w | u w = u x} ∩ V ⊆ connectedComponentIn ({w | u w = u x} ∩ U) x :=
    hconn.subset_connectedComponentIn ⟨rfl, hx⟩ (fun w hw => ⟨hw.1, hVU hw.2⟩)
  exact (hleaf x (hVU hx) y (hsub ⟨hxy.symm, hy⟩)).symm

/-- The manuscript's regular-point factorisation and identity theorem prove
an affine relation from constancy on connected leaves, without assuming
constancy across disconnected components of the same scalar level. -/
theorem affine_relation_of_nonconstant_harmonic_leaves
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hnon : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y)
    (hleaf : ∀ x ∈ U, ∀ y ∈ connectedComponentIn ({w | u w = u x} ∩ U) x,
      v y = v x) :
    ∃ a b : ℝ, EqOn v (fun w => a * u w + b) U := by
  obtain ⟨z, hz, hreg⟩ := exists_regular_point_of_nonconstant u U hUo hU
    (hu.contDiffOn.differentiableOn (by norm_num)) hnon
  obtain ⟨e, he⟩ : ∃ e : ℂ, fderiv ℝ u z e ≠ 0 := by
    rcases hreg with h | h
    · exact ⟨1, h⟩
    · exact ⟨Complex.I, h⟩
  obtain ⟨V, hVo, hzV, hVU, hl⟩ := exists_local_levels_of_harmonic_leaf_constancy
    u v z e (hu z hz) he U (hUo.mem_nhds hz) hleaf
  obtain ⟨r, hr, hbV⟩ := Metric.isOpen_iff.mp hVo z hzV
  have hbU := hbV.trans hVU
  obtain ⟨a, b, hab⟩ := affine_relation_of_harmonic_levels_at_regular_point
    u v (ball z r) isOpen_ball (convex_ball z r).isPreconnected
    (fun w hw => hu w (hbU hw)) (fun w hw => hv w (hbU hw))
    (fun x hx y hy hxy => hl x (hbV hx) y (hbV hy) hxy)
    z (mem_ball_self hr) hreg
  refine ⟨a, b, harmonic_affine_eqOn_of_local_eq hu hv hU hz a b ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
  exact hab hw

/--Source: source/MCWD.pdf.                  
                                                                    -/
theorem harmonic_leaves_iff_nonzero_affine
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hnon : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y) :
    (∀ x ∈ U, connectedComponentIn ({w | u w = u x} ∩ U) x =
      connectedComponentIn ({w | v w = v x} ∩ U) x) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ EqOn v (fun w => a * u w + b) U := by
  constructor
  · intro hl
    obtain ⟨a, b, hab⟩ := affine_relation_of_nonconstant_harmonic_leaves
      u v U hUo hU hu hv hnon (by
        intro x hx y hy
        rw [hl x hx] at hy
        exact (connectedComponentIn_subset _ _ hy).1)
    refine ⟨a, b, ?_, hab⟩
    intro ha
    have hconst : ∀ w ∈ U, v w = b := by
      intro w hw
      simpa only [ha, zero_mul, zero_add] using hab hw
    obtain ⟨x, hx, y, hy, hxy⟩ := hnon
    have hsub : U ⊆ {w | v w = v x} ∩ U := fun w hw => ⟨(hconst w hw).trans (hconst x hx).symm, hw⟩
    have hm : y ∈ connectedComponentIn ({w | v w = v x} ∩ U) x :=
      hU.subset_connectedComponentIn hx hsub hy
    rw [← hl x hx] at hm
    exact hxy ((connectedComponentIn_subset _ _ hm).1.symm)
  · rintro ⟨a, b, ha, hab⟩ x hx
    have heq : {w | u w = u x} ∩ U = {w | v w = v x} ∩ U := by
      ext w
      constructor <;> rintro ⟨h, hw⟩
      · refine ⟨?_, hw⟩
        change v w = v x
        rw [hab hw, hab hx]
        dsimp
        rw [show u w = u x from h]
      · refine ⟨?_, hw⟩
        change u w = u x
        have hvw : v w = v x := h
        rw [hab hw, hab hx] at hvw
        dsimp at hvw
        rwa [add_left_inj, mul_right_inj' ha] at hvw

    rw [heq]
end MCWDClassification


