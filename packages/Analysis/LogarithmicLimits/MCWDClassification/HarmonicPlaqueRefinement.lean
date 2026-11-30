module
public import MCWDClassification.HarmonicAffineFromLeaves
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Function InnerProductSpace
noncomputable section
namespace MCWDClassification

/-- Constancy on the connected leaves of one nonconstant harmonic function
forces equality of connected leaves when the other function is also
nonconstant. The affine coefficient cannot vanish. -/
theorem harmonic_plaques_eq_of_leaf_constancy
    (u v : ℂ → ℝ) (U : Set ℂ) (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hun : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y)
    (hvn : ∃ x ∈ U, ∃ y ∈ U, v x ≠ v y)
    (hleaf : ∀ x ∈ U, ∀ y ∈ connectedComponentIn ({w | u w = u x} ∩ U) x,
      v y = v x) :
    ∀ x ∈ U, connectedComponentIn ({w | u w = u x} ∩ U) x =
      connectedComponentIn ({w | v w = v x} ∩ U) x := by
  obtain ⟨a, b, hab⟩ := affine_relation_of_nonconstant_harmonic_leaves
    u v U hUo hU hu hv hun hleaf
  apply (harmonic_leaves_iff_nonzero_affine u v U hUo hU hu hv hun).mpr
  refine ⟨a, b, ?_, hab⟩
  intro ha
  obtain ⟨x, hx, y, hy, hxy⟩ := hvn
  have hxv : v x = b := by simpa only [ha, zero_mul, zero_add] using hab hx
  have hyv : v y = b := by simpa only [ha, zero_mul, zero_add] using hab hy
  exact hxy (hxv.trans hyv.symm)

/-- A foliation refining harmonic levels has exactly the same local plaques
on a connected coordinate neighbourhood where both potentials are
nonconstant harmonic functions. The refinement is only used to obtain
constancy; equality of plaques is a conclusion, not a hypothesis. -/
theorem harmonic_plaques_eq_of_foliation_refinement
    (C : SingularAnalyticFoliation ℂ) (u v : ℂ → ℝ) (U : Set ℂ)
    (hUo : IsOpen U) (hU : IsPreconnected U)
    (hu : HarmonicOnNhd u U) (hv : HarmonicOnNhd v U)
    (hun : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y)
    (hvn : ∃ x ∈ U, ∃ y ∈ U, v x ≠ v y)
    (hmodel : ∀ x ∈ U, connectedComponentIn (C.leaf x ∩ U) x =
      connectedComponentIn ({w | u w = u x} ∩ U) x)
    (hrefine : ∀ x ∈ U, C.leaf x ⊆ levelComponent v x) :
    ∀ x ∈ U, connectedComponentIn (C.leaf x ∩ U) x =
      connectedComponentIn ({w | v w = v x} ∩ U) x := by
  have hleaves := harmonic_plaques_eq_of_leaf_constancy u v U hUo hU hu hv hun hvn (by
    intro x hx y hy
    rw [← hmodel x hx] at hy
    have hyC : y ∈ C.leaf x := (connectedComponentIn_subset _ _ hy).1
    exact levelComponent_subset v x (hrefine x hx hyC))
  intro x hx
  exact (hmodel x hx).trans (hleaves x hx)

end MCWDClassification
