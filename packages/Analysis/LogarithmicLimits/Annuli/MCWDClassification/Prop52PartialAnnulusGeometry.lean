module
public import MCWDClassification.LocalPowerDiscGeometry
public import MCWDClassification.AnnulusBoundaryCollars
public import MCWDClassification.ClosedSubbandIdentification

@[expose] public section
open Set Function Metric
noncomputable section
namespace MCWDClassification

/-- The closure of a genuine positive-radius round annulus includes exactly
its two boundary circles. -/
theorem prop52_closure_round_annulus {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    closure {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} = {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
  have hb := ha.trans hab
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · have hcl : closure {z : ℂ | Real.log a < z.re ∧ z.re < Real.log b} =
        {z : ℂ | Real.log a ≤ z.re ∧ z.re ≤ Real.log b} := by
      have h := Complex.closure_reProdIm (Ioo (Real.log a) (Real.log b)) (univ : Set ℝ)
      rw [closure_Ioo (Real.log_lt_log ha hab).ne, closure_univ] at h
      have h₁ : (Ioo (Real.log a) (Real.log b) ×ℂ (univ : Set ℝ)) =
          {z : ℂ | Real.log a < z.re ∧ z.re < Real.log b} := by
        ext z; simp [Complex.mem_reProdIm]
      have h₂ : (Icc (Real.log a) (Real.log b) ×ℂ (univ : Set ℝ)) =
          {z : ℂ | Real.log a ≤ z.re ∧ z.re ≤ Real.log b} := by
        ext z; simp [Complex.mem_reProdIm]
      rwa [h₁, h₂] at h
    rw [← exp_image_closed_vertical_strip a b ha hb, ← hcl,
      ← exp_image_vertical_strip a b ha hb]
    exact Complex.continuous_exp.continuousOn.image_closure

/-- Restricting an actual open plane coordinate to a compact radial band
produces a bounded Jordan-bordered annulus with the two expected curves. -/
theorem prop52_partial_coordinate_annulus_geometry
    (e : OpenPartialHomeomorph ℂ ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hS : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ e.source) :
    IsOpen (e '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ∧
    IsConnected (e '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) ∧
    IsCompact (closure (e '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})) ∧
    closure (e '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) =
      e '' {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ∧
    frontier (e '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) =
      e '' sphere (0 : ℂ) a ∪ e '' sphere (0 : ℂ) b ∧
    TauCeti.IsJordanCurve (e '' sphere (0 : ℂ) a) ∧
    TauCeti.IsJordanCurve (e '' sphere (0 : ℂ) b) ∧
    Disjoint (e '' sphere (0 : ℂ) a) (e '' sphere (0 : ℂ) b) := by
  let U : Set ℂ := {z | a < ‖z‖ ∧ ‖z‖ < b}
  let Q : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hUQ : U ⊆ Q := fun _ h => ⟨h.1.le, h.2.le⟩
  have hUS := hUQ.trans hS
  have hQa : sphere (0 : ℂ) a ⊆ Q := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz.ge, hz ▸ hab.le⟩
  have hQb : sphere (0 : ℂ) b ⊆ Q := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ hab.le, hz.le⟩
  have hO : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hQ : IsCompact Q := isCompact_closed_radial_band a b
  have hImO : IsOpen (e '' U) := e.symm.isOpen_image_symm_of_subset_target hO hUS
  have hcl : closure (e '' U) = e '' Q := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono hUQ)
        (hQ.image_of_continuousOn (e.continuousOn.mono hS)).isClosed
    · have hc : ContinuousOn e (closure U) := by
        rw [prop52_closure_round_annulus ha hab]
        exact e.continuousOn.mono hS
      simpa only [U, prop52_closure_round_annulus ha hab] using hc.image_closure
  have hfr : frontier (e '' U) = e '' sphere (0 : ℂ) a ∪ e '' sphere (0 : ℂ) b := by
    rw [hImO.frontier_eq, hcl, ← (e.injOn.mono hS).image_sdiff_subset hUQ, ← image_union]
    congr 1
    ext z
    simp only [U, Set.mem_sdiff, mem_ofPred_eq, mem_union,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, hn⟩
      rcases eq_or_lt_of_le h₁ with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm h₂ (le_of_not_gt (fun h' => hn ⟨h, h'⟩)))
    · rintro (h | h)
      · exact ⟨⟨h.ge, h ▸ hab.le⟩, fun hn => (ne_of_gt hn.1) h⟩
      · exact ⟨⟨h ▸ hab.le, h.le⟩, fun hn => (ne_of_lt hn.2) h⟩
  have hne : U.Nonempty := by
    refine ⟨((a+b)/2 : ℝ), ?_⟩
    change a < ‖(((a+b)/2 : ℝ) : ℂ)‖ ∧ ‖(((a+b)/2 : ℝ) : ℂ)‖ < b
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    constructor <;> linarith
  refine ⟨hImO, (show IsConnected U from ⟨hne, isPreconnected_round_annulus a b ha (ha.trans hab)⟩).image
    e (e.continuousOn.mono hUS), hcl.symm ▸ hQ.image_of_continuousOn
    (e.continuousOn.mono hS), hcl, hfr,
    (TauCeti.isJordanCurve_sphere 0 ha).image (e.continuousOn.mono (hQa.trans hS))
      (e.injOn.mono (hQa.trans hS)),
    (TauCeti.isJordanCurve_sphere 0 (ha.trans hab)).image (e.continuousOn.mono (hQb.trans hS))
      (e.injOn.mono (hQb.trans hS)), ?_⟩
  apply disjoint_left.mpr
  rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hyx' := e.injOn (hQb hy |> hS) (hQa hx |> hS) hyx
  subst y
  have hxa := mem_sphere_zero_iff_norm.mp hx
  have hxb := mem_sphere_zero_iff_norm.mp hy
  linarith
end MCWDClassification


