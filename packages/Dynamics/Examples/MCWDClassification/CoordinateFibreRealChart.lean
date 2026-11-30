module
public import MCWDClassification.CoordinateConnectedFibres

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

private theorem continuous_horizontal_parameter (t : ℝ) :
    Continuous (fun s : ℝ => (⟨s, t⟩ : ℂ)) := by
  have heq : (fun s : ℝ => (⟨s, t⟩ : ℂ)) =
      (fun s : ℝ => (s : ℂ) + (t : ℂ) * Complex.I) := by
    funext s
    apply Complex.ext <;> simp
  rw [heq]
  fun_prop
/--Source: source/MCWD.pdf.                    
                                                                         
                                         -/
def coordinateFibreRealHomeomorph
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) (t : ℝ) :
    ↥({x : X | (e x).im = t} ∩ e.source) ≃ₜ {s : ℝ // (⟨s, t⟩ : ℂ) ∈ e.target} where
  toFun x := ⟨(e x).re, by
    have h : (⟨(e x).re, t⟩ : ℂ) = e x := by
      exact Complex.ext rfl (show (e x).im = t from x.property.1).symm
    rw [h]
    exact e.map_source x.property.2⟩
  invFun s := ⟨e.symm (⟨s, t⟩ : ℂ), by
    refine ⟨?_, e.map_target s.property⟩
    change (e (e.symm (⟨s, t⟩ : ℂ))).im = t
    simp only [e.right_inv s.property]⟩
  left_inv x := by
    apply Subtype.ext
    have h : (⟨(e x).re, t⟩ : ℂ) = e x := by
      exact Complex.ext rfl (show (e x).im = t from x.property.1).symm
    change e.symm (⟨(e x).re, t⟩ : ℂ) = x
    rw [h, e.left_inv x.property.2]
  right_inv s := by
    apply Subtype.ext
    change (e (e.symm (⟨s, t⟩ : ℂ))).re = s
    simp only [e.right_inv s.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Complex.continuous_re.comp (e.continuousOn.comp_continuous
      continuous_subtype_val (fun x => x.property.2))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply e.continuousOn_symm.comp_continuous
    · exact (continuous_horizontal_parameter t).comp continuous_subtype_val
    · exact fun s => s.property

theorem isOpen_coordinate_real_target
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) (t : ℝ) :
    IsOpen {s : ℝ | (⟨s, t⟩ : ℂ) ∈ e.target} := by
  have hc := continuous_horizontal_parameter t
  exact e.open_target.preimage hc

end MCWDClassification
