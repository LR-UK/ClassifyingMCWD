module
public import MCWDClassification.JordanTwoComplementaryPaths
public import MCWDClassification.AhlforsActualRelativeCurves
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- An interior loop retains its TWO injective complementary ORIGINAL
circle paths and literal concatenation, not merely the Jordan range.
Thus the output preserves the non-backtracking traversal needed by later
variation accounting. No loop/cap/metric witness is assumed. -/
theorem interior_jordan_actual_relative_loop_with_traversal
    {C Ω : Set ℂ} (hC : TauCeti.IsJordanCurve C) (hinside : C ⊆ Ω) :
    ∃ (x y : C),x ≠ y ∧ ∃ (e : C ≃ₜ Circle) (q : Path x y) (r : Path y x),
      Injective q ∧ Injective r ∧
      (∀ t,q t = e.symm (Circle.path (e x) (e y) t)) ∧
      (∀ t,r t = e.symm (Circle.path (e y) (e x) t)) ∧
      Disjoint (q '' Ioo (0 : unitInterval) 1) (r '' Ioo (0 : unitInterval) 1) ∧
      range q ∪ range r = univ ∧
      ∃ (γ : Path (x : ℂ) (x : ℂ)) (c : ActualRelativeCurve Ω),
        γ = (q.trans r).map continuous_subtype_val ∧ range γ = C ∧
        (∀ t,c.trace t = γ t) ∧ c.relativeCarrier = C := by
  obtain ⟨x,hx,y,hy,hne⟩ := Set.not_subsingleton_iff.mp hC.not_subsingleton
  let xx : C := ⟨x,hx⟩
  let yy : C := ⟨y,hy⟩
  have hxy : xx ≠ yy := fun h => hne (congrArg Subtype.val h)
  obtain ⟨e,q,r,hq,hr,hqe,hre,hdis,_hopen,hcover⟩ :=
    jordan_subtype_two_complementary_injective_paths hC xx yy hxy
  let γ : Path x x := (q.trans r).map continuous_subtype_val
  have hγ : range γ = C := by
    change range ((Subtype.val : C → ℂ) ∘ (q.trans r)) = C
    rw [Set.range_comp,Path.trans_range,hcover,image_univ,Subtype.range_coe]
  let c : ActualRelativeCurve Ω := .loop γ (hγ.symm ▸ hC) (hγ ▸ hinside)
  exact ⟨xx,yy,hxy,e,q,r,hq,hr,hqe,hre,hdis,hcover,γ,c,rfl,hγ,(fun _ => rfl),hγ⟩
end MCWDClassification
