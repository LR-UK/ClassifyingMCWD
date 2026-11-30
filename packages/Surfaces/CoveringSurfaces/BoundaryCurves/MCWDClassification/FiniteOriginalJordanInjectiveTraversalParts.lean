module
public import MCWDClassification.OriginalJordanInjectiveTraversalParts
public import Mathlib.Basic.ENNReal.BigOperators
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators unitInterval
namespace MCWDClassification

/-- The finite parent family is split into ORIGINAL injective traversal
parts, then assembled by literal Sigma indices. Global open-image
disjointness follows from parent-carrier disjointness, while the TOTAL
metric variation is preserved EXACTLY, even at infinity. No path split,
metric bound, finiteness of variation or final-family conclusion is an input. -/
theorem finite_original_jordan_relative_curve_injective_parts
    {Y : Type*} [PseudoEMetricSpace Y] (F : ℂ → Y)
    {Idx : Type} [Fintype Idx] {Ω : Set ℂ}
    (C : Idx → Set ℂ) (c : Idx → ActualRelativeCurve Ω)
    (hw : ∀ i,OriginalJordanRelativeCurveWitness (C i) Ω (c i))
    (hParent : ∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) :
    ∃ (Part : Idx → Type) (_ : ∀ i,Fintype (Part i))
      (a b : ∀ i,Part i → ℂ) (γ : ∀ i j,Path (a i j) (b i j)),
      (∀ i j,Injective (γ i j)) ∧
      (∀ i j,γ i j '' Ioo (0 : I) 1 ⊆ (c i).relativeCarrier) ∧
      (∀ i j,range (γ i j) ⊆ closure (c i).relativeCarrier) ∧
      (∀ i j k,j ≠ k → Disjoint (γ i j '' Ioo (0 : I) 1) (γ i k '' Ioo (0 : I) 1)) ∧
      (∀ i,eVariationOn (fun t => F ((c i).trace t)) univ =
        ∑ j,eVariationOn (fun t => F (γ i j t)) univ) ∧
      ∃ Γ : ∀ z : (Σ i,Part i),Path (a z.1 z.2) (b z.1 z.2),
        (∀ i j,Γ ⟨i,j⟩ = γ i j) ∧
        (∀ z,Injective (Γ z)) ∧
        (∀ z,Γ z '' Ioo (0 : I) 1 ⊆ (c z.1).relativeCarrier) ∧
        (∀ z,range (Γ z) ⊆ closure (c z.1).relativeCarrier) ∧
        (∀ z w,z ≠ w → Disjoint (Γ z '' Ioo (0 : I) 1) (Γ w '' Ioo (0 : I) 1)) ∧
        (∑ i,eVariationOn (fun t => F ((c i).trace t)) univ) =
          ∑ z,eVariationOn (fun t => F (Γ z t)) univ := by
  classical
  have hparts (i : Idx) := original_jordan_relative_curve_injective_parts F (c i) (hw i)
  choose Part inst a b γ hInjective hOpen hClosure hDis hVar using hparts
  let : ∀ i,Fintype (Part i) := inst
  let Γ : ∀ z : (Σ i,Part i),Path (a z.1 z.2) (b z.1 z.2) := fun z => γ z.1 z.2
  refine ⟨Part,inst,a,b,γ,hInjective,hOpen,hClosure,hDis,hVar,
    Γ,(fun _ _ => rfl),(fun z => hInjective z.1 z.2),
    (fun z => hOpen z.1 z.2),(fun z => hClosure z.1 z.2),?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ hne
    by_cases hik : i = k
    · subst k
      exact hDis i j l (fun hjl => hne (congrArg (Sigma.mk i) hjl))
    · exact (hParent i k hik).mono (hOpen i j) (hOpen k l)
  · calc
      _ = ∑ i,∑ j,eVariationOn (fun t => F (γ i j t)) univ :=
        Finset.sum_congr rfl (fun i _ => hVar i)
      _ = _ := (Fintype.sum_sigma (fun z : (Σ i,Part i) => eVariationOn (fun t => F (γ z.1 z.2 t)) univ)).symm
end MCWDClassification
