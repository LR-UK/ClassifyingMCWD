module
public import MCWDClassification.ActualSelectedInnerFiniteRelativeCurves
public import MCWDClassification.PhysicalAxisFrame
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The SAME certified original physical frames instantiate the actual
selected inner curve factory. All axis, endpoint and open-edge inputs are
derived from the retained frame and original graph, without reselection. -/
theorem physical_frame_selected_inner_finite_actual_relative_curves
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hΩcompact : IsCompact (closure Ω))
    (hsupport : frontier W ⊆ S)
    (V : Finset S) (G HR HP : Finset (Set S)) (hRG : HR ⊆ G) (hPG : HP ⊆ G)
    (hRP : Disjoint HR HP)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (hcover : (⋃ B ∈ G,B) = univ)
    (frame : G → PhysicalAxisFrame S) (hFrame : ∀ i,(frame i).Certifies i.val V)
    (hedgeopen : ∀ i : G,IsOpen (i.val \ (V : Set S)))
    (hrelative : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ B ∈ HR,(Subtype.val : S → ℂ) '' (B \ (V : Set S)))
    (hselected : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier W)
    (hperipheral : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier Ω)
    (hpercover : (frontier W \ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) ⊆
      ⋃ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) :
    let edge : HR → G := fun i => ⟨i,hRG i.property⟩
    ∃ Z : Finset ℂ,(Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
        let K := selectedAxisObstacle Z ((fun i => (frame i).axis) ∘ edge) ((fun i => (frame i).scale) ∘ edge) ((fun i => (frame i).lower) ∘ edge) ((fun i => (frame i).upper) ∘ edge) ρ h
        let A := W \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier W) ∧ IsOpen A ∧ A ⊆ Ω ∧ closure A ∩ Ω ⊆ W ∧
          (frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Ω)).Finite ∧
          (∀ p ∈ frontier A,p ∉ Ω → p ∈ closure ((frontier A ∩ frontier Ω) \ {p})) ∧
          ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier A ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
            ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
              (localCurve : ∀ C,Idx C → ActualRelativeCurve Ω),
              (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) ∧
              (∀ C i,OriginalJordanRelativeCurveWitness C.val Ω (localCurve C i)) ∧
              ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Ω,
                (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                (⋃ z,(c z).relativeCarrier) = frontier A ∩ Ω ∧
                (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z) := by
  apply actual_selected_inner_finite_actual_relative_curves hW hWΩ hΩ hΩreg hΩcompact
    hsupport V G HR HP hRG hPG hRP hpair hcover
    (fun i => (frame i).param) (fun i => (frame i).axis)
    (fun i => (hFrame i).inverse_analytic) (fun i => (frame i).scale)
    (fun i => (frame i).lower) (fun i => (frame i).upper)
    (fun i => (hFrame i).scale_ne) (fun i => (hFrame i).lower_lt_upper)
    (fun i => (hFrame i).axis_target) (fun i t ht => ?_)
    (fun i => (hFrame i).closed_carrier) (fun i => (hFrame i).open_carrier)
    (fun i => (hFrame i).open_carrier ▸ hedgeopen i)
    hrelative hselected hperipheral hpercover
  exact ((hFrame i).ambient_param t ht).symm.trans ((hFrame i).ambient_axis t)
end MCWDClassification
