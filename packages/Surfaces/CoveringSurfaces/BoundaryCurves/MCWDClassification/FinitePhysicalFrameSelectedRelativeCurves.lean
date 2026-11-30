module
public import MCWDClassification.PhysicalFrameSelectedRelativeCurves
public import MCWDClassification.FiniteNestedPositiveWindows
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- ANY requested finite collection uses ONE common radius and width,
while retaining its literal relative edge labels, original frames and
actual Jordan/relative-curve witnesses. No variation bound is asserted. -/
theorem finite_physical_frame_selected_inner_actual_relative_curves
    (M : ℕ) {S Ω : Set ℂ} (W : Fin M → Set ℂ)
    (hW : ∀ k,IsOpen (W k)) (hWΩ : ∀ k,W k ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hΩcompact : IsCompact (closure Ω))
    (hsupport : ∀ k,frontier (W k) ⊆ S)
    (V : Finset S) (G : Finset (Set S)) (HR HP : Fin M → Finset (Set S))
    (hRG : ∀ k,HR k ⊆ G) (hPG : ∀ k,HP k ⊆ G)
    (hRP : ∀ k,Disjoint (HR k) (HP k))
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (hcover : (⋃ B ∈ G,B) = univ)
    (frame : G → PhysicalAxisFrame S) (hFrame : ∀ i,(frame i).Certifies i.val V)
    (hedgeopen : ∀ i : G,IsOpen (i.val \ (V : Set S)))
    (hrelative : ∀ k,(frontier (W k) ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ B ∈ HR k,(Subtype.val : S → ℂ) '' (B \ (V : Set S)))
    (hselected : ∀ k,∀ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier (W k))
    (hperipheral : ∀ k,∀ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier Ω)
    (hpercover : ∀ k,(frontier (W k) \ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) ⊆
      ⋃ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) :
    let edge : ∀ k : Fin M,HR k → G := fun k i => ⟨i,hRG k i.property⟩
    ∃ Z : Fin M → Finset ℂ,
      (∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,∀ k : Fin M,
        let K := selectedAxisObstacle (Z k) ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k)) ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) ρ h
        let A := W k \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier (W k)) ∧ IsOpen A ∧ A ⊆ Ω ∧ closure A ∩ Ω ⊆ W k ∧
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
  classical
  dsimp only
  let edge : ∀ k : Fin M,HR k → G := fun k i => ⟨i,hRG k i.property⟩
  have hex (k : Fin M) := physical_frame_selected_inner_finite_actual_relative_curves
    (hW k) (hWΩ k) hΩ hΩreg hΩcompact (hsupport k) V G (HR k) (HP k)
    (hRG k) (hPG k) (hRP k) hpair hcover frame hFrame hedgeopen
    (hrelative k) (hselected k) (hperipheral k) (hpercover k)
  choose Z hZ R hR hsmall using hex
  let P : Fin M → ℝ → ℝ → Prop := fun k ρ h =>
        let K := selectedAxisObstacle (Z k) ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k)) ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) ρ h
        let A := W k \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier (W k)) ∧ IsOpen A ∧ A ⊆ Ω ∧ closure A ∩ Ω ⊆ W k ∧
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
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z)
  obtain ⟨r,hr,hcommon⟩ := finite_nested_positive_windows P (fun k => ⟨R k,hR k,hsmall k⟩)
  exact ⟨Z,hZ,r,hr,hcommon⟩
end MCWDClassification
