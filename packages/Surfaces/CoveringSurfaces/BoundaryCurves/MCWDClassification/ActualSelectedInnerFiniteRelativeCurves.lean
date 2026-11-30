module
public import MCWDClassification.FiniteJordanFrontierActualRelativeCurves
public import MCWDClassification.ActualSelectedInnerFiniteTransitions
public import MCWDClassification.ActualSelectedInnerPeripheralAccumulation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The SAME actual selected inner region supplies ONE finite actual relative
curve family. Intrinsic finite transitions and nondegenerate peripheral
contacts are derived from the retained original graph; only radius/width
thresholds are intersected. No curve, drawing or length budget is assumed.
All local original loop/circle-path subinterval witnesses remain visible. -/
theorem actual_selected_inner_finite_actual_relative_curves
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hΩcompact : IsCompact (closure Ω))
    (hsupport : frontier W ⊆ S)
    (V : Finset S) (G HR HP : Finset (Set S)) (hRG : HR ⊆ G) (hPG : HP ⊆ G)
    (hRP : Disjoint HR HP)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (hcover : (⋃ B ∈ G,B) = univ)
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hedgeopen : ∀ i : G,IsOpen (δ i '' Ioo (a i) (b i)))
    (hrelative : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ B ∈ HR,(Subtype.val : S → ℂ) '' (B \ (V : Set S)))
    (hselected : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier W)
    (hperipheral : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier Ω)
    (hpercover : (frontier W \ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) ⊆
      ⋃ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) :
    let edge : HR → G := fun i => ⟨i,hRG i.property⟩
    ∃ Z : Finset ℂ,(Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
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
  classical
  let edge : HR → G := fun i => ⟨i,hRG i.property⟩
  obtain ⟨Z,hZ,Rf,hRf,hfiniteData⟩ := actual_selected_inner_finite_relative_transitions
    hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair hcover
    δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hrelative hselected hperipheral hpercover
  obtain ⟨Zp,hZp,Rp,hRp,haccData⟩ := actual_selected_inner_peripheral_accumulation
    hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair
    δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hrelative hselected hperipheral hpercover
  have hZeq : Zp = Z := Finset.coe_injective (hZp.trans hZ.symm)
  subst Zp
  refine ⟨Z,hZ,min Rf Rp,lt_min hRf hRp,?_⟩
  intro ρ hρ
  obtain ⟨ηf,hηf,hf⟩ := hfiniteData ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ηp,hηp,hp⟩ := haccData ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  refine ⟨min ηf ηp,lt_min hηf hηp,?_⟩
  intro h hh
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  let A := W \ K
  obtain ⟨hK,hthick,hA,hcl,⟨J,hJcover,hJ,hJdis⟩,_hmarkers,hfinite⟩ :=
    hf h ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  have hacc := (hp h ⟨hh.1,hh.2.trans (min_le_right _ _)⟩).2.2.2.2.2
  have hAΩ : A ⊆ Ω := sdiff_subset.trans hWΩ
  have hfrontcl : frontier A ⊆ closure Ω := frontier_subset_closure.trans (closure_mono hAΩ)
  obtain ⟨Idx,inst,localCurve,hloccover,hlocwitness,c,hc,hdis,hunion,hinside,hwitness⟩ :=
    finite_jordan_frontier_actual_relative_curves_of_peripheral_accumulation
      hΩ J hJcover hJ hJdis hfrontcl hfinite hacc
  exact ⟨hK,hthick,hA,hAΩ,hcl,hfinite,hacc,J,hJcover,hJ,hJdis,
    Idx,inst,localCurve,hloccover,hlocwitness,c,hc,hdis,hunion,hinside,hwitness⟩
end MCWDClassification
