module
public import MCWDClassification.JordanTwoOutsideRelativeCrosscuts
public import MCWDClassification.JordanInteriorActualTraversal
public import MCWDClassification.FiniteActualRelativeCurveAssembly
public import MCWDClassification.IntrinsicFiniteFrontierRestriction
public import MCWDClassification.JordanPeripheralNondegeneracy
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Transparent provenance ONLY: an unchanged actual loop on the original
Jordan carrier, or an affine subinterval of one retained injective circle
path in that carrier, including its exact original variation identity.
This is an OUTPUT witness, never an extraction/length hypothesis. -/
def OriginalJordanRelativeCurveWitness (C Ω : Set ℂ) (c : ActualRelativeCurve Ω) : Prop :=
  (∃ (x y : C),x ≠ y ∧ ∃ (e : C ≃ₜ Circle) (q : Path x y) (r : Path y x),
    Injective q ∧ Injective r ∧
    (∀ t,q t = e.symm (Circle.path (e x) (e y) t)) ∧
    (∀ t,r t = e.symm (Circle.path (e y) (e x) t)) ∧
    Disjoint (q '' Ioo (0 : unitInterval) 1) (r '' Ioo (0 : unitInterval) 1) ∧
    range q ∪ range r = univ ∧
    (∀ t,c.trace t = ((q.trans r) t : ℂ)) ∧ c.relativeCarrier = C) ∨
  (∃ (x y : C),x ≠ y ∧ ∃ (e : C ≃ₜ Circle) (q : Path x y),
    Injective q ∧ (∀ t,q t = e.symm (Circle.path (e x) (e y) t)) ∧
    ∃ a b : ℝ,0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      (∀ t : unitInterval,c.trace t = (q.extend (a+(b-a)*(t : ℝ)) : ℂ)) ∧
      c.relativeCarrier = (fun t => (q.extend t : ℂ)) '' Ioo a b ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (c.trace t : OnePoint ℂ)) univ =
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q.extend t : OnePoint ℂ)) (Icc a b))

/-- One actual Jordan component yields a finite family of original relative
curves. The interior/full-loop and two-outside/subinterval cases are
constructed separately; no curve family or metric budget is assumed. -/
theorem jordan_finite_actual_relative_curves
    {C Ω : Set ℂ} (hC : TauCeti.IsJordanCurve C) (hΩ : IsOpen Ω)
    (hCcl : C ⊆ closure Ω)
    (hfinite : (frontier ((Subtype.val : C → ℂ) ⁻¹' Ω)).Finite)
    (hcase : C ⊆ Ω ∨ ∃ x ∈ C \ Ω,∃ y ∈ C \ Ω,x ≠ y) :
    ∃ (Idx : Type) (_ : Fintype Idx) (c : Idx → ActualRelativeCurve Ω),
      (∀ i j,i ≠ j → Disjoint (c i).relativeCarrier (c j).relativeCarrier) ∧
      (⋃ i,(c i).relativeCarrier) = C ∩ Ω ∧
      (∀ i,(c i).relativeCarrier ⊆ C) ∧
      ∀ i,OriginalJordanRelativeCurveWitness C Ω (c i) := by
  classical
  rcases hcase with hinside | ⟨x,hx,y,hy,hxy⟩
  · obtain ⟨x,y,hxy,e,q,r,hq,hr,hqe,hre,hdis,hfull,γ,c,hγdef,_hγ,ht,hc⟩ :=
      interior_jordan_actual_relative_loop_with_traversal hC hinside
    refine ⟨Unit,inferInstance,(fun _ => c),?_,?_,?_,?_⟩
    · intro i j hne
      exact False.elim (hne (Subsingleton.elim _ _))
    · simpa only [iUnion_const,hc] using (inter_eq_left.mpr hinside : C ∩ Ω = C).symm
    · intro _
      rw [hc]
    · intro _
      left
      refine ⟨x,y,hxy,e,q,r,hq,hr,hqe,hre,hdis,hfull,?_,hc⟩
      intro t
      rw [ht t,hγdef]
      rfl
  · let xx : C := ⟨x,hx.1⟩
    let yy : C := ⟨y,hy.1⟩
    have hne : xx ≠ yy := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨e,q,r,hq,hr,hqe,hre,Idx,inst,c,hdis,hcover,hpath⟩ :=
      jordan_two_outside_actual_relative_crosscuts hC hΩ hCcl hfinite xx yy hne hx.2 hy.2
    refine ⟨Idx,inst,c,hdis,hcover,?_,?_⟩
    · intro i z hz
      have hm : z ∈ C ∩ Ω := hcover ▸ mem_iUnion.mpr ⟨i,hz⟩
      exact hm.1
    · intro i
      obtain ⟨a,b,ha,hab,hb,hbranch⟩ := hpath i
      right
      rcases hbranch with hqbranch | hrbranch
      · exact ⟨xx,yy,hne,e,q,hq,hqe,a,b,ha,hab,hb,hqbranch⟩
      · exact ⟨yy,xx,hne.symm,e,r,hr,hre,a,b,ha,hab,hb,hrbranch⟩

/-- ONE finite family for the WHOLE original finite Jordan frontier. Each
local actual curve remains literal at its Sigma index; intrinsic transition
finiteness on each component is DERIVED from that on the original K. -/
theorem finite_jordan_frontier_actual_relative_curves
    {K Ω : Set ℂ} (hΩ : IsOpen Ω) (J : Finset (Set ℂ))
    (hcover : (⋃ C ∈ J,C) = K) (hJ : ∀ C ∈ J,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D)
    (hKcl : K ⊆ closure Ω)
    (hfinite : (frontier ((Subtype.val : K → ℂ) ⁻¹' Ω)).Finite)
    (hcase : ∀ C ∈ J,C ⊆ Ω ∨ ∃ x ∈ C \ Ω,∃ y ∈ C \ Ω,x ≠ y) :
    ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
      (localCurve : ∀ C,Idx C → ActualRelativeCurve Ω),
      (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) ∧
      (∀ C i,OriginalJordanRelativeCurveWitness C.val Ω (localCurve C i)) ∧
      ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Ω,
        (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
        (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
        (⋃ z,(c z).relativeCarrier) = K ∩ Ω ∧
        (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
        ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z) := by
  classical
  have hCK (C : J) : C.val ⊆ K := fun x hx => hcover ▸ mem_iUnion₂.mpr ⟨C.val,C.property,hx⟩
  have hlocal (C : J) := jordan_finite_actual_relative_curves (hJ C.val C.property) hΩ
    ((hCK C).trans hKcl) (finite_intrinsic_frontier_of_subset (hCK C) hfinite) (hcase C.val C.property)
  choose Idx inst localCurve hlocalDis hlocalCover hlocalInside hlocalWitness using hlocal
  let : ∀ C,Fintype (Idx C) := inst
  obtain ⟨c,hc,hd,hunion,hinside⟩ := finite_disjoint_relative_curve_families_sigma
    J hdis Idx localCurve hlocalDis hlocalInside hlocalCover
  refine ⟨Idx,inst,localCurve,hlocalCover,hlocalWitness,c,hc,hd,?_,hinside,?_⟩
  · simpa only [hcover] using hunion
  · intro z
    rw [hc z.1 z.2]
    exact hlocalWitness z.1 z.2

/-- Peripheral accumulation supplies the two-outside qualification itself.
All extracted paths and the final family are then derived as above. -/
theorem finite_jordan_frontier_actual_relative_curves_of_peripheral_accumulation
    {K Ω : Set ℂ} (hΩ : IsOpen Ω) (J : Finset (Set ℂ))
    (hcover : (⋃ C ∈ J,C) = K) (hJ : ∀ C ∈ J,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D)
    (hKcl : K ⊆ closure Ω)
    (hfinite : (frontier ((Subtype.val : K → ℂ) ⁻¹' Ω)).Finite)
    (haccum : ∀ p ∈ K,p ∉ Ω → p ∈ closure ((K ∩ frontier Ω) \ {p})) :
    ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
      (localCurve : ∀ C,Idx C → ActualRelativeCurve Ω),
      (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) ∧
      (∀ C i,OriginalJordanRelativeCurveWitness C.val Ω (localCurve C i)) ∧
      ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Ω,
        (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
        (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
        (⋃ z,(c z).relativeCarrier) = K ∩ Ω ∧
        (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
        ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z) :=
  finite_jordan_frontier_actual_relative_curves hΩ J hcover hJ hdis hKcl hfinite
    (finite_jordan_family_two_outside_points_of_peripheral_accumulation hΩ J hcover hJ hdis haccum)
end MCWDClassification
