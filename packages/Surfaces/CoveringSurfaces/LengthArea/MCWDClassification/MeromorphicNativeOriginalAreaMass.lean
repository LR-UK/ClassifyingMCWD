module
public import MCWDClassification.MeromorphicNativePieceAreaAggregation
public import MCWDClassification.SourceDualPhysicalRealMass
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology Graph ENNReal BigOperators
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Real normalized masses on the ORIGINAL finite source-dual labels,
derived from the SAME physical piece equivalence and actual area partition.
Zero off V(Q), nonnegative masses, exact total, and the conservative original
area bound are DERIVED. No area/charge dictionary, Euler or graph estimate
is an input; Q only carries its actual component vertex identity. -/
theorem forwardComponent_native_original_area_mass_dictionary
    {ι β : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ)
    (hpoly : ∀ i,Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i)) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let P := connectedComponentIn (C \ K) '' (C \ K)
    let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
    let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
    ∀ Q : Graph (Set C) β,[Q.Finite] →
      V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
        ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
      ∃ hP : P.Finite,letI := hP.fintype
      ∃ (x : P → ℂ) (Δ : P → TopologicalSpace.Opens ℂ) (e : V(Q) ≃ P) (M : Set C → ℝ),
        (∀ D,x D ∈ C \ K ∧ connectedComponentIn (C \ K) (x D) = D.val) ∧
        (∀ D,(Δ D : Set ℂ) = connectedComponentIn (Ω \ ⋃ i,A i) (f.representative (x D)) ∧
          IsConnected (Δ D : Set ℂ) ∧ (Δ D : Set ℂ) ⊆ Ω) ∧
        (∀ D : P,0 < ∫⁻ y in (Δ D : Set ℂ),σ y ∧
          (∫⁻ y in (Δ D : Set ℂ),σ y) ≠ ∞ ∧
          (∫⁻ y in (Δ D : Set ℂ),σ y) ≤ ∫⁻ y in Ω,σ y) ∧
        (∀ S : V(Q),(e S).val = (Subtype.val : C → ℂ) '' S.val) ∧
        (∀ S : V(Q),M S.val = (∫ z in (e S).val,δ z^2)/(∫⁻ y in (Δ (e S) : Set ℂ),σ y).toReal) ∧
        (∀ S : Set C,S ∉ V(Q) → M S = 0) ∧ (∀ S,0 ≤ M S) ∧
        (∫ z in C,δ z^2) = ∑ D : P,∫ z in D.val,δ z^2 ∧
        (∑ S ∈ Q.vertexFinset,M S) =
          ∑ D : P,(∫ z in D.val,δ z^2)/(∫⁻ y in (Δ D : Set ℂ),σ y).toReal ∧
        (∫ z in C,δ z^2) ≤ (∫⁻ y in Ω,σ y).toReal * ∑ S ∈ Q.vertexFinset,M S := by
  classical
  dsimp only
  intro Q inst hQV
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let P := connectedComponentIn (C \ K) '' (C \ K)
  let δ := NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative)
  let σ := fun y : ℂ => ENNReal.ofReal (4/(1+‖y‖^2)^2)
  obtain ⟨e₀,_he₀⟩ := MCWDClassification.source_dual_vertex_physical_piece_equiv C K Q hQV
  have hP : P.Finite := by
    have : Finite P := Finite.of_equiv V(Q) e₀
    exact Set.toFinite P
  let := hP.fintype
  obtain ⟨x,Δ,hx,hΔ,_hKzero,_hArea,hInt,hReal,hTarget,hBound⟩ :=
    f.forwardComponent_native_piece_area_aggregation hn hz n hΩ hΩk hΩV a R A hpoly hP
  let m : P → ℝ := fun D => (∫ z in D.val,δ z^2)/(∫⁻ y in (Δ D : Set ℂ),σ y).toReal
  obtain ⟨e,M,he,hM,hOff,hSum⟩ := MCWDClassification.source_dual_physical_piece_real_mass_sum C K Q hQV hP m
  have hMnonneg (S : Set C) : 0 ≤ M S := by
    by_cases hS : S ∈ V(Q)
    · rw [hM ⟨S,hS⟩]
      exact div_nonneg (hInt (e ⟨S,hS⟩)).2 ENNReal.toReal_nonneg
    · rw [hOff S hS]
  refine ⟨hP,x,Δ,e,M,hx,hΔ,hTarget,he,hM,hOff,hMnonneg,hReal,hSum,?_⟩
  rw [hSum]
  exact hBound
end WanderingDynamics.PlaneMeromorphicMap
