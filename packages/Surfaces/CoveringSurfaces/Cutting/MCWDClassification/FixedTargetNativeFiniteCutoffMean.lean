module
public import MCWDClassification.FixedTargetNativeAsymptoticCoverageMean
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology Graph ENNReal NNReal BigOperators
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- The target-FIRST mean theorem consumes literal Fin-indexed layer
families at its OWN chosen cutoff. Empty extension beyond that cutoff
preserves every original curve and metric weight; no cutoff identity is used. -/
theorem fixed_target_native_original_coverage_mean_finite_cutoff
    (U : TopologicalSpace.Opens ℂ) (hcU : IsConnected (U : Set ℂ)) (hUk : IsCompact (closure (U : Set ℂ)))
    (b₀ : Finset (Set ℂ)) (hJ : ∀ B ∈ b₀,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ b₀,∀ B' ∈ b₀,B ≠ B' → Disjoint B B')
    (hfrontU : frontier (U : Set ℂ) = ⋃ B ∈ b₀,B)
    (T : Finset (frontier (U : Set ℂ))) (K K' : NNReal)
    (e : frontier (U : Set ℂ) → ℂ ≃ₜ ℂ) (V : frontier (U : Set ℂ) → Set ℂ) (δ : ℝ)
    (hK1 : 1 ≤ K) (hKi1 : 1 ≤ K') (hδ : 0 < δ)
    (hcharts : ∀ i ∈ T,LipschitzWith K (e i) ∧ LipschitzWith K' (e i).symm ∧
      IsOpen (V i) ∧ (∀ w ∈ V i,w ∈ frontier (U : Set ℂ) ↔ (e i w).im = 0) ∧
      (∀ w ∈ V i,w ∈ (U : Set ℂ) ↔ 0 < (e i w).im))
    (hcover : ∀ z ∈ frontier (U : Set ℂ),∃ i ∈ T,ball z δ ⊆ V i) :
    ∃ a : ℝ,0 < a ∧ ∃ b : ℝ,0 < b ∧
    ∀ {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (_hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    (Ω : Set ℂ) (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a₀ : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (_harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (_havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (_hApair : Pairwise (Disjoint on A)),
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a₀
    let K₀ := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∀ (T₀ : ι → Finset (Set Plane)) (F : Finset (Set Plane)),
      (∀ i,(⋃ B ∈ T₀ i,B) = H '' (closure C ∩ f.representative ⁻¹' A i)) →
      (⋃ B ∈ F,B) = H '' K₀ → (∀ B ∈ F,∃ i,B ∈ T₀ i) →
      (∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C) →
      (∀ B ∈ F,∀ B' ∈ F,B ≠ B' → Disjoint B B') →
      (∀ p ∈ K₀,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K₀ ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ →
        (∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S) →
        ∀ (x : ℂ) (hx : x ∈ C \ K₀),
          let D := connectedComponentIn (C \ K₀) x
          let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K₀)ᶜ (⟨x,hx.1⟩ : C)
          connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x) = (U : Set ℂ) →
          ∀ i₀ : ι,
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
      (∀ j : ℕ,IsOpen {y ∈ (U : Set ℂ) | (j+1 : ℕ∞) ≤
        MCWDClassification.fibreMultiplicity f.representative D y}) ∧
      ∀ B : Fin N → ℕ → Set ℂ,
      (∀ j : Fin N,∀ n,IsOpen (B j n)) → (∀ j : Fin N,∀ n,B j n ⊆ (U : Set ℂ)) →
      (∀ j : Fin N,∀ n,closure (B j n) ∩ (U : Set ℂ) ⊆
        {y ∈ (U : Set ℂ) | (j.val+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
      (∀ j : Fin N,∀ Q : Set ℂ,IsCompact Q →
        Q ⊆ {y ∈ (U : Set ℂ) | (j.val+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} →
        ∀ᶠ n in atTop,Q ⊆ B j n) →
      ∀ (I : Fin N → ℕ → Type) [∀ j n,Fintype (I j n)]
        (c : ∀ j n,I j n → MCWDClassification.ActualRelativeCurve (U : Set ℂ)) (L : ∀ j n,I j n → ℝ),
      (∀ j : Fin N,∀ n i k,i ≠ k → Disjoint (c j n i).relativeCarrier (c j n k).relativeCarrier) →
      (∀ j : Fin N,∀ n i,0 ≤ L j n i) →
      (∀ j : Fin N,∀ n i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
        ((c j n i).trace t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L j n i)) →
      (∀ j : Fin N,∀ n,(U : Set ℂ) \ (⋃ i,(c j n i).relativeCarrier) ⊆ B j n ∪ ((U : Set ℂ) \ closure (B j n))) →
      ∀ P : ℝ,0 ≤ P →
      (∀ ε : ℝ,0 < ε → ∀ᶠ n in atTop,(∑ j : Fin N,∑ i,L j n i) ≤ P+ε) →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier (U : Set ℂ)) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ (U : Set ℂ)) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫ z in D,(NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) /
          (∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∑ B ∈ (T₀ i₀).filter (fun B => Q.Inc B S),
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r)
            (f.representative '' (H.symm '' B))).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal)| ≤
        ((4*(a*Real.pi))/(∫⁻ y in (U : Set ℂ),ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          b/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * P := by
  classical
  obtain ⟨a,ha,b,hb,hAll⟩ := fixed_target_uniform_native_original_coverage_mean_of_asymptotic_total
    U hcU hUk b₀ hJ hdis hfrontU T K K' e V δ hK1 hKi1 hδ hcharts hcover
  refine ⟨a,ha,b,hb,?_⟩
  intro ι inst f hn z hz n Ω hΩ hΩk hΩV a₀ R A p q harc havoid hApair
  dsimp only
  intro T₀ F hTi hF hlabels hproper hFpair haxis Q hQV hQInc x hx hCell i₀
  obtain ⟨N,hN,hOpen,hmean⟩ := hAll f hn hz n Ω hΩ hΩk hΩV a₀ R A p q harc havoid hApair
    T₀ F hTi hF hlabels hproper hFpair haxis Q hQV hQInc x hx hCell i₀
  refine ⟨N,hN,hOpen,?_⟩
  intro B hB hBU hcl hcore I instI c L hpair hL hvar hcut P hP htotal ζ d ν hd r hr hbase hshift t ht htinside
  let B' : ℕ → ℕ → Set ℂ := fun j n => if hj : j < N then B ⟨j,hj⟩ n else ∅
  let I' : ℕ → ℕ → Type := fun j n => Σ hj : PLift (j < N),I ⟨j,hj.down⟩ n
  let instI' : ∀ j n,Fintype (I' j n) := fun _ _ => inferInstance
  let c' : ∀ j n,I' j n → MCWDClassification.ActualRelativeCurve (U : Set ℂ) :=
    fun j n i => c ⟨j,i.1.down⟩ n i.2
  let L' : ∀ j n,I' j n → ℝ := fun j n i => L ⟨j,i.1.down⟩ n i.2
  let eqv (j : ℕ) (hj : j < N) (n : ℕ) : I' j n ≃ I ⟨j,hj⟩ n := {
    toFun := fun i => i.2
    invFun := fun i => ⟨⟨hj⟩,i⟩
    left_inv := by rintro ⟨⟨h⟩,i⟩;rfl
    right_inv := fun _ => rfl }
  have hsingle (j : ℕ) (hj : j < N) (n : ℕ) : (∑ i,L' j n i) = ∑ i,L ⟨j,hj⟩ n i :=
    (eqv j hj n).sum_comp (L ⟨j,hj⟩ n)
  have hsum (n : ℕ) : (∑ j ∈ Finset.range N,∑ i,L' j n i) = ∑ j : Fin N,∑ i,L j n i := by
    calc
      _ = ∑ j : Fin N,∑ i,L' j.val n i :=
        (Fin.sum_univ_eq_sum_range (fun j => ∑ i,L' j n i) N).symm
      _ = _ := Finset.sum_congr rfl (fun j _ => hsingle j.val j.isLt n)
  apply hmean B'
    (fun j hj n => by simpa only [B',dite_eq_left hj] using hB ⟨j,hj⟩ n)
    (fun j hj n => by simpa only [B',dite_eq_left hj] using hBU ⟨j,hj⟩ n)
    (fun j hj n => by simpa only [B',dite_eq_left hj] using hcl ⟨j,hj⟩ n)
    (fun j hj Q hQ hQE => by simpa only [B',dite_eq_left hj] using hcore ⟨j,hj⟩ Q hQ hQE)
    I' c' L'
    (fun j hj n i k hne => hpair ⟨j,hj⟩ n (eqv j hj n i) (eqv j hj n k)
      (fun h => hne ((eqv j hj n).injective h)))
    (fun j hj n i => hL ⟨j,hj⟩ n (eqv j hj n i))
    (fun j hj n i => hvar ⟨j,hj⟩ n (eqv j hj n i))
    (fun j hj n y hy => by
      have hnot : y ∉ ⋃ i,(c ⟨j,hj⟩ n i).relativeCarrier := by
        intro hyc
        obtain ⟨i,hi⟩ := mem_iUnion.mp hyc
        exact hy.2 (mem_iUnion.mpr ⟨(eqv j hj n).symm i,hi⟩)
      simpa only [B',dite_eq_left hj] using hcut ⟨j,hj⟩ n ⟨hy.1,hnot⟩)
    P hP ?_ ζ d ν hd r hr hbase hshift t ht htinside
  intro ε hε
  filter_upwards [htotal ε hε] with n hn
  simpa only [hsum n] using hn
end WanderingDynamics.PlaneMeromorphicMap
