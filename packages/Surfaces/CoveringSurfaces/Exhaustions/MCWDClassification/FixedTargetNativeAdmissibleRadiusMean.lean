module
public import MCWDClassification.FixedTargetNativeConstructedCurveMean
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies MeasureTheory MCWDClassification
open scoped Topology Graph BigOperators ENNReal NNReal unitInterval
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
attribute [local instance] Classical.propDecidable
namespace WanderingDynamics.PlaneMeromorphicMap
/-- TARGET-FIRST actual native mean application allowing ANY admissible
shrinking-radius sequence. The geometric radius window is selected first;
then the caller may intersect its radii with the metric epsilon windows.
All curves/core/separator inputs are derived on the SAME retained graph.
Only the literal REAL variation/total metric callback remains. -/
theorem fixed_target_native_canonical_curves_mean_any_shrinking_radii
    (Target : TopologicalSpace.Opens ℂ) (hcTarget : IsConnected (Target : Set ℂ)) (hTargetk : IsCompact (closure (Target : Set ℂ)))
    (bTarget : Finset (Set ℂ)) (hTJ : ∀ B ∈ bTarget,TauCeti.IsJordanCurve B)
    (hTdis : ∀ B ∈ bTarget,∀ B' ∈ bTarget,B ≠ B' → Disjoint B B')
    (hfrontTarget : frontier (Target : Set ℂ) = ⋃ B ∈ bTarget,B)
    (Ttarget : Finset (frontier (Target : Set ℂ))) (Ktarget Ktarget' : NNReal)
    (eTarget : frontier (Target : Set ℂ) → ℂ ≃ₜ ℂ) (Vtarget : frontier (Target : Set ℂ) → Set ℂ) (δtarget : ℝ)
    (hKt1 : 1 ≤ Ktarget) (hKti1 : 1 ≤ Ktarget') (hδtarget : 0 < δtarget)
    (hchartsTarget : ∀ i ∈ Ttarget,LipschitzWith Ktarget (eTarget i) ∧ LipschitzWith Ktarget' (eTarget i).symm ∧
      IsOpen (Vtarget i) ∧ (∀ w ∈ Vtarget i,w ∈ frontier (Target : Set ℂ) ↔ (eTarget i w).im = 0) ∧
      (∀ w ∈ Vtarget i,w ∈ (Target : Set ℂ) ↔ 0 < (eTarget i w).im))
    (hcoverTarget : ∀ z ∈ frontier (Target : Set ℂ),∃ i ∈ Ttarget,ball z δtarget ⊆ Vtarget i) :
    ∃ α : ℝ,0 < α ∧ ∃ β : ℝ,0 < β ∧
    ∀
    (f : PlaneMeromorphicMap) (_hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (_hz : z ∈ f.fatouSet) (n : ℕ)
    {ι : Type*} [Fintype ι] {Ω : Set ℂ}
    (_hΩ : IsOpen Ω) (_hΩk : IsCompact (closure Ω))
    (_hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (_hJ : ∀ B ∈ s,TauCeti.IsJordanCurve B)
    (_hdis : ∀ B ∈ s,∀ D ∈ s,B ≠ D → Disjoint B D)
    (_hfront : frontier Ω = ⋃ B ∈ s,B)
    (_hcircle : ∀ B ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' B)
    (_havoid : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (_hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (_harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i))
      (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (_hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (_hpair : Pairwise (Disjoint on A))
    (_hAavoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (_hΩconnected : IsConnected Ω) (_hAΩ : ∀ i,A i ⊆ closure Ω)
    (_hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (l u : ℂ) (_hl : l ∈ Ω \ ⋃ i,A i) (_hu : u ∈ Ω \ ⋃ i,A i)
    (_hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (_htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u))
    (_hCells : ∀ y ∈ Ω \ ⋃ i,A i,
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) l ∨
      connectedComponentIn (Ω \ ⋃ i,A i) y = connectedComponentIn (Ω \ ⋃ i,A i) u)
    (a : ℂ) {R : ℝ} (_hR : 0 < R)
    (_hcritical : ∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0)
    (_hfinite : ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩
      f.representative ⁻¹' connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite)
    (x : ℂ) (hx : x ∈ (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i)))
    (J : Finset (Set ℂ)) (_hJsource : ∀ B ∈ J,TauCeti.IsJordanCurve B)
    (_hdisSource : ∀ B ∈ J,∀ B' ∈ J,B ≠ B' → Disjoint B B')
    (_hfrontSource : frontier (connectedComponentIn ((connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) \ (closure (connectedComponentIn ((((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω)) ∩ ball 0 R) a) ∩ f.representative ⁻¹' (⋃ i,A i))) x) = ⋃ B ∈ J,B),
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
    let D := connectedComponentIn (C \ K) x
    let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
    let S := f.representative '' frontier D
    let ρ := U.indicator (fun v => ENNReal.ofReal
      (NoWanderingDomains.sphericalDeriv (FunctionTheory.meromorphicSphereValue f.representative) v))
    let freeLength := TauCeti.circleLIntegral ((frontier D ∩ f.representative ⁻¹' Δ).indicator ρ) 0 R
    let plane := EremenkosConjecture.complexPlaneHomeomorph
    ∀ (T₀ : ι → Finset (Set Plane)) (F₀ : Finset (Set Plane)),
      (∀ i,(⋃ B ∈ T₀ i,B) = plane '' (closure C ∩ f.representative ⁻¹' A i)) →
      (⋃ B ∈ F₀,B) = plane '' K → (∀ B ∈ F₀,∃ i,B ∈ T₀ i) →
      (∀ B ∈ F₀,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
        p ∈ plane '' frontier C ∧ q ∈ plane '' frontier C ∧ B \ {p,q} ⊆ plane '' C) →
      (∀ B ∈ F₀,∀ B' ∈ F₀,B ≠ B' → Disjoint B B') →
      (∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0) →
      ∀ Q : Graph (Set C) (Set Plane),
        V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
          ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ →
        (∀ B S,Q.Inc B S ↔ B ∈ F₀ ∧ S ∈ V(Q) ∧
          (Subtype.val : C → ℂ) ⁻¹' (plane.symm '' B) ⊆ frontier S) →
        ∀ (_hCell : Δ = (Target : Set ℂ)),
        let S₀ := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
    ∃ N : ℕ,(∀ y,MCWDClassification.fibreMultiplicity f.representative D y ≤ (N : ℕ∞)) ∧
    ∃ E : Set ℂ,E.Finite ∧ ∀ Z : Finset S,
    ∃ (V : Finset S) (G F : Finset (Set S)) (hFG : F ⊆ G),
      let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
      Z ⊆ V ∧ E ∩ S ⊆ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      (⋃ B ∈ G,B) = univ ∧
      (∀ B ∈ G,IsCompact B ∧ IsClosed B ∧ IsOpen (B \ (V : Set S)) ∧
        IsPreconnected (B \ (V : Set S)) ∧ closure (B \ (V : Set S)) = B ∧
        Disjoint (B \ (V : Set S)) (V : Set S) ∧ frontier (B \ (V : Set S)) ⊆ (V : Set S)) ∧
      (∀ B ∈ G,∀ B' ∈ G,B ≠ B' → Disjoint (B \ (V : Set S)) (B' \ (V : Set S)) ∧
        B ∩ B' ⊆ (V : Set S)) ∧
      (∀ B ∈ G,∀ y ∈ B \ (V : Set S),FunctionTheory.HasRegularAnalyticArcAt S y.val) ∧
      (∀ B ∈ G,(B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∨
        (B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' frontier Δ)) ∧
      (∀ B ∈ F,B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Δ) ∧
      Pairwise (Disjoint on fun j : F => (Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) ∧
      (⋃ j : F,(Subtype.val : S → ℂ) '' (j.val \ (V : Set S))) =
        (S ∩ Δ) \ (Subtype.val : S → ℂ) '' (V : Set S) ∧
      ∃ frame : G → PhysicalAxisFrame S,(∀ i, (frame i).Certifies i.val V) ∧
      ∃ (m : F → ℕ) (L : F → ℝ),
        (∀ j,1 ≤ m j ∧ 0 ≤ L j ∧ ENNReal.ofReal (L j) = (frame (inc j)).length ∧
          ∀ y ∈ (Subtype.val : S → ℂ) '' (j.val \ (V : Set S)),
            (frontier D ∩ f.representative ⁻¹' {y}).encard = (m j : ℕ∞)) ∧
        freeLength < ∞ ∧ freeLength = ∑ j : F,(m j : ℝ≥0∞)*ENNReal.ofReal (L j) ∧
        ∃ (H : ℕ → Finset (Set S)) (hH : ∀ level,H level ⊆ F ∧
            (frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ) \
              ((Subtype.val : S → ℂ) '' (V : Set S)) =
                ⋃ B ∈ H level,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ∧
            ∀ B ∈ H level,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆
              frontier (Δ ∩ {y | (level : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) ∩ Δ),
          ∃ HP : ℕ → Finset (Set S),
            (∀ k : ℕ,
              let W := Δ ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}
              W = {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y} ∧
              frontier W ⊆ S ∧ HP k ⊆ G ∧ Disjoint (H (k+1)) (HP k) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier W) ∧
              (∀ B ∈ HP k,((Subtype.val : S → ℂ) '' (B \ (V : Set S))) ⊆ frontier Δ) ∧
              ((frontier W \ Δ) \ ((Subtype.val : S → ℂ) '' (V : Set S))) ⊆
                ⋃ B ∈ HP k,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) ∧
          (∀ M : ℕ,
            let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
    let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
    ∃ Z : Fin M → Finset ℂ,
      (∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,∀ k : Fin M,
        let K := selectedAxisObstacle (Z k) ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k)) ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) ρ h
        let A := W k \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier (W k)) ∧ IsOpen A ∧ A ⊆ Δ ∧ closure A ∩ Δ ⊆ W k ∧
          (frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Δ)).Finite ∧
          (∀ p ∈ frontier A,p ∉ Δ → p ∈ closure ((frontier A ∩ frontier Δ) \ {p})) ∧
          ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier A ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
            ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
              (localCurve : ∀ C,Idx C → ActualRelativeCurve Δ),
              (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Δ) ∧
              (∀ C i,OriginalJordanRelativeCurveWitness C.val Δ (localCurve C i)) ∧
              ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Δ,
                (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                (⋃ z,(c z).relativeCarrier) = frontier A ∩ Δ ∧
                (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Δ (c z)) ∧
          (∀ M : ℕ,
            let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
            let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
            ∃ Z : Fin M → Finset ℂ,
              (∀ k,(Z k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
              ∃ (ρ η : ℕ → ℝ),(∀ n,0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n,0 < η n) ∧
              ∀ h : ℕ → ℝ,(∀ n,h n ∈ Ioc 0 (η n)) →
                let K := fun n (k : Fin M) => selectedAxisObstacle (Z k)
                  ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
                  ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (ρ n) (h n)
                let A := fun n k => W k \ K n k
                (∀ n (k : Fin M),
                IsCompact (K n k) ∧ (K n k) ⊆ cthickening (ρ n) (frontier (W k)) ∧ IsOpen (A n k) ∧ (A n k) ⊆ Δ ∧ closure (A n k) ∩ Δ ⊆ W k ∧
                  (frontier ((Subtype.val : frontier (A n k) → ℂ) ⁻¹' Δ)).Finite ∧
                  (∀ p ∈ frontier (A n k),p ∉ Δ → p ∈ closure ((frontier (A n k) ∩ frontier Δ) \ {p})) ∧
                  ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier (A n k) ∧
                    (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
                    (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
                    ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
                      (localCurve : ∀ C,Idx C → ActualRelativeCurve Δ),
                      (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Δ) ∧
                      (∀ C i,OriginalJordanRelativeCurveWitness C.val Δ (localCurve C i)) ∧
                      ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Δ,
                        (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                        (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                        (⋃ z,(c z).relativeCarrier) = frontier (A n k) ∩ Δ ∧
                        (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                        ∀ z,OriginalJordanRelativeCurveWitness z.1.val Δ (c z)) ∧
                ∀ k : Fin M,∀ Q : Set ℂ,IsCompact Q → Q ⊆ W k → ∀ᶠ n in atTop,Q ⊆ A n k
) ∧
          (∀ i₀ : ι,
            ∃ M : ℕ,(∀ y,fibreMultiplicity f.representative D y ≤ (M : ℕ∞)) ∧
            let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
            let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
            ∃ Zc : Fin M → Finset ℂ,
              (∀ k,(Zc k : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier (W k)) ∧
            ∃ Rgeom : ℝ,0 < Rgeom ∧
            ∀ radii : ℕ → ℝ,(∀ s,radii s ∈ Ioo 0 Rgeom) → Tendsto radii atTop (𝓝 0) →
            ∃ widths : ℕ → ℝ,(∀ s,0 < widths s) ∧
            ∀ h : ℕ → ℝ,(∀ s,h s ∈ Ioc 0 (widths s)) →
            let obstacle := fun s (k : Fin M) => selectedAxisObstacle (Zc k)
              ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
              ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (radii s) (h s)
            let B := fun s k => W k \ obstacle s k
            ∃ curves : ∀ (k : Fin M) (s : ℕ),ActualInnerCurveFamily Δ (B s k),
              (∀ k s,IsOpen (B s k) ∧ B s k ⊆ Δ ∧ closure (B s k) ∩ Δ ⊆ W k) ∧
              (∀ k,∀ Q : Set ℂ,IsCompact Q → Q ⊆ W k → ∀ᶠ s in atTop,Q ⊆ B s k) ∧
            letI : ∀ k s,Fintype (curves k s).index := fun k s => (curves k s).finiteIndex
            ∀ L : ∀ k s,(curves k s).index → ℝ,
              (∀ k s i,0 ≤ L k s i) →
              (∀ k s i,eVariationOn (fun t => NoWanderingDomains.stereoEmbed
                (((curves k s).curve i).trace t : OnePoint ℂ)) univ ≤ ENNReal.ofReal (L k s i)) →
            ∀ P : ℝ,0 ≤ P →
              (∀ ε : ℝ,0 < ε → ∀ᶠ s in atTop,(∑ k : Fin M,∑ i,L k s i) ≤ P+ε) →
      ∀ ζ d ν : ℂ,d ≠ 0 → ∀ r : ℝ,0 < r →
        (∀ s ∈ Icc (-r) r,ζ+s • d ∈ A i₀ ∩ frontier Δ) →
        (∀ u ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,ζ+u • ν+s • d ∈ Δ) →
      ∀ t : ℕ → ℝ,Tendsto t atTop (𝓝 0) → (∀ j,t j ∈ Ioo (0 : ℝ) r) →
      |(∫ z in D,(NoWanderingDomains.sphericalDeriv
          (FunctionTheory.meromorphicSphereValue f.representative) z)^2) /
          (∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal -
        (∑ B ∈ (T₀ i₀).filter (fun B => Q.Inc B S₀),
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r)
            (f.representative '' (plane.symm '' B))).toReal /
          (MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal)| ≤
        ((4*(α*Real.pi))/(∫⁻ y in Δ,ENNReal.ofReal (4/(1+‖y‖^2)^2)).toReal +
          β/(MCWDClassification.affineSphericalTrace ζ d (Icc (-r) r) univ).toReal) * P) ∧
          ∀ (u v : G → ℝ),
            (∀ i,(frame i).lower < u i ∧ u i ≤ v i ∧ v i < (frame i).upper) →
            ∀ η : ℝ,0 < η →
            (∀ j : F,∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc (u (inc j)) (v (inc j)),
              inverseAxisOffsetCoord (frame (inc j)).scale h t ∈ (frame (inc j)).axis.target) →
            (∀ j : F,∀ h : ℝ,0 < |h| → |h| ≤ η → ∀ t ∈ Icc (u (inc j)) (v (inc j)),
              inverseAxisBank (frame (inc j)).axis (frame (inc j)).scale h t ∉ S) →
            ∀ M : ℕ,∀ O : ℕ → Finset (F × Bool),
              (∀ k ∈ Finset.range M,∀ z ∈ O k,∃ h t : ℝ,
                0 < h ∧ h ≤ η ∧ t ∈ Icc (u (inc z.1)) (v (inc z.1)) ∧
                inverseAxisBank (frame (inc z.1)).axis (frame (inc z.1)).scale (if z.2 then h else -h) t ∈
                  Δ ∩ {y | (k+1 : ℕ∞) ≤ MCWDClassification.fibreMultiplicity f.representative D y}) →
              (∑ k ∈ Finset.range M,∑ z ∈ (O k).filter (fun z => z.1.val ∈ H (k+1)),ENNReal.ofReal (L z.1)) ≤ freeLength := by
  classical
  obtain ⟨α,hα,β,hβ,hMeanAll⟩ := fixed_target_native_original_coverage_mean_finite_cutoff
    Target hcTarget hTargetk bTarget hTJ hTdis hfrontTarget Ttarget Ktarget Ktarget' eTarget Vtarget δtarget
    hKt1 hKti1 hδtarget hchartsTarget hcoverTarget
  refine ⟨α,hα,β,hβ,?_⟩
  intro f hn z hz n ι inst Ω hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc
    hinterior hpair hAavoid hΩconnected hAΩ hends l u hl hu hne htraces hCells a R hR
    hcritical hfinite x hx J hJsource hdisSource hfrontSource
  dsimp only
  intro T₀ F₀ hTi hF hlabels hproper hSourceFpair haxis Q hQV hQInc hCell
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball (0 : ℂ) R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ i,A i)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ i,A i) (f.representative x)
  let S := f.representative '' frontier D
  obtain ⟨N,hN,E,hE,hNative⟩ :=
    f.forwardComponent_native_canonical_finite_relative_curves hn hz n
      hΩ hΩk hΩV s hJ hdis hfront hcircle havoid A p q hpoly harc hinterior hpair hAavoid
      hΩconnected hAΩ hends l u hl hu hne htraces hCells a hR hcritical hfinite x hx
      J hJsource hdisSource hfrontSource
  refine ⟨N,hN,E,hE,?_⟩
  intro Z
  obtain ⟨V,G,F,hFG,hZV,hEV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,HP,hHP,hWindows,hSequence,hBank⟩ := hNative Z
  refine ⟨V,G,F,hFG,hZV,hEV,hGcover,hGtopo,hGpair,hGreg,hGclass,hFrel,hFpair,hFcover,
    frame,hFrame,m,L,hMeasured,hFinite,hLength,H,hH,HP,hHP,hWindows,hSequence,?_,hBank⟩
  intro i₀
  obtain ⟨M,hM,hOpen,hMean⟩ := hMeanAll f hn hz n Ω hΩ hΩk hΩV a R A p q harc hAavoid hpair
    T₀ F₀ hTi hF hlabels hproper hSourceFpair haxis Q hQV hQInc x hx hCell i₀
  rw [←hCell] at hMean hOpen
  obtain ⟨Zc,hZc,Rgeom,hRgeom,hWindows⟩ := hWindows M
  refine ⟨M,hM,Zc,hZc,Rgeom,hRgeom,?_⟩
  intro radii hradii hradiiLim
  choose widths hwidths hData using fun s => hWindows (radii s) (hradii s)
  refine ⟨widths,hwidths,?_⟩
  intro h hh
  let W : Fin M → Set ℂ := fun k => Δ ∩ {y | (k.val+1 : ℕ∞) ≤ fibreMultiplicity f.representative D y}
  let edge : ∀ k : Fin M,H (k.val+1) → G := fun k i => ⟨i,hFG ((hH (k.val+1)).1 i.property)⟩
  let obstacle := fun s (k : Fin M) => selectedAxisObstacle (Zc k)
    ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
    ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (radii s) (h s)
  let B := fun s k => W k \ obstacle s k
  have hRegions (s : ℕ) := hData s (h s) (hh s)
  have hW (k : Fin M) : IsOpen (W k) := hOpen k.val
  have hCore (k : Fin M) (Q : Set ℂ) (hQ : IsCompact Q) (hQW : Q ⊆ W k) :
      ∀ᶠ s in atTop,Q ⊆ B s k := by
    have hdisQ : Disjoint Q (frontier (W k)) := by
      apply disjoint_left.mpr
      intro y hy hyfront
      exact (((hW k).frontier_eq ▸ hyfront).2) (hQW hy)
    obtain ⟨ε,hε,hsep⟩ := hdisQ.exists_cthickenings hQ isClosed_frontier
    filter_upwards [hradiiLim.eventually (gt_mem_nhds hε)] with s hs
    intro y hy
    refine ⟨hQW hy,?_⟩
    intro hyObstacle
    exact disjoint_left.mp hsep (self_subset_cthickening Q hy)
      (cthickening_mono hs.le (frontier (W k)) ((hRegions s k).2.1 hyObstacle))
  have hExists (k : Fin M) (s : ℕ) : Nonempty (ActualInnerCurveFamily Δ (B s k)) := by
    obtain ⟨Jc,hJcCover,hJc,_hJcDis,Idx,instIdx,localCurve,_hlocalcover,_hlocalwit,
      c,_hc,hdisC,hcoverC,_hinside,hwitness⟩ := (hRegions s k).2.2.2.2.2.2.2
    let : ∀ C,Fintype (Idx C) := instIdx
    obtain ⟨data,_hindex,_hcurve⟩ := actual_inner_curve_family_of_finite_jordan_data
      Jc hJcCover hJc Idx c hdisC hcoverC hwitness
    exact ⟨data⟩
  let curves := fun k s => Classical.choice (hExists k s)
  have hB (k : Fin M) (s : ℕ) : IsOpen (B s k) ∧ B s k ⊆ Δ ∧ closure (B s k) ∩ Δ ⊆ W k :=
    ⟨(hRegions s k).2.2.1,(hRegions s k).2.2.2.1,(hRegions s k).2.2.2.2.1⟩
  refine ⟨curves,hB,hCore,?_⟩
  let : ∀ k s,Fintype (curves k s).index := fun k s => (curves k s).finiteIndex
  intro lengths hlengths hvariation P hP htotal
  exact hMean (fun k s => B s k) (fun k s => (hB k s).1)
    (fun k s => (hB k s).2.1) (fun k s => (hB k s).2.2) hCore
    (fun k s => (curves k s).index) (fun k s => (curves k s).curve) lengths
    (fun k s => (curves k s).disjoint) hlengths hvariation
    (fun k s => (curves k s).separator (hB k s).1) P hP htotal
end WanderingDynamics.PlaneMeromorphicMap
