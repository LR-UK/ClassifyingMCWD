module
public import MCWDClassification.FinitePhysicalFrameSelectedRelativeCurves
public import MCWDClassification.ActualSelectedInnerRelativeCurveSequence
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- A common shrinking radius and width window for the SAME finite family
of original frames yields exact actual relative curves and cofinal compact
cores in EVERY canonical member, accepting any smaller positive widths. -/
theorem finite_physical_frame_actual_relative_curve_approximation_sequence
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
      ∃ (ρ η : ℕ → ℝ),(∀ n,0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n,0 < η n) ∧
      ∀ h : ℕ → ℝ,(∀ n,h n ∈ Ioc 0 (η n)) →
        let K := fun n (k : Fin M) => selectedAxisObstacle (Z k)
          ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
          ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (ρ n) (h n)
        let A := fun n k => W k \ K n k
        (∀ n (k : Fin M),
        IsCompact (K n k) ∧ (K n k) ⊆ cthickening (ρ n) (frontier (W k)) ∧ IsOpen (A n k) ∧ (A n k) ⊆ Ω ∧ closure (A n k) ∩ Ω ⊆ W k ∧
          (frontier ((Subtype.val : frontier (A n k) → ℂ) ⁻¹' Ω)).Finite ∧
          (∀ p ∈ frontier (A n k),p ∉ Ω → p ∈ closure ((frontier (A n k) ∩ frontier Ω) \ {p})) ∧
          ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier (A n k) ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
            ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
              (localCurve : ∀ C,Idx C → ActualRelativeCurve Ω),
              (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) ∧
              (∀ C i,OriginalJordanRelativeCurveWitness C.val Ω (localCurve C i)) ∧
              ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Ω,
                (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                (⋃ z,(c z).relativeCarrier) = frontier (A n k) ∩ Ω ∧
                (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z)) ∧
        ∀ k : Fin M,∀ Q : Set ℂ,IsCompact Q → Q ⊆ W k → ∀ᶠ n in atTop,Q ⊆ A n k := by
  classical
  let edge : ∀ k : Fin M,HR k → G := fun k i => ⟨i,hRG k i.property⟩
  obtain ⟨Z,hZ,R,hR,hregions⟩ := finite_physical_frame_selected_inner_actual_relative_curves
    M W hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair hcover
    frame hFrame hedgeopen hrelative hselected hperipheral hpercover
  let ρ := fun n : ℕ => min (R/2) (1/((n : ℝ)+1))
  have hρ (n : ℕ) : ρ n ∈ Ioo 0 R := by
    refine ⟨lt_min (half_pos hR) (by positivity),?_⟩
    exact (min_le_left _ _).trans_lt (half_lt_self hR)
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => R/2) atTop (𝓝 (R/2))).min
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)))
    simpa only [min_eq_right (half_pos hR).le] using (ht : Tendsto ρ atTop (𝓝 (min (R/2) 0)))
  choose η hη hdata using fun n => hregions (ρ n) (hρ n)
  refine ⟨Z,hZ,ρ,η,fun n => (hρ n).1,hρlim,hη,?_⟩
  intro h hh
  let K := fun n (k : Fin M) => selectedAxisObstacle (Z k)
    ((fun i => (frame i).axis) ∘ (edge k)) ((fun i => (frame i).scale) ∘ (edge k))
    ((fun i => (frame i).lower) ∘ (edge k)) ((fun i => (frame i).upper) ∘ (edge k)) (ρ n) (h n)
  let A := fun n k => W k \ K n k
  have hb (n : ℕ) := hdata n (h n) (hh n)
  refine ⟨hb,?_⟩
  intro k Q hQ hQW
  have hdis : Disjoint Q (frontier (W k)) := by
    apply disjoint_left.mpr
    intro z hz hzfr
    exact (((hW k).frontier_eq ▸ hzfr).2) (hQW hz)
  obtain ⟨ε,hε,hsep⟩ := hdis.exists_cthickenings hQ isClosed_frontier
  filter_upwards [hρlim.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  refine ⟨hQW hz,?_⟩
  intro hzK
  exact disjoint_left.mp hsep (self_subset_cthickening Q hz)
    (cthickening_mono hn.le (frontier (W k)) ((hb n k).2.1 hzK))
end MCWDClassification
