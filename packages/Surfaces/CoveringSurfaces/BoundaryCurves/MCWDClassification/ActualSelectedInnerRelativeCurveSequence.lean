module
public import MCWDClassification.ActualSelectedInnerFiniteRelativeCurves
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification
/-- The SAME actual finite relative curves on a shrinking-radius sequence.
EVERY sufficiently small width is retained, so later bank/metric conditions
may shrink widths without changing the graph or radius sequence. Exact
original traversal provenance and compact-core cofinality are retained;
no curve or total variation estimate is assumed. -/
theorem actual_selected_inner_finite_relative_curve_approximation_sequence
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
      ∃ (ρ η : ℕ → ℝ),(∀ n,0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ n,0 < η n) ∧
      ∀ h : ℕ → ℝ,(∀ n,h n ∈ Ioc 0 (η n)) →
        let K := fun n => selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) (ρ n) (h n)
        let A := fun n => W \ K n
        (∀ n,IsCompact (K n) ∧ K n ⊆ cthickening (ρ n) (frontier W) ∧
          IsOpen (A n) ∧ A n ⊆ Ω ∧ closure (A n) ∩ Ω ⊆ W ∧
          (frontier ((Subtype.val : frontier (A n) → ℂ) ⁻¹' Ω)).Finite ∧
          (∀ p ∈ frontier (A n),p ∉ Ω → p ∈ closure ((frontier (A n) ∩ frontier Ω) \ {p})) ∧
          ∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier (A n) ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D) ∧
            ∃ (Idx : J → Type) (_ : ∀ C,Fintype (Idx C))
              (localCurve : ∀ C,Idx C → ActualRelativeCurve Ω),
              (∀ C,(⋃ i,(localCurve C i).relativeCarrier) = C.val ∩ Ω) ∧
              (∀ C i,OriginalJordanRelativeCurveWitness C.val Ω (localCurve C i)) ∧
              ∃ c : (Σ C : J,Idx C) → ActualRelativeCurve Ω,
                (∀ C i,c ⟨C,i⟩ = localCurve C i) ∧
                (∀ z w,z ≠ w → Disjoint (c z).relativeCarrier (c w).relativeCarrier) ∧
                (⋃ z,(c z).relativeCarrier) = frontier (A n) ∩ Ω ∧
                (∀ z,(c z).relativeCarrier ⊆ z.1.val) ∧
                ∀ z,OriginalJordanRelativeCurveWitness z.1.val Ω (c z)) ∧
        ∀ Q : Set ℂ,IsCompact Q → Q ⊆ W → ∀ᶠ n in atTop,Q ⊆ A n := by
  classical
  let edge : HR → G := fun i => ⟨i,hRG i.property⟩
  obtain ⟨Z,hZ,R,hR,hregions⟩ := actual_selected_inner_finite_actual_relative_curves
    hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair hcover
    δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hrelative hselected hperipheral hpercover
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
  let K := fun n => selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) (ρ n) (h n)
  let A := fun n => W \ K n
  have hb (n : ℕ) := hdata n (h n) (hh n)
  refine ⟨hb,?_⟩
  intro Q hQ hQW
  have hdis : Disjoint Q (frontier W) := by
    apply disjoint_left.mpr
    intro z hz hzfr
    exact ((hW.frontier_eq ▸ hzfr).2) (hQW hz)
  obtain ⟨ε,hε,hsep⟩ := hdis.exists_cthickenings hQ isClosed_frontier
  filter_upwards [hρlim.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  refine ⟨hQW hz,?_⟩
  intro hzK
  exact disjoint_left.mp hsep (self_subset_cthickening Q hz)
    (cthickening_mono hn.le (frontier W) ((hb n).2.1 hzK))
end MCWDClassification
