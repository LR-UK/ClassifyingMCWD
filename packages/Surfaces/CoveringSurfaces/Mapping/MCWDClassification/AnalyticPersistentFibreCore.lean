module
public import MCWDClassification.AnalyticFibreMultiplicityMonotonicity
public import MCWDClassification.FiniteFibreLocalDiscs
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology BigOperators
namespace MCWDClassification
/-- A finite analytic fibre has an ACTUAL open subdomain whose full weighted
count persists at nearby target values. Disjoint local discs and the existing
Rouche local-degree theorem construct the subdomain and prove the count. -/
theorem exists_persistent_open_fibre_core {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hfin : ∀ y : ℂ, (U ∩ f ⁻¹' {y}).Finite)
    (hnc : ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z, f w = f z) (y : ℂ) :
    ∃ S : Set ℂ, IsOpen S ∧ S ⊆ U ∧ U ∩ f ⁻¹' {y} ⊆ S ∧
      ∀ᶠ w in 𝓝 y, fibreMultiplicity f S w = fibreMultiplicity f U y := by
  classical
  let C : Set ℂ := U ∩ f ⁻¹' {y}
  let := (hfin y).fintype
  obtain ⟨r,hr,hsub,hpair,hisol⟩ := exists_finite_fibre_local_discs hU y (hfin y)
  have hlocal (a : C) : ∀ᶠ w : ℂ in 𝓝 y,
      (∑ᶠ z ∈ ball (a : ℂ) (r a),analyticOrderNatAt (fun v => f v - w) z) =
        (localMultiplicity f a).toNat := by
    obtain ⟨δ,hδ,hcount⟩ := TauCeti.localDegree (hr a) (hf.mono (hsub a)) (hisol a)
    filter_upwards [ball_mem_nhds y hδ] with w hw
    apply hcount w
    have hay : f a = y := a.property.2
    simpa only [hay,dist_eq_norm] using mem_ball.mp hw
  have hall : ∀ᶠ w : ℂ in 𝓝 y, ∀ a : C,
      (∑ᶠ z ∈ ball (a : ℂ) (r a),analyticOrderNatAt (fun v => f v - w) z) =
        (localMultiplicity f a).toNat := eventually_all.mpr hlocal
  let S : Set ℂ := ⋃ a : C,ball (a : ℂ) (r a)
  have hSU : S ⊆ U := iUnion_subset (fun a => ball_subset_closedBall.trans (hsub a))
  have hCS : C ⊆ S := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩
  refine ⟨S,isOpen_iUnion (fun _ => isOpen_ball),hSU,hCS,?_⟩
  filter_upwards [hall] with w hwcounts
  have hwfin : (S ∩ f ⁻¹' {w}).Finite := (hfin w).subset (inter_subset_inter_left _ hSU)
  let T : C → Set ℂ := fun a => ball (a : ℂ) (r a) ∩ f ⁻¹' {w}
  have hcover : S ∩ f ⁻¹' {w} = ⋃ a : C,T a := by
    ext z
    simp only [S,T,mem_inter_iff,mem_iUnion]
    aesop
  have htfin (a : C) : (T a).Finite := (hfin w).subset (fun z hz =>
    ⟨hsub a (ball_subset_closedBall hz.1),hz.2⟩)
  have htdisj : Pairwise (fun a b : C => Disjoint (T a) (T b)) := by
    intro a b hab
    exact (hpair hab).mono (inter_subset_left.trans ball_subset_closedBall)
      (inter_subset_left.trans ball_subset_closedBall)
  have hparts (a : C) : (∑ᶠ z ∈ T a,(localMultiplicity f z).toNat) =
      (localMultiplicity f a).toNat :=
    (finsum_zero_orders_eq_finsum_fibre
      (hf.mono (ball_subset_closedBall.trans (hsub a))) (htfin a)).symm.trans (hwcounts a)
  have hwN := fibreMultiplicity_toNat_eq_finsum_zero_orders (hf.mono hSU) hwfin
    (fun z hz => hnc z (hSU hz.1))
  have hN : (fibreMultiplicity f S w).toNat = (fibreMultiplicity f U y).toNat := by
    calc
      (fibreMultiplicity f S w).toNat =
          ∑ᶠ z ∈ S ∩ f ⁻¹' {w},(localMultiplicity f z).toNat :=
        hwN.trans (finsum_zero_orders_eq_finsum_fibre (hf.mono hSU) hwfin)
      _ = ∑ᶠ z ∈ ⋃ a : C,T a,(localMultiplicity f z).toNat := by rw [hcover]
      _ = ∑ᶠ a : C,∑ᶠ z ∈ T a,(localMultiplicity f z).toNat := finsum_mem_iUnion htdisj htfin
      _ = ∑ a : C,(localMultiplicity f a).toNat := by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl (fun a _ => hparts a)
      _ = (fibreMultiplicity f U y).toNat :=
        (fibreMultiplicity_toNat_eq_sum_subtype (hfin y) (fun z hz => hnc z hz.1)).symm
  calc
    fibreMultiplicity f S w = ((fibreMultiplicity f S w).toNat : ℕ∞) :=
      (ENat.natCast_toNat (fibreMultiplicity_ne_top_of_finite hwfin (fun z hz => hnc z (hSU hz.1)))).symm
    _ = ((fibreMultiplicity f U y).toNat : ℕ∞) := congrArg Nat.cast hN
    _ = fibreMultiplicity f U y := ENat.natCast_toNat
      (fibreMultiplicity_ne_top_of_finite (hfin y) (fun z hz => hnc z hz.1))

/-- Weighted analytic valence cannot drop under a small target perturbation.
No properness or simple-zero hypothesis occurs. -/
theorem fibreMultiplicity_eventually_le_of_finite_fibres {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hfin : ∀ y : ℂ,(U ∩ f ⁻¹' {y}).Finite)
    (hnc : ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z,f w = f z) (y : ℂ) :
    ∀ᶠ w in 𝓝 y,fibreMultiplicity f U y ≤ fibreMultiplicity f U w := by
  obtain ⟨S,_,hSU,_,hstable⟩ := exists_persistent_open_fibre_core hU hf hfin hnc y
  filter_upwards [hstable] with w hw
  rw [← hw]
  exact fibreMultiplicity_mono hSU w
end MCWDClassification
