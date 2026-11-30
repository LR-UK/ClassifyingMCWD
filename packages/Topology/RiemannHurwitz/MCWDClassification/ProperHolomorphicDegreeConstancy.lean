module
public import MCWDClassification.AnalyticFibreZeroCounts
public import MCWDClassification.FiniteFibreLocalDiscs
public import MCWDClassification.ProperHolomorphicMultiplicity
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped BigOperators Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The weighted analytic degree of an actual proper open holomorphic
plane restriction is locally constant. Disjoint discs separate the finite
central fibre; Tau Ceti's local degree preserves each count, while the
closed-map kernel-image theorem prevents other preimages from appearing.
No degree-constancy or Riemann–Hurwitz hypothesis is assumed. -/
theorem fibreMultiplicity_isLocallyConstant_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    IsLocallyConstant (fun y : V => fibreMultiplicity f U y) := by
  classical
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  let C : Set ℂ := (U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}
  have hfin : C.Finite := plane_fibre_finite_of_proper_open U V hm hf hp ho y
  let := hfin.fintype
  have ha : AnalyticOnNhd ℂ f U := hf.analyticOnNhd U.isOpen
  obtain ⟨r, hr, hsub, hpair, hisol⟩ := exists_finite_fibre_local_discs U.isOpen y hfin
  have hlocal (a : C) : ∀ᶠ w : ℂ in 𝓝 (y : ℂ),
      (∑ᶠ z ∈ ball (a : ℂ) (r a), analyticOrderNatAt (fun v => f v - w) z) =
        (localMultiplicity f a).toNat := by
    obtain ⟨δ, hδ, hcount⟩ := TauCeti.localDegree (hr a) (ha.mono (hsub a)) (hisol a)
    filter_upwards [ball_mem_nhds (y : ℂ) hδ] with w hw
    apply hcount w
    have hay : f a = (y : ℂ) := a.property.2
    simpa only [hay, dist_eq_norm] using mem_ball.mp hw
  have hall : ∀ᶠ w : ℂ in 𝓝 (y : ℂ), ∀ a : C,
      (∑ᶠ z ∈ ball (a : ℂ) (r a), analyticOrderNatAt (fun v => f v - w) z) =
        (localMultiplicity f a).toNat := eventually_all.mpr hlocal
  have hallV := ((continuous_subtype_val : Continuous (Subtype.val : V → ℂ)).tendsto y).eventually hall
  let S : Set ℂ := ⋃ a : C, ball (a : ℂ) (r a)
  have hS : IsOpen S := isOpen_iUnion (fun _ => isOpen_ball)
  have hk : IsOpen (kernImage (hm.restrict f U V) ((Subtype.val : U → ℂ) ⁻¹' S)) :=
    isClosedMap_iff_kernImage.mp hp.isClosedMap (hS.preimage continuous_subtype_val)
  have hyk : y ∈ kernImage (hm.restrict f U V) ((Subtype.val : U → ℂ) ⁻¹' S) := by
    intro x hx
    have hxy : f x = (y : ℂ) := congrArg Subtype.val hx
    let a : C := ⟨x, x.property, hxy⟩
    exact mem_iUnion.mpr ⟨a, mem_ball_self (hr a)⟩
  filter_upwards [hk.mem_nhds hyk, hallV] with w hpre hwcounts
  have hwfin := plane_fibre_finite_of_proper_open U V hm hf hp ho w
  let T : C → Set ℂ := fun a => ball (a : ℂ) (r a) ∩ f ⁻¹' {(w : ℂ)}
  have hcover : (U : Set ℂ) ∩ f ⁻¹' {(w : ℂ)} = ⋃ a : C, T a := by
    ext z
    constructor
    · intro hz
      have hzS : z ∈ S := hpre (show hm.restrict f U V (⟨z, hz.1⟩ : U) = w from Subtype.ext hz.2)
      obtain ⟨a, hza⟩ := mem_iUnion.mp hzS
      exact mem_iUnion.mpr ⟨a, hza, hz.2⟩
    · intro hz
      obtain ⟨a, hza, hzw⟩ := mem_iUnion.mp hz
      exact ⟨hsub a (ball_subset_closedBall hza), hzw⟩
  have htfin (a : C) : (T a).Finite := hwfin.subset (fun z hz =>
    ⟨hsub a (ball_subset_closedBall hz.1), hz.2⟩)
  have htdisj : Pairwise (fun a b : C => Disjoint (T a) (T b)) := by
    intro a b hab
    exact (hpair hab).mono
      (inter_subset_left.trans ball_subset_closedBall) (inter_subset_left.trans ball_subset_closedBall)
  have hparts (a : C) : (∑ᶠ z ∈ T a, (localMultiplicity f z).toNat) =
      (localMultiplicity f a).toNat := by
    exact (finsum_zero_orders_eq_finsum_fibre
      (ha.mono (ball_subset_closedBall.trans (hsub a))) (htfin a)).symm.trans (hwcounts a)
  have hwN := fibreMultiplicity_toNat_eq_finsum_zero_orders ha hwfin
    (fun z hz => not_locally_constant_of_proper_open U V hm hf hp ho hz.1)
  have hN : (fibreMultiplicity f U w).toNat = (fibreMultiplicity f U y).toNat := by
    calc
      (fibreMultiplicity f U w).toNat =
          ∑ᶠ z ∈ (U : Set ℂ) ∩ f ⁻¹' {(w : ℂ)}, (localMultiplicity f z).toNat :=
        hwN.trans (finsum_zero_orders_eq_finsum_fibre ha hwfin)
      _ = ∑ᶠ z ∈ ⋃ a : C, T a, (localMultiplicity f z).toNat := by rw [hcover]
      _ = ∑ᶠ a : C, ∑ᶠ z ∈ T a, (localMultiplicity f z).toNat :=
        finsum_mem_iUnion htdisj htfin
      _ = ∑ a : C, (localMultiplicity f a).toNat := by
        rw [finsum_eq_sum_of_fintype]
        exact Finset.sum_congr rfl (fun a _ => hparts a)
      _ = (fibreMultiplicity f U y).toNat :=
        (fibreMultiplicity_toNat_eq_sum_subtype hfin
          (fun z hz => not_locally_constant_of_proper_open U V hm hf hp ho hz.1)).symm
  calc
    fibreMultiplicity f U w = ((fibreMultiplicity f U w).toNat : ℕ∞) :=
      (ENat.natCast_toNat (fibreMultiplicity_ne_top_of_proper_open U V hm hf hp ho w)).symm
    _ = ((fibreMultiplicity f U y).toNat : ℕ∞) := congrArg Nat.cast hN
    _ = fibreMultiplicity f U y :=
      ENat.natCast_toNat (fibreMultiplicity_ne_top_of_proper_open U V hm hf hp ho y)

/-- On a connected target the analytic degree is a single number. -/
theorem fibreMultiplicity_eq_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) [PreconnectedSpace V]
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) (y z : V) :
    fibreMultiplicity f U y = fibreMultiplicity f U z :=
  (fibreMultiplicity_isLocallyConstant_of_proper_open U V hm hf hp ho).apply_eq_of_preconnectedSpace y z

/-- A nonempty proper open holomorphic restriction to a connected target
has an actual finite positive analytic degree, with multiplicity. -/
theorem exists_finite_analytic_degree_of_proper_open
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : V, fibreMultiplicity f U y = (d : ℕ∞) := by
  let x : U := Classical.choice inferInstance
  let y : V := hm.restrict f U V x
  have hfinite := fibreMultiplicity_ne_top_of_proper_open U V hm hf hp ho y
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfinite
  refine ⟨d, ?_, fun z => ?_⟩
  · have hpos := fibreMultiplicity_pos_of_proper_open U V hm hf hp ho y
    rw [← hd] at hpos
    exact_mod_cast hpos
  · exact (fibreMultiplicity_eq_of_proper_open U V hm hf hp ho z y).trans hd.symm

end MCWDClassification
