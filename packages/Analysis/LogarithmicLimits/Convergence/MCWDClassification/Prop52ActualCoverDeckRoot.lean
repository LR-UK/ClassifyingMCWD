module
public import MCWDClassification.Prop52EventualActualCoverEquivalence
public import MCWDClassification.Prop52DomainDeckComponent
public import MCWDClassification.Prop52ActualDeckLiftShift
public import MCWDClassification.Prop52ActualNegativeLiftPeriod

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The SAME inverse covering map induces a genuine root of the author's
minimizing deck generator. The integer multiplier is not replaced by a new
period normalization. Primitive/sign conclusions are separate. -/
theorem actual_cover_equivalence_deck_root
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ)
    (ht : 0 < C.period n)
    (htrans : ∀ a : unitDisc, C.coordinate n ((C.generator n).val.val a) =
      C.coordinate n a+(C.period n : ℂ))
    (h1 : (1 : ℂ) ∈ prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)))
    (hreturn : ((C.period n : ℝ) : ℂ) ∈ C.maximalRoundPreimage N n)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : e.source = C.maximalRoundPreimage N n)
    (hb : e.target = (fun ζ : ℂ => translationExp (C.period n) (-ζ)) ⁻¹'
      prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)))
    (he : ContinuousOn e (C.planeChart n).target) (he0 : e 0 = 0)
    (hfac : ∀ ζ ∈ (C.planeChart n).target,
      translationExp (C.period n) (-e ζ) = C.projectedCoordinate N n ζ)
    (hback : ∀ ζ ∈ e.target, C.projectedCoordinate N n (e.symm ζ) =
      translationExp (C.period n) (-ζ))
    (j : ℤ) (hj : ∀ ζ ∈ (C.planeChart n).target,
      e (ζ+(C.period n : ℂ)) = e ζ+((j • C.period n : ℝ) : ℂ)) :
    ∃ δ : discDeckGroup (P.cover (n+A.cutoff)),
      (∀ a : unitDisc, e (C.coordinate n (δ.val.val a)) =
        e (C.coordinate n a)+(C.period n : ℂ)) ∧ δ^j = C.generator n := by
  let t := C.period n
  let U := C.fullCoordinateDomain n
  let χ := C.fullCoordinateHomeomorph n
  let S := (C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
    prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))
  have h0U : (0 : ℂ) ∈ U := by
    change (0 : ℂ) ∈ (C.planeChart n).target
    simpa only [Complex.ofReal_zero] using C.real_axis_mem_domain n 0
  let o : U := ⟨0,h0U⟩
  have hz : C.coordinate n discZero = 0 := C.zero n
  have hχ0 : χ discZero = o := by
    apply Subtype.ext
    change (C.fullCoordinateHomeomorph n discZero : ℂ) = 0
    rw [fullCoordinateHomeomorph_coe,hz]
  have h0S : (0 : ℂ) ∈ S := ⟨h0U,by simpa only [mem_preimage,C.projectedCoordinate_zero] using h1⟩
  have h0T : (0 : ℂ) ∈ C.maximalRoundPreimage N n := mem_connectedComponentIn h0S
  have hEt : translationExp t (-(t : ℂ)) = 1 := by
    have h := prop52_negative_exponential_periodic t ht.ne' 0 (1 : ℤ)
    simpa [translationExp] using h
  have htB : (t : ℂ) ∈ e.target := by
    rw [hb]
    change translationExp t (-(t : ℂ)) ∈ prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))
    rw [hEt]
    exact h1
  have hvT : e.symm (t : ℂ) ∈ C.maximalRoundPreimage N n := by rw [←hs]; exact e.map_target htB
  have hvU : e.symm (t : ℂ) ∈ U := (connectedComponentIn_subset S 0 hvT).1
  let v : U := ⟨e.symm (t : ℂ),hvU⟩
  let a := χ.symm v
  have hχa : χ a = v := χ.apply_symm_apply v
  have hca : C.coordinate n a = e.symm (t : ℂ) := by
    have h := congrArg (fun x : U => (x : ℂ)) hχa
    simpa only [χ,fullCoordinateHomeomorph_coe] using h
  have hfibre : (P.cover (n+A.cutoff)).projection discZero =
      (P.cover (n+A.cutoff)).projection a := by
    apply (N.open_embedding (n+A.cutoff)).injective
    rw [← C.projectedCoordinate_at_disc N n discZero,← C.projectedCoordinate_at_disc N n a,
      hca]
    change C.projectedCoordinate N n (C.coordinate n 0) = _
    rw [C.zero,C.projectedCoordinate_zero,hback _ htB,hEt]
  obtain ⟨δ,hδ0⟩ := exists_discDeckGroup_element (P.cover (n+A.cutoff)) discZero a hfibre
  have hbase : e (C.coordinate n (δ.val.val discZero)) =
      e (C.coordinate n discZero)+(t : ℂ) := by
    rw [hδ0,hca,e.right_inv htB]
    change (t : ℂ) = e (C.coordinate n 0)+(t : ℂ)
    rw [C.zero,he0,zero_add]
  have hshift := C.actual_negative_lift_deck_shift N n t ht e he hfac δ hbase
  let d : U ≃ₜ U := χ.symm.trans (δ.val.val.trans χ)
  have hdχ (b : unitDisc) : d (χ b) = χ (δ.val.val b) := by
    change χ (δ.val.val (χ.symm (χ b))) = χ (δ.val.val b)
    rw [χ.symm_apply_apply]
  have hdret : (d o : ℂ) ∈ C.maximalRoundPreimage N n := by
    rw [←hχ0,hdχ,hδ0]
    simpa only [χ,fullCoordinateHomeomorph_coe,hca] using hvT
  have hdr (x : U) : C.projectedCoordinate N n (d x) = C.projectedCoordinate N n x := by
    obtain ⟨b,rfl⟩ := χ.surjective x
    rw [hdχ]
    simp only [χ,fullCoordinateHomeomorph_coe,C.projectedCoordinate_at_disc]
    exact congrArg (N.embedding (n+A.cutoff)) (δ.property b)
  have hdS (x : U) : (d x : ℂ) ∈ S ↔ (x : ℂ) ∈ S := by
    change ((d x : ℂ) ∈ (C.planeChart n).target ∧
      C.projectedCoordinate N n (d x) ∈ prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff))) ↔
      ((x : ℂ) ∈ (C.planeChart n).target ∧
      C.projectedCoordinate N n x ∈ prop52MaximalRoundRegion (N.planeDomain (n+A.cutoff)))
    rw [hdr]
    exact and_congr (iff_of_true (d x).2 x.2) Iff.rfl
  have hcomp := prop52_domain_homeomorph_component_invariant U S (fun _ hx => hx.1)
    o h0S d hdS hdret
  have hdp (b : unitDisc) (hbT : C.coordinate n b ∈ C.maximalRoundPreimage N n) :
      C.coordinate n (δ.val.val b) ∈ C.maximalRoundPreimage N n := by
    have h := hcomp.1 (χ b) (by
      change (χ b : ℂ) ∈ C.maximalRoundPreimage N n
      simpa only [χ,fullCoordinateHomeomorph_coe] using hbT)
    change (d (χ b) : ℂ) ∈ C.maximalRoundPreimage N n at h
    rwa [hdχ,fullCoordinateHomeomorph_coe] at h
  have hdm (b : unitDisc) (hbT : C.coordinate n b ∈ C.maximalRoundPreimage N n) :
      C.coordinate n ((δ⁻¹).val.val b) ∈ C.maximalRoundPreimage N n := by
    have h := hcomp.2 (χ b) (by
      change (χ b : ℂ) ∈ C.maximalRoundPreimage N n
      simpa only [χ,fullCoordinateHomeomorph_coe] using hbT)
    have hid : d.symm (χ b) = χ ((δ⁻¹).val.val b) := by
      apply d.injective
      rw [d.apply_symm_apply,hdχ]
      change χ b = χ (δ.val.val (δ.val.val.symm b))
      rw [Homeomorph.apply_symm_apply]
    change (d.symm (χ b) : ℂ) ∈ C.maximalRoundPreimage N n at h
    rwa [hid,fullCoordinateHomeomorph_coe] at h
  have hminus (b : unitDisc) : e (C.coordinate n ((δ⁻¹).val.val b)) =
      e (C.coordinate n b)-(t : ℂ) := by
    have h := hshift ((δ⁻¹).val.val b)
    change e (C.coordinate n (δ.val.val (δ.val.val.symm b))) = _ at h
    rw [Homeomorph.apply_symm_apply] at h
    linear_combination -h
  have hiter (q : discDeckGroup (P.cover (n+A.cutoff))) (s : ℂ)
      (hqT : ∀ b : unitDisc, C.coordinate n b ∈ C.maximalRoundPreimage N n →
        C.coordinate n (q.val.val b) ∈ C.maximalRoundPreimage N n)
      (hq : ∀ b : unitDisc, e (C.coordinate n (q.val.val b)) = e (C.coordinate n b)+s)
      (k : ℕ) : C.coordinate n ((q^k).val.val discZero) ∈ C.maximalRoundPreimage N n ∧
        e (C.coordinate n ((q^k).val.val discZero)) = (k : ℂ)*s := by
    induction k with
    | zero =>
      rw [pow_zero]
      simp only [OneMemClass.coe_one,Homeomorph.one_apply,Nat.cast_zero,hz,he0,zero_mul]
      exact ⟨h0T,True.intro⟩
    | succ k ih =>
      rw [pow_succ']
      change C.coordinate n (q.val.val ((q^k).val.val discZero)) ∈ C.maximalRoundPreimage N n ∧
        e (C.coordinate n (q.val.val ((q^k).val.val discZero))) = ((k+1 : ℕ) : ℂ)*s
      refine ⟨hqT _ ih.1,?_⟩
      rw [hq ((q^k).val.val discZero),ih.2]
      push_cast
      ring
  have horbit (k : ℤ) : C.coordinate n ((δ^k).val.val discZero) ∈ C.maximalRoundPreimage N n ∧
      e (C.coordinate n ((δ^k).val.val discZero)) = ((k • t : ℝ) : ℂ) := by
    cases k with
    | ofNat k =>
      have hh := hiter δ (t : ℂ) hdp hshift k
      simpa [zsmul_eq_mul] using hh
    | negSucc k =>
      have hm : ∀ b : unitDisc, e (C.coordinate n ((δ⁻¹).val.val b)) = e (C.coordinate n b)+(-(t : ℂ)) :=
        fun b => (hminus b).trans (sub_eq_add_neg _ _)
      have hh := hiter δ⁻¹ (-(t : ℂ)) hdm hm (k+1)
      have halg : ((Int.negSucc k • t : ℝ) : ℂ) = ((k+1 : ℕ) : ℂ)*(-(t : ℂ)) := by
        push_cast [zsmul_eq_mul]
        ring
      rw [halg]
      simpa only [zpow_negSucc,inv_pow] using hh
  have hgenT : C.coordinate n ((C.generator n).val.val discZero) ∈ C.maximalRoundPreimage N n := by
    rw [htrans discZero,hz,zero_add]
    exact hreturn
  have hpoint : (δ^j).val.val discZero = (C.generator n).val.val discZero := by
    apply C.coordinate_disc_injective n
    apply e.injOn
    · rw [hs]; exact (horbit j).1
    · rw [hs]; exact hgenT
    · change e (C.coordinate n ((δ^j).val.val discZero)) =
        e (C.coordinate n ((C.generator n).val.val discZero))
      rw [(horbit j).2,htrans]
      change _ = e (C.coordinate n 0+(t : ℂ))
      rw [C.zero,hj 0 h0U,he0,zero_add]
  refine ⟨δ,hshift,?_⟩
  have hid : (C.generator n)⁻¹*δ^j = 1 := by
    apply discDeckGroup_eq_one_of_fixed (P.cover (n+A.cutoff)) _ discZero
    change (C.generator n).val.val.symm ((δ^j).val.val discZero) = discZero
    rw [hpoint,Homeomorph.symm_apply_apply]
  exact (inv_mul_eq_one.mp hid).symm
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData





