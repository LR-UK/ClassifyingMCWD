module
public import MCWDClassification.HolomorphicLocalPower
public import MCWDClassification.ProperHolomorphicDegreeConstancy

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification
set_option backward.isDefEq.respectTransparency false

/-- All points of an actual finite fibre admit disjoint power-coordinate
neighbourhoods. Properness confines the entire preimage of a sufficiently
small closed target disc to their union, including regular points in the
same fibre as a critical point. -/
theorem proper_holomorphic_fibre_power_charts
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V) :
    let C := ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
    ∃ (n : C → ℕ) (e : C → OpenPartialHomeomorph ℂ ℂ),
      (∀ a, 0 < n a ∧ (a : ℂ) ∈ (e a).source ∧ e a a = 0 ∧
        (e a).source ⊆ U ∧ ∀ z ∈ (e a).source, f z = (y : ℂ) + (e a z) ^ n a) ∧
      Pairwise (fun a b => Disjoint (e a).source (e b).source) ∧
      ∃ δ : ℝ, 0 < δ ∧ closedBall (y : ℂ) δ ⊆ V ∧
        (U : Set ℂ) ∩ f ⁻¹' closedBall (y : ℂ) δ ⊆ ⋃ a, (e a).source := by
  classical
  let C := ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
  have hfin := plane_fibre_finite_of_proper_open U V hm hf hp ho y
  let := hfin.fintype
  obtain ⟨r, hr, hrU, hpair, hisol⟩ := exists_finite_fibre_local_discs U.isOpen y hfin
  have hchart (a : C) : ∃ (n : ℕ) (e : OpenPartialHomeomorph ℂ ℂ),
      0 < n ∧ (a : ℂ) ∈ e.source ∧ e a = 0 ∧
      e.source ⊆ ball (a : ℂ) (r a) ∧
      ∀ z ∈ e.source, f z = (y : ℂ) + (e z) ^ n := by
    obtain ⟨n, e, hn, hae, he0, hpow⟩ := exists_local_power_coordinate f a
      (hf.analyticOnNhd U.isOpen a a.property.1)
      (by
        rintro ⟨b, hb⟩
        have hab : f a = b := hb.eq_of_nhds
        apply not_locally_constant_of_proper_open U V hm hf hp ho a.property.1
        exact hb.mono (fun z hz => hz.trans hab.symm))
    let E := e.restr (ball (a : ℂ) (r a))
    have hE : E.source = e.source ∩ ball (a : ℂ) (r a) :=
      e.restr_source' _ isOpen_ball
    refine ⟨n, E, hn, ?_, he0, ?_, ?_⟩
    · rw [hE]
      exact ⟨hae, mem_ball_self (hr a)⟩
    · rw [hE]
      exact inter_subset_right
    · intro z hz
      rw [hE] at hz
      change f z = (y : ℂ) + (e z) ^ n
      simpa only [show f a = (y : ℂ) from a.property.2] using hpow z hz.1
  choose n e hdata using hchart
  have hsub (a : C) : (e a).source ⊆ U :=
    (hdata a).2.2.2.1.trans (ball_subset_closedBall.trans (hrU a))
  have hdis : Pairwise (fun a b : C => Disjoint (e a).source (e b).source) := by
    intro a b hab
    exact (hpair hab).mono ((hdata a).2.2.2.1.trans ball_subset_closedBall)
      ((hdata b).2.2.2.1.trans ball_subset_closedBall)
  let S : Set ℂ := ⋃ a : C, (e a).source
  let K : Set V := kernImage (hm.restrict f U V) ((Subtype.val : U → ℂ) ⁻¹' S)
  have hS : IsOpen S := isOpen_iUnion (fun a => (e a).open_source)
  have hK : IsOpen K := isClosedMap_iff_kernImage.mp hp.isClosedMap
    (hS.preimage continuous_subtype_val)
  have hyK : y ∈ K := by
    intro z hz
    have hzy : f z = (y : ℂ) := congrArg Subtype.val hz
    let a : C := ⟨z, z.property, hzy⟩
    exact mem_iUnion.mpr ⟨a, (hdata a).2.1⟩
  have hKI : IsOpen ((Subtype.val : V → ℂ) '' K) :=
    V.isOpen.isOpenMap_subtype_val _ hK
  obtain ⟨s, hs, hsK⟩ := Metric.isOpen_iff.mp hKI (y : ℂ) ⟨y, hyK, rfl⟩
  have hsmall : closedBall (y : ℂ) (s / 2) ⊆ (Subtype.val : V → ℂ) '' K :=
    fun z hz => hsK ((mem_closedBall.mp hz).trans_lt (by linarith))
  refine ⟨n, e, fun a => ⟨(hdata a).1, (hdata a).2.1,
    (hdata a).2.2.1, hsub a, (hdata a).2.2.2.2⟩, hdis,
    s / 2, by positivity, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := hsmall hz
    exact w.property
  · rintro z ⟨hzU, hzf⟩
    obtain ⟨w, hwK, hw⟩ := hsmall hzf
    exact hwK (show hm.restrict f U V (⟨z, hzU⟩ : U) = w from Subtype.ext hw.symm)

end MCWDClassification