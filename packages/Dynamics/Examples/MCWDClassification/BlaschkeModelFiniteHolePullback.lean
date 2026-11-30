module
public import MCWDClassification.FiniteDiscHoleFamilies
public import MCWDClassification.BlaschkeModelRegularHoleSheets
public import MCWDClassification.BlaschkeModelRadialPullback

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification

/-- Pull back a finite family of new holes avoiding the earlier critical
value. The result is an actual finite disjoint family of closed discs,
with support exactly the full disc preimage. -/
theorem exists_model_regular_family_pullback
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (F : FiniteDiscHoleFamily)
    (havoid : modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ∉ F.support) :
    ∃ G : FiniteDiscHoleFamily,
      G.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' F.support := by
  classical
  have hpairs : ∀ A : F.holes, ∃ P Q : Set ℂ,
      IsClosedTopologicalDisc P ∧ IsClosedTopologicalDisc Q ∧
      P ⊆ ball (0 : ℂ) 1 ∧ Q ⊆ ball (0 : ℂ) 1 ∧
      MapsTo (modelBlaschkeEval a) P A ∧ MapsTo (modelBlaschkeEval a) Q A ∧
      Disjoint P Q ∧ ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' A = P ∪ Q := by
    intro A
    apply exists_model_regular_hole_pair ha ha1 (F.disc A A.property) (F.inside A A.property)
    intro hv
    exact havoid (F.member_subset_support A.property hv)
  choose P Q hP hQ hPD hQD hPmap hQmap hPQ hpre using hpairs
  let I := F.holes × Bool
  let H : I → Set ℂ := fun i => if i.2 then Q i.1 else P i.1
  have hHdisc : ∀ i, IsClosedTopologicalDisc (H i) := by
    rintro ⟨A, b⟩
    cases b
    · exact hP A
    · exact hQ A
  have hHinside : ∀ i, H i ⊆ ball (0 : ℂ) 1 := by
    rintro ⟨A, b⟩
    cases b
    · exact hPD A
    · exact hQD A
  have hHmap : ∀ i, MapsTo (modelBlaschkeEval a) (H i) i.1.val := by
    rintro ⟨A, b⟩
    cases b
    · exact hPmap A
    · exact hQmap A
  have hHdis : Pairwise (fun i j => Disjoint (H i) (H j)) := by
    rintro ⟨A, b⟩ ⟨B, c⟩ hne
    by_cases hAB : A = B
    · subst B
      cases b <;> cases c
      · exact (hne rfl).elim
      · exact hPQ A
      · exact (hPQ A).symm
      · exact (hne rfl).elim
    · apply disjoint_left.mpr
      intro z hz hz'
      exact disjoint_left.mp
        (F.disjoint A A.property B B.property (fun h => hAB (Subtype.ext h)))
        (hHmap (A, b) hz) (hHmap (B, c) hz')
  let G : FiniteDiscHoleFamily :=
    { holes := Finset.univ.image H
      disc := by
        intro C hC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
        exact hHdisc i
      inside := by
        intro C hC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
        exact hHinside i
      disjoint := by
        intro C hC D hD hCD
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hD
        exact hHdis (fun h => hCD (congrArg H h)) }
  have hGs : G.support = ⋃ i : I, H i := by
    ext z
    constructor
    · intro hz
      obtain ⟨C, hC, hzC⟩ := (G.mem_support z).mp hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      exact mem_iUnion.mpr ⟨i, hzC⟩
    · intro hz
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
      exact (G.mem_support z).mpr
        ⟨H i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hzi⟩
  refine ⟨G, ?_⟩
  ext z
  constructor
  · intro hz
    rw [hGs] at hz
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
    exact ⟨hHinside i hzi, (F.mem_support _).mpr
      ⟨i.1, i.1.property, hHmap i hzi⟩⟩
  · rintro ⟨hzD, hzf⟩
    obtain ⟨A, hA, hzfA⟩ := (F.mem_support _).mp hzf
    let A0 : F.holes := ⟨A, hA⟩
    have hpair : z ∈ P A0 ∪ Q A0 := (hpre A0).subset ⟨hzD, hzfA⟩
    rw [hGs]
    rcases hpair with hz | hz
    · exact mem_iUnion.mpr ⟨(A0, false), hz⟩
    · exact mem_iUnion.mpr ⟨(A0, true), hz⟩

/-- The backward step of the source induction preserves every old hole as
a component, adds only a finite disjoint closed-disc family, and keeps all
new parts outside the prescribed inner disc. -/
theorem exists_model_backward_hole_step
    {a r : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (S T N : FiniteDiscHoleFamily)
    (hpre : S.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' T.support)
    (hc : (modelBlaschkeCritical a : ℂ) ∈ S.support)
    (hd : Disjoint N.support T.support)
    (hout : Disjoint N.support (ball (0 : ℂ) r)) :
    ∃ R : FiniteDiscHoleFamily, S.holes ⊆ R.holes ∧
      R.support = ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' (T.support ∪ N.support) ∧
      Disjoint (R.support \ S.support) (ball (0 : ℂ) r) := by
  classical
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  have havoid := model_critical_value_avoids_new_target hpre hc hd
  obtain ⟨G, hG⟩ := exists_model_regular_family_pullback ha ha1 N havoid
  have hSG : Disjoint S.support G.support := by
    rw [hpre, hG]
    apply disjoint_left.mpr
    rintro z ⟨_, hzT⟩ ⟨_, hzN⟩
    exact disjoint_left.mp hd hzN hzT
  let R := S.union G hSG
  refine ⟨R, Finset.subset_union_left, ?_, ?_⟩
  · change (S.union G hSG).support = _
    rw [FiniteDiscHoleFamily.support_union, hpre, hG, preimage_union, inter_union_distrib_left]
  · have hGout : Disjoint G.support (ball (0 : ℂ) r) := by
      rw [hG]
      exact modelBlaschke_preimage_avoids_inner haa hout
    apply disjoint_left.mpr
    rintro z ⟨hzR, hzS⟩ hzr
    have hz : z ∈ S.support ∪ G.support :=
      (FiniteDiscHoleFamily.support_union S G hSG).subset hzR
    rcases hz with hz | hz
    · exact hzS hz
    · exact disjoint_left.mp hGout hz hzr

end MCWDClassification
