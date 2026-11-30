module
public import MCWDClassification.FiniteCompactStarOpenBranches
public import MCWDClassification.EmbeddedSubarcUnitParameterisation
public import MCWDClassification.CarrierUnitArcParameters
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- Continuity supplies short initial segments inside an ordinary star
window. Removing the finite compact tails gives a smaller OPEN hub window
still covered by those actual initial segments. No radial premise is used. -/
theorem finite_embedded_star_initial_windows
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    (S : Set X) (γ : ι → ℝ → X) (p : X)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (N : Set X) (hN : IsOpen N) (hpN : p ∈ N)
    (hcover : S ∩ N ⊆ ⋃ i,γ i '' Icc 0 1) :
    ∃ (a : ι → ℝ) (M : Set X),
      (∀ i,0 < a i ∧ a i < 1 ∧ γ i '' Icc 0 (a i) ⊆ N) ∧
      IsOpen M ∧ p ∈ M ∧ M ⊆ N ∧ S ∩ M ⊆ ⋃ i,γ i '' Icc 0 (a i) := by
  classical
  have hshort (i : ι) : ∃ a : ℝ,0 < a ∧ a < 1 ∧ γ i '' Icc 0 a ⊆ N := by
    have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0,γ i t ∈ N :=
      (hc i 0 (left_mem_Icc.mpr zero_le_one)).eventually
        (hN.mem_nhds (by simpa only [hzero] using hpN))
    obtain ⟨ε,hε,hεsmall⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnear)
    let a : ℝ := min (ε/2) (1/2)
    have ha : 0 < a := lt_min (half_pos hε) (by norm_num)
    have ha1 : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨a,ha,ha1,?_⟩
    rintro z ⟨t,ht,rfl⟩
    apply hεsmall
    · simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using ht.2.trans_lt haε
    · exact ⟨ht.1,ht.2.trans ha1.le⟩
  choose a ha ha1 hsmall using hshort
  let tails : Set X := ⋃ i,γ i '' Icc (a i) 1
  have htails : IsClosed tails := isClosed_iUnion_of_finite (fun i =>
    (isCompact_Icc.image_of_continuousOn
      ((hc i).mono (Icc_subset_Icc (ha i).le le_rfl))).isClosed)
  have hpnot : p ∉ tails := by
    intro hp
    obtain ⟨i,t,ht,htp⟩ := mem_iUnion.mp hp
    have ht0 := hi i ⟨(ha i).le.trans ht.1,ht.2⟩ (left_mem_Icc.mpr zero_le_one)
      (htp.trans (hzero i).symm)
    have : a i ≤ 0 := ht0 ▸ ht.1
    exact (not_le_of_gt (ha i)) this
  refine ⟨a,N \ tails,(fun i => ⟨ha i,ha1 i,hsmall i⟩),hN.sdiff htails,
    ⟨hpN,hpnot⟩,sdiff_subset,?_⟩
  rintro x ⟨hxS,hxN,hxnot⟩
  obtain ⟨i,t,ht,hxt⟩ := mem_iUnion.mp (hcover ⟨hxS,hxN⟩)
  have hta : t ≤ a i := by
    by_contra h
    exact hxnot (mem_iUnion.mpr ⟨i,t,⟨(lt_of_not_ge h).le,ht.2⟩,hxt⟩)
  exact mem_iUnion.mpr ⟨i,t,⟨ht.1,hta⟩,hxt⟩

/-- A finite actual TOPOLOGICAL embedded star supplies exactly the finite
local open unit-arc patch needed by compact subdivision. All shorter windows,
carrier-valued curves and the smaller open cover are derived. -/
theorem finite_topological_star_local_open_arc_patch
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    (S : Set X) (γ : ι → ℝ → X) (p : X) (hpS : p ∈ S)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (hS : ∀ i,γ i '' Icc 0 1 ⊆ S)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 1) ∩ (γ j '' Icc 0 1) ⊆ {p})
    (N : Set X) (hN : IsOpen N) (hpN : p ∈ N)
    (hcover : S ∩ N ⊆ ⋃ i,γ i '' Icc 0 1) :
    ∃ (T : Finset (ℝ → S)) (M : Set S),
      (∀ δ ∈ T,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
        IsOpen (δ '' Ioo 0 1)) ∧
      IsOpen M ∧ (⟨p,hpS⟩ : S) ∈ M ∧ M ⊆ ⋃ δ ∈ T,δ '' Icc 0 1 := by
  classical
  obtain ⟨a,M,ha,hM,hpM,hMN,hcoverM⟩ :=
    finite_embedded_star_initial_windows S γ p hc hi hzero N hN hpN hcover
  have hopen (i : ι) := finite_compact_star_punctured_branch_isOpen S γ p hc hi hzero hpair
    N hN hcover i (ha i).1 (ha i).2.1.le
    ((image_mono Ioo_subset_Icc_self).trans (ha i).2.2)
  let α : ι → ℝ → X := fun i t => γ i (0+(a i-0)*t)
  have hparam (i : ι) := embedded_interval_unit_parameterisation (γ i) 0 (a i) (ha i).1
    ((hc i).mono (Icc_subset_Icc le_rfl (ha i).2.1.le))
    ((hi i).mono (Icc_subset_Icc le_rfl (ha i).2.1.le))
  have hclosed (i : ι) : α i '' Icc 0 1 = γ i '' Icc 0 (a i) := (hparam i).2.2.2.2.1
  have hopenImage (i : ι) : α i '' Ioo 0 1 = γ i '' Ioo 0 (a i) := (hparam i).2.2.2.2.2
  have hαS (i : ι) : α i '' Icc 0 1 ⊆ S := by
    rw [hclosed i]
    exact (image_mono (Icc_subset_Icc le_rfl (ha i).2.1.le)).trans (hS i)
  choose η hηc hηi hagree himage using (fun i =>
    exists_carrier_unit_arc_parameter S (α i) (hparam i).1 (hparam i).2.1 (hαS i))
  let T : Finset (ℝ → S) := Finset.univ.image η
  refine ⟨T,(Subtype.val : S → X) ⁻¹' M,?_,hM.preimage continuous_subtype_val,hpM,?_⟩
  · intro δ hδ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hδ
    refine ⟨(hηc i).continuousOn,hηi i,?_⟩
    rw [himage i (Ioo 0 1) Ioo_subset_Icc_self,hopenImage i]
    exact hopen i
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcoverM ⟨x.property,hx⟩)
    have hxα : (x : X) ∈ α i '' Icc 0 1 := by rwa [hclosed i]
    have hxη : x ∈ η i '' Icc 0 1 := by
      rw [himage i (Icc 0 1) Subset.rfl]
      exact hxα
    exact mem_iUnion₂.mpr ⟨η i,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hxη⟩
end MCWDClassification
