module
public import MCWDClassification.FinitePhysicalBanksVertexDisks
public import MCWDClassification.ActualTwoEndedBankCircleCuts
public import MCWDClassification.PhysicalBranchIncidentEdgeExtraction
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Simultaneous cuts of EVERY original physical edge use ONE vertex radius
and ONE signed offset scale. The open middle of every bank avoids ALL vertex
disks, including nonincident ones. No global avoidance certificate is assumed. -/
theorem finite_physical_middle_banks_avoid_all_vertex_disks
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i)) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      Pairwise (fun p q : V => Disjoint (closedBall ((p : S) : ℂ) ρ) (closedBall ((q : S) : ℂ) ρ)) ∧
      ∃ (η : ℝ) (τ₀ τ₁ : G → ℝ → ℝ) (u v : G → ℝ),0 < η ∧
        (∀ i,ContinuousOn (τ₀ i) (Icc (-η) η) ∧ ContinuousOn (τ₁ i) (Icc (-η) η)) ∧
        (∀ i,a i < u i ∧ u i ≤ v i ∧ v i < b i) ∧
        ∀ i h,|h| ≤ η →
        a i < τ₀ i h ∧ τ₀ i h < τ₁ i h ∧ τ₁ i h < b i ∧
        inverseAxisBank (e i) (d i) h (τ₀ i h) ∈ sphere (δ i (a i) : ℂ) ρ ∧
        inverseAxisBank (e i) (d i) h (τ₁ i h) ∈ sphere (δ i (b i) : ℂ) ρ ∧
        (∀ p : V,∀ t ∈ Ioo (τ₀ i h) (τ₁ i h),
          inverseAxisBank (e i) (d i) h t ∉ closedBall ((p : S) : ℂ) ρ) ∧
        (∀ p : V,∀ z ∈ inverseAxisBank (e i) (d i) h '' Icc (τ₀ i h) (τ₁ i h),
          z ∈ sphere ((p : S) : ℂ) ρ →
          z = inverseAxisBank (e i) (d i) h (τ₀ i h) ∨ z = inverseAxisBank (e i) (d i) h (τ₁ i h)) ∧
        u i ≤ τ₀ i h ∧ τ₁ i h ≤ v i := by
  classical
  have hp (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have ht (i : G) : ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget i
  obtain ⟨D,α,hD,hα,hdis,hfar⟩ := finite_physical_banks_nonincident_vertex_disks V G δ e hei d a b hd htarget hparam hclosed
  have hex (i : G) := actual_axis_bank_simultaneous_two_ended_cuts (e i) (hei i) (hd i) (hab i) (ht i)
  choose R hR hcut using hex
  obtain ⟨R₀,hR₀,hRle⟩ := finite_positive_family_common_lower_bound R hR
  refine ⟨min R₀ D,lt_min hR₀ hD,?_⟩
  intro ρ hρ
  have hρD : ρ ≤ D := (hρ.2.trans_le (min_le_right _ _)).le
  have hρR (i : G) : ρ ∈ Ioo 0 (R i) := ⟨hρ.1,hρ.2.trans_le ((min_le_left _ _).trans (hRle i))⟩
  have hlocal (i : G) := (hcut i ρ (hρR i) ρ (hρR i)).2
  choose η τ₀ τ₁ hη hc₀ hc₁ hpc₀ hpc₁ hca₀ hca₁ hpca₀ hpca₁ hdata using hlocal
  have hbr (i : G) : ∃ u v : ℝ,a i < u ∧ u ≤ v ∧ v < b i ∧
      ∀ h ∈ Icc (-(η i)) (η i),u ≤ τ₀ i h ∧ τ₁ i h ≤ v := by
    have hzero : (0 : ℝ) ∈ Icc (-(η i)) (η i) := ⟨by linarith [hη i],(hη i).le⟩
    obtain ⟨hm,hhm,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hzero⟩ (hc₀ i)
    obtain ⟨hM,hhM,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hzero⟩ (hc₁ i)
    have hmdata := hdata i hm (abs_le.mpr hhm)
    have hMdata := hdata i hM (abs_le.mpr hhM)
    have hzeroData := hdata i 0 (by simpa using (hη i).le)
    have huv : τ₀ i hm ≤ τ₁ i hM :=
      (hmin hzero).trans ((hzeroData.2.1.trans hzeroData.2.2.1).le.trans (hmax hzero))
    exact ⟨τ₀ i hm,τ₁ i hM,hmdata.1,huv,hMdata.2.2.2.1,
      fun h hh => ⟨hmin hh,hmax hh⟩⟩
  choose u v hau huv hvb hbracket using hbr
  obtain ⟨η₀,hη₀,hηle⟩ := finite_positive_family_common_lower_bound η hη
  refine ⟨fun p q hpq => (hdis hpq).mono (closedBall_subset_closedBall hρD) (closedBall_subset_closedBall hρD),
    min η₀ α,τ₀,τ₁,u,v,lt_min hη₀ hα,?_,fun i => ⟨hau i,huv i,hvb i⟩,?_⟩
  · intro i
    have hle : min η₀ α ≤ η i := (min_le_left _ _).trans (hηle i)
    exact ⟨(hc₀ i).mono (Icc_subset_Icc (neg_le_neg hle) hle),
      (hc₁ i).mono (Icc_subset_Icc (neg_le_neg hle) hle)⟩
  intro i h hh
  have hhη : |h| ≤ η i := hh.trans ((min_le_left _ _).trans (hηle i))
  have hhα : |h| ≤ α := hh.trans (min_le_right _ _)
  obtain ⟨ha,h₀m,hm₁,hb,hs₀,hs₁,_hes₀,_hes₁,_he₀,_he₁,havoid,_hint₀,_hint₁⟩ := hdata i h hhη
  have h₀₁ : τ₀ i h < τ₁ i h := h₀m.trans hm₁
  have hpa := hp i (a i) (left_mem_Icc.mpr (hab i).le)
  have hpb := hp i (b i) (right_mem_Icc.mpr (hab i).le)
  have hav (p : V) (t : ℝ) (htt : t ∈ Ioo (τ₀ i h) (τ₁ i h)) :
      inverseAxisBank (e i) (d i) h t ∉ closedBall ((p : S) : ℂ) ρ := by
    by_cases hpi : (p : S) ∈ (i : Set S)
    · obtain ⟨u,hu,heq⟩ := hclosed i ▸ hpi
      have heu : u = a i ∨ u = b i := by
        by_cases hua : u = a i
        · exact Or.inl hua
        by_cases hub : u = b i
        · exact Or.inr hub
        have hui : u ∈ Ioo (a i) (b i) := ⟨lt_of_le_of_ne hu.1 (Ne.symm hua),lt_of_le_of_ne hu.2 hub⟩
        have hv := (hopen i).symm ▸ (show δ i u ∈ δ i '' Ioo (a i) (b i) from ⟨u,hui,rfl⟩)
        exact False.elim (hv.2 (heq.symm ▸ p.property))
      rcases heu with rfl | rfl
      · have hcentre : ((p : S) : ℂ) = inverseAxisBank (e i) (d i) 0 (a i) :=
          (congrArg Subtype.val heq).symm.trans hpa
        rw [hcentre]
        exact (havoid t htt).1
      · have hcentre : ((p : S) : ℂ) = inverseAxisBank (e i) (d i) 0 (b i) :=
          (congrArg Subtype.val heq).symm.trans hpb
        rw [hcentre]
        exact (havoid t htt).2
    · intro hz
      exact disjoint_left.mp (hfar i p hpi h hhα)
        ⟨t,⟨ha.le.trans htt.1.le,htt.2.le.trans hb.le⟩,rfl⟩
        (closedBall_subset_closedBall hρD hz)
  refine ⟨ha,h₀₁,hb,hpa ▸ hs₀,hpb ▸ hs₁,hav,?_,hbracket i h (abs_le.mp hhη)⟩
  intro p z hz hzs
  obtain ⟨t,htt,rfl⟩ := hz
  by_cases ht₀ : t = τ₀ i h
  · exact Or.inl (congrArg _ ht₀)
  by_cases ht₁ : t = τ₁ i h
  · exact Or.inr (congrArg _ ht₁)
  exact False.elim (hav p t ⟨lt_of_le_of_ne htt.1 (Ne.symm ht₀),lt_of_le_of_ne htt.2 ht₁⟩
    (sphere_subset_closedBall hzs))
end MCWDClassification
