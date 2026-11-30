module
public import MCWDClassification.ThreeBranchThreeRegionFrontierGerms
public import MCWDClassification.LiteralSegmentStarRadialData
public import MCWDClassification.AnalyticComponentFrontiers
@[expose] public section
noncomputable section
open Set Function Metric Filter Schoenflies
open scoped Topology
namespace MCWDClassification
/-- At an ACTUAL three-segment target endpoint shared by TWO distinct
cut cells, each cell frontier is locally exactly TWO ORIGINAL segments.
The third approaching region is the genuine exterior of closure(Omega).
No local one-gap assignment, sector count or cell-frontier chart is assumed. -/
theorem three_segment_two_cell_frontier_germs
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ closure Ω)
    (p a b c : ℂ) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (hab : segment ℝ p a ∩ segment ℝ p b = {p})
    (hac : segment ℝ p a ∩ segment ℝ p c = {p})
    (hbc : segment ℝ p b ∩ segment ℝ p c = {p})
    (hsa : segment ℝ p a ⊆ frontier Ω) (hsb : segment ℝ p b ⊆ frontier Ω)
    (hsc : segment ℝ p c ⊆ K)
    (hFg : ∀ᶠ z in 𝓝 p,z ∈ frontier Ω ↔ z ∈ segment ℝ p a ∪ segment ℝ p b)
    (hKg : ∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ segment ℝ p c)
    (l u : ℂ) (hne : connectedComponentIn (Ω \ K) l ≠ connectedComponentIn (Ω \ K) u)
    (hpL : p ∈ frontier (connectedComponentIn (Ω \ K) l))
    (hpR : p ∈ frontier (connectedComponentIn (Ω \ K) u))
    (hex : p ∉ interior (closure Ω)) :
    (∃ v w : ℂ,p ≠ v ∧ p ≠ w ∧ segment ℝ p v ∩ segment ℝ p w = {p} ∧
      ∀ᶠ z in 𝓝 p,z ∈ frontier (connectedComponentIn (Ω \ K) l) ↔
        z ∈ segment ℝ p v ∪ segment ℝ p w) ∧
    (∃ v w : ℂ,p ≠ v ∧ p ≠ w ∧ segment ℝ p v ∩ segment ℝ p w = {p} ∧
      ∀ᶠ z in 𝓝 p,z ∈ frontier (connectedComponentIn (Ω \ K) u) ↔
        z ∈ segment ℝ p v ∪ segment ℝ p w) := by
  classical
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp (hFg.and hKg)
  let d := min ‖a-p‖ (min ‖b-p‖ ‖c-p‖)
  have hd : 0 < d := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpa.symm))
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hpb.symm)) (norm_pos_iff.mpr (sub_ne_zero.mpr hpc.symm)))
  let r := min ε d
  have hr : 0 < r := lt_min hε hd
  let q : Fin 3 → ℂ := fun i => if i = 0 then a else if i = 1 then b else c
  have hq : ∀ i,p ≠ q i := by
    intro i;fin_cases i
    · exact hpa
    · exact hpb
    · exact hpc
  have hrq : ∀ i,r ≤ ‖q i-p‖ := by
    intro i
    have hd0 : r ≤ d := min_le_right _ _
    fin_cases i
    · exact hd0.trans (min_le_left _ _)
    · exact hd0.trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact hd0.trans ((min_le_right _ _).trans (min_le_right _ _))
  let γ := fun i (t : ℝ) => p+t • (q i-p)
  let s := fun i => r/‖q i-p‖
  obtain ⟨hs,hc,hzero,hmono,hend,himage⟩ := literal_segment_star_radial_data p q hq hr hrq
  have hfull (i : Fin 3) : γ i '' Icc 0 (s i) ⊆ segment ℝ p (q i) := by rw [himage i];exact inter_subset_left
  have hpairSeg : ∀ i j : Fin 3,i ≠ j → segment ℝ p (q i) ∩ segment ℝ p (q j) = {p} := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q,inter_comm]
  have hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p} := by
    intro i j hij z hz
    exact hpairSeg i j hij ▸ ⟨hfull i hz.1,hfull j hz.2⟩
  let B := ⋃ i,γ i '' Icc 0 (s i)
  let F := Ω \ K
  let L := connectedComponentIn F l
  let R := connectedComponentIn F u
  let O := (closure Ω)ᶜ
  have hF : IsOpen F := hΩ.sdiff hK
  have hBsub : B ⊆ frontier Ω ∪ K := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
    fin_cases i
    · exact Or.inl (hsa (hfull 0 hzi))
    · exact Or.inl (hsb (hfull 1 hzi))
    · exact Or.inr (hsc (hfull 2 hzi))
  have hBcl : B ⊆ closure Ω := hBsub.trans (union_subset frontier_subset_closure hKΩ)
  have hlocal (z : ℂ) (hz : z ∈ ball p r) :
      (z ∈ frontier Ω ↔ z ∈ segment ℝ p a ∪ segment ℝ p b) ∧ (z ∈ K ↔ z ∈ segment ℝ p c) :=
    hεsub ((ball_subset_ball (min_le_left ε d)) hz)
  have hbar : (frontier Ω ∪ K) ∩ ball p r ⊆ B := by
    intro z hz
    have hzcb : z ∈ closedBall p r := mem_closedBall.mpr (mem_ball.mp hz.2).le
    rcases hz.1 with hzF | hzK
    · rcases (hlocal z hz.2).1.mp hzF with hza | hzb
      · exact mem_iUnion.mpr ⟨0,by rw [himage 0];exact ⟨hza,hzcb⟩⟩
      · exact mem_iUnion.mpr ⟨1,by rw [himage 1];exact ⟨hzb,hzcb⟩⟩
    · exact mem_iUnion.mpr ⟨2,by rw [himage 2];exact ⟨(hlocal z hz.2).2.mp hzK,hzcb⟩⟩
  have hcompfront (x : ℂ) : frontier (connectedComponentIn F x) ⊆ frontier Ω ∪ K := by
    intro z hz
    have hnon : (connectedComponentIn F x).Nonempty := by
      by_contra hn
      have he := not_nonempty_iff_eq_empty.mp hn
      rw [he,frontier_empty] at hz
      exact hz
    have hx := connectedComponentIn_nonempty_iff.mp hnon
    have heq := connectedComponentIn_open_eq_compl_frontier hF hx
    rw [heq] at hz
    have hzF : z ∈ frontier F := frontier_component_compl_subset isClosed_frontier x hz
    rcases frontier_inter_subset Ω Kᶜ hzF with ⟨hzΩ,_⟩ | ⟨_,hzK⟩
    · exact Or.inl hzΩ
    · rw [frontier_compl] at hzK
      exact Or.inr (hK.closure_eq ▸ frontier_subset_closure hzK)
  have hLR : Disjoint L R := by
    apply disjoint_left.mpr
    intro z hzL hzR
    exact hne ((connectedComponentIn_eq hzL).trans (connectedComponentIn_eq hzR).symm)
  have hLO : Disjoint L O := by
    apply disjoint_left.mpr
    intro z hzL hzO
    exact hzO (subset_closure (connectedComponentIn_subset F l hzL).1)
  have hRO : Disjoint R O := by
    apply disjoint_left.mpr
    intro z hzR hzO
    exact hzO (subset_closure (connectedComponentIn_subset F u hzR).1)
  let U : Fin 3 → Set ℂ := fun j => if j = 0 then L else if j = 1 then R else O
  have hUo : ∀ j,IsOpen (U j) := by
    intro j;fin_cases j
    · exact hF.connectedComponentIn
    · exact hF.connectedComponentIn
    · exact isClosed_closure.isOpen_compl
  have hUd : Pairwise (Disjoint on U) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | exact hLR | exact hLR.symm | exact hLO | exact hLO.symm | exact hRO | exact hRO.symm
  have hUa : ∀ j,p ∈ closure (U j) := by
    intro j;fin_cases j
    · exact frontier_subset_closure hpL
    · exact frontier_subset_closure hpR
    · change p ∈ closure (closure Ω)ᶜ
      rw [closure_compl]
      exact hex
  have hUavoid : ∀ j,U j ∩ ball p r ⊆ ball p r \ B := by
    intro j z hz
    refine ⟨hz.2,?_⟩
    intro hzB
    have hh := hBsub hzB
    fin_cases j
    · have hzF := connectedComponentIn_subset F l hz.1
      rcases hh with h | h
      · exact h.2 (hΩ.interior_eq.symm ▸ hzF.1)
      · exact hzF.2 h
    · have hzF := connectedComponentIn_subset F u hz.1
      rcases hh with h | h
      · exact h.2 (hΩ.interior_eq.symm ▸ hzF.1)
      · exact hzF.2 h
    · exact hz.1 (hBcl hzB)
  have hUF : ∀ j,frontier (U j) ∩ ball p r ⊆ B := by
    intro j z hz
    apply hbar
    refine ⟨?_,hz.2⟩
    fin_cases j
    · exact hcompfront l hz.1
    · exact hcompfront u hz.1
    · apply Or.inl
      have hh : z ∈ frontier (closure Ω)ᶜ := hz.1
      rw [frontier_compl] at hh
      exact frontier_closure_subset hh
  obtain ⟨σ,_hσ,hsig⟩ := three_branch_three_region_frontier_germs γ p s hr hs hc hzero hmono hend hpair
    U hUo hUd hUa hUavoid hUF
  have hresult (j : Fin 3) : ∃ v w : ℂ,p ≠ v ∧ p ≠ w ∧ segment ℝ p v ∩ segment ℝ p w = {p} ∧
      ∀ᶠ z in 𝓝 p,z ∈ frontier (U j) ↔ z ∈ segment ℝ p v ∪ segment ℝ p w := by
    refine ⟨q (σ j).1,q (σ j).2,hq _,hq _,hpairSeg _ _ (hsig j).1,?_⟩
    filter_upwards [(hsig j).2,isOpen_ball.mem_nhds (mem_ball_self hr : p ∈ ball p r)] with z hz hzb
    have hzcb : z ∈ closedBall p r := mem_closedBall.mpr (mem_ball.mp hzb).le
    have him (i : Fin 3) : γ i '' Icc 0 (s i) = segment ℝ p (q i) ∩ closedBall p r := himage i
    rw [him (σ j).1,him (σ j).2] at hz
    simpa only [mem_union,mem_inter_iff,hzcb,and_true] using hz
  exact ⟨hresult 0,hresult 1⟩
end MCWDClassification
