module
public import MCWDClassification.FiniteSetGermDeduplication
public import MCWDClassification.TopologicalFiniteStarLocalOpenArcs
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Select geometric half-branch representatives from the ORIGINAL compact
embedded branches. Coincidence/isolation is a set-germ input (derived from
analytic extensions in applications); finite tail exclusion constructs the
actual shorter star. Every original source label maps to an exact restricted
carrier, so this geometric deduplication does not quotient sheet counts. -/
theorem finite_embedded_germ_star_representatives
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    (S : Set X) (γ : ι → ℝ → X) (p : X)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (hS : ∀ i,γ i '' Icc 0 1 ⊆ S)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ S ↔ z ∈ ⋃ i,γ i '' Icc 0 1)
    (hpair : ∀ i j,(∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 ↔ z ∈ γ j '' Icc 0 1) ∨
      (∀ᶠ z in 𝓝 p,z ∈ (γ i '' Icc 0 1) ∩ (γ j '' Icc 0 1) → z = p)) :
    ∃ (U : Set X) (F : Finset (Set X)) (j : F → ι) (δ : F → ℝ → X) (N : Set X),
      IsOpen U ∧ p ∈ U ∧ (∀ i,U ∩ (γ i '' Icc 0 1) ∈ F) ∧
      (∀ B : F,B.val = U ∩ (γ (j B) '' Icc 0 1)) ∧
      (∀ B : F,∃ a : ℝ,0 < a ∧ a < 1 ∧ ∀ t,δ B t = γ (j B) (a*t)) ∧
      (∀ B : F,ContinuousOn (δ B) (Icc 0 1) ∧ InjOn (δ B) (Icc 0 1) ∧
        δ B 0 = p ∧ δ B '' Icc 0 1 ⊆ S ∩ B.val) ∧
      (∀ B C : F,B ≠ C → (δ B '' Icc 0 1) ∩ (δ C '' Icc 0 1) ⊆ {p}) ∧
      IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧ S ∩ N ⊆ ⋃ B : F,δ B '' Icc 0 1 := by
  classical
  have hpγ (i : ι) : p ∈ γ i '' Icc (0 : ℝ) 1 :=
    ⟨0,left_mem_Icc.mpr zero_le_one,hzero i⟩
  obtain ⟨U,hU,hpU,F,hFcover,hF,hlabel,hFpair⟩ :=
    finite_set_germs_distinct_carriers (fun i => γ i '' Icc 0 1) p hpγ hpair
  choose j hj using (fun B : F => (hF B B.property).2.2)
  obtain ⟨M,hM,hMo,hpM⟩ := mem_nhds_iff.mp hgerm
  let N₀ := U ∩ M
  have hN₀ : IsOpen N₀ := hU.inter hMo
  have hpN₀ : p ∈ N₀ := ⟨hpU,hpM⟩
  let ψ : F → ℝ → X := fun B => γ (j B)
  have hcover : S ∩ N₀ ⊆ ⋃ B : F,ψ B '' Icc 0 1 := by
    rintro z ⟨hzS,hzU,hzM⟩
    obtain ⟨i,hzi⟩ := mem_iUnion.mp ((hM hzM).mp hzS)
    let B : F := ⟨U ∩ (γ i '' Icc 0 1),hlabel i⟩
    have hzB : z ∈ B.val := ⟨hzU,hzi⟩
    have hzj : z ∈ ψ B '' Icc 0 1 := (hj B ▸ hzB).2
    exact mem_iUnion.mpr ⟨B,hzj⟩
  obtain ⟨a,N,ha,hN,hpN,hNN₀,hNcover⟩ :=
    finite_embedded_star_initial_windows S ψ p (fun B => hc (j B))
      (fun B => hi (j B)) (fun B => hzero (j B)) N₀ hN₀ hpN₀ hcover
  let δ : F → ℝ → X := fun B t => ψ B (0+(a B-0)*t)
  have hparam (B : F) := embedded_interval_unit_parameterisation (ψ B) 0 (a B) (ha B).1
    ((hc (j B)).mono (Icc_subset_Icc le_rfl (ha B).2.1.le))
    ((hi (j B)).mono (Icc_subset_Icc le_rfl (ha B).2.1.le))
  have hclosed (B : F) : δ B '' Icc 0 1 = ψ B '' Icc 0 (a B) :=
    (hparam B).2.2.2.2.1
  have hsub (B : F) : δ B '' Icc 0 1 ⊆ S ∩ B.val := by
    rw [hclosed B]
    rintro z ⟨t,ht,rfl⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1,ht.2.trans (ha B).2.1.le⟩
    have hzU : ψ B t ∈ U := ((ha B).2.2 ⟨t,ht,rfl⟩).1
    exact ⟨hS (j B) ⟨t,ht1,rfl⟩,(hj B).symm ▸ ⟨hzU,⟨t,ht1,rfl⟩⟩⟩
  refine ⟨U,F,j,δ,N,hU,hpU,hlabel,hj,?_,?_,?_,hN,hpN,
    hNN₀.trans inter_subset_left,?_⟩
  · intro B
    refine ⟨a B,(ha B).1,(ha B).2.1,?_⟩
    intro t
    simp only [δ,ψ,sub_zero,zero_add]
  · intro B
    exact ⟨(hparam B).1,(hparam B).2.1,
      (hparam B).2.2.1.trans (hzero (j B)),hsub B⟩
  · intro B C hne z hz
    exact hFpair B B.property C C.property (fun heq => hne (Subtype.ext heq))
      ⟨(hsub B hz.1).2,(hsub C hz.2).2⟩
  · intro z hz
    obtain ⟨B,hzB⟩ := mem_iUnion.mp (hNcover hz)
    exact mem_iUnion.mpr ⟨B,(hclosed B).symm ▸ hzB⟩

/-- Finite potentially coincident half-germs give an ACTUAL finite local
unit-arc patch after geometric representative selection. Pairwise distinct
half-arcs, short windows and open punctured edges are all conclusions. -/
theorem finite_embedded_branch_germs_local_open_arc_patch
    {X ι : Type*} [TopologicalSpace X] [T2Space X] [Fintype ι]
    (S : Set X) (γ : ι → ℝ → X) (p : X) (hpS : p ∈ S)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 1))
    (hi : ∀ i,InjOn (γ i) (Icc 0 1)) (hzero : ∀ i,γ i 0 = p)
    (hS : ∀ i,γ i '' Icc 0 1 ⊆ S)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ S ↔ z ∈ ⋃ i,γ i '' Icc 0 1)
    (hpair : ∀ i j,(∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 ↔ z ∈ γ j '' Icc 0 1) ∨
      (∀ᶠ z in 𝓝 p,z ∈ (γ i '' Icc 0 1) ∩ (γ j '' Icc 0 1) → z = p)) :
    ∃ (T : Finset (ℝ → S)) (N : Set S),
      (∀ δ ∈ T,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧ IsOpen (δ '' Ioo 0 1)) ∧
      IsOpen N ∧ (⟨p,hpS⟩ : S) ∈ N ∧ N ⊆ ⋃ δ ∈ T,δ '' Icc 0 1 := by
  obtain ⟨U,F,j,δ,N,hU,hpU,hlabel,hj,ha,hdata,hpair',hN,hpN,hNU,hcover⟩ :=
    finite_embedded_germ_star_representatives S γ p hc hi hzero hS hgerm hpair
  exact finite_topological_star_local_open_arc_patch S δ p hpS
    (fun B => (hdata B).1) (fun B => (hdata B).2.1)
    (fun B => (hdata B).2.2.1) (fun B => (hdata B).2.2.2.trans inter_subset_left)
    hpair' N hN hpN hcover
end MCWDClassification
