module
public import MCWDClassification.ComplexOriginalStarSectorIncidence
public import MCWDClassification.ConnectedSectorOccupation
@[expose] public section
noncomputable section
open Set Metric Filter Function Schoenflies
namespace MCWDClassification

/-- A component approaching an ACTUAL three-branch endpoint meets the
original boundary away from the endpoint. Two labels belong to C and one
to P. Consecutive-sector incidence and occupation are DERIVED from the
original branches, not a supplied bank/contact conclusion. This is the
local geometric input for joining the two banks along C minus its endpoint. -/
theorem three_branch_endpoint_component_boundary_contact
    {Ω P C : Set ℂ} (hΩ : IsOpen Ω) (hP : IsClosed P)
    (γ : Fin 3 → ℝ → ℂ) (p : ℂ) (s : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i,0 < s i)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    (hboundary : ∀ i : Fin 3,i ≠ 2 → γ i '' Icc 0 (s i) ⊆ C)
    (hcut : γ 2 '' Icc 0 (s 2) ⊆ P) (hCF : C ⊆ frontier Ω)
    (hfront : frontier Ω ∩ ball p r ⊆ ⋃ i,γ i '' Icc 0 (s i))
    (hPstar : P ∩ ball p r ⊆ ⋃ i,γ i '' Icc 0 (s i))
    (x : ℂ) (hpx : p ∈ closure (connectedComponentIn (Ω \ P) x)) :
    ((C \ {p}) ∩ frontier (connectedComponentIn (Ω \ P) x)).Nonempty := by
  let B := ⋃ i,γ i '' Icc 0 (s i)
  let F := Ω \ P
  let U := connectedComponentIn F x
  have hF : IsOpen F := hΩ.sdiff hP
  have hBavoid : Disjoint F B := by
    rw [disjoint_left]
    intro z hz hzB
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hzB
    by_cases hi : i = 2
    · subst i
      exact hz.2 (hcut hzi)
    · exact (hCF (hboundary i hi hzi)).2 (hΩ.interior_eq.symm ▸ hz.1)
  obtain ⟨e,G,he,hrad,_hGfin,hG,hgap,hgapfront,_hgapclosure,_hinc,_hdis,hcover⟩ :=
    complex_original_star_sector_incidence γ p s hr hs hc hzero hmono hend hpair
      ⟨0,1,by decide⟩
  obtain ⟨w,hwb,hwU⟩ := mem_closure_iff.mp hpx (ball p r) isOpen_ball (mem_ball_self hr)
  have hwF : w ∈ F := connectedComponentIn_subset F x hwU
  have hwB : w ∉ B := fun h => disjoint_left.mp hBavoid hwF h
  have hwcover : w ∈ ⋃ ij ∈ G,complexOriginalStarGap γ p e ij := hcover.symm ▸ ⟨hwb,hwB⟩
  obtain ⟨ij,hij,hwQ⟩ := mem_iUnion₂.mp hwcover
  let Q := complexOriginalStarGap γ p e ij
  have hQB : Q ⊆ ball p r \ B := by
    intro z hz
    exact hcover ▸ mem_iUnion₂.mpr ⟨ij,hij,hz⟩
  have hQavoid : Disjoint Q (frontier Ω) := by
    rw [disjoint_left]
    intro z hz hzf
    exact (hQB hz).2 (hfront ⟨hzf,(hQB hz).1⟩)
  have hQΩ : Q ⊆ Ω := by
    rcases preconnected_frontier_avoidance_dichotomy (hgap ij hij).2.1.isPreconnected hQavoid with hi | hi
    · exact hi.trans interior_subset
    · exact False.elim ((interior_subset (hi hwQ)) hwF.1)
  have hQF : Q ⊆ F := by
    intro z hz
    exact ⟨hQΩ hz,fun hzP => (hQB hz).2 (hPstar ⟨hzP,(hQB hz).1⟩)⟩
  have hQU : Q ⊆ U := by
    have hh := (hgap ij hij).2.1.isPreconnected.subset_connectedComponentIn hwQ hQF
    change Q ⊆ connectedComponentIn F x
    rw [connectedComponentIn_eq hwU]
    exact hh
  have hijne : ij.1 ≠ ij.2 := by
    intro heq
    let ρ : Ioo (0 : ℝ) r := ⟨r/2,by constructor <;> linarith⟩
    have hh := ((hG ij).mp hij ρ).2.2.1
    exact hh (congrArg (fun k => originalStarRadialDirection γ p e k ρ) heq)
  let k : Fin 3 := if ij.1 = 2 then ij.2 else ij.1
  have hk : k ≠ 2 := by
    dsimp [k]
    split_ifs with h
    · exact fun h2 => hijne (h.trans h2.symm)
    · exact h
  have hkad : k = ij.1 ∨ k = ij.2 := by
    dsimp [k]
    split_ifs <;> simp
  let t := s k/2
  have ht : t ∈ Icc (0 : ℝ) (s k) := by dsimp [t];constructor <;> linarith [hs k]
  have h0 : (0 : ℝ) ∈ Icc 0 (s k) := ⟨le_rfl,(hs k).le⟩
  have hsk : s k ∈ Icc (0 : ℝ) (s k) := ⟨(hs k).le,le_rfl⟩
  let z := γ k t
  have hzγ : z ∈ γ k '' Icc 0 (s k) := ⟨t,ht,rfl⟩
  have hpos : 0 < ‖z-p‖ := by
    have hh := hmono k h0 ht (show 0 < t by dsimp [t];linarith [hs k])
    simpa only [hzero k,sub_self,norm_zero] using hh
  have hzlt : ‖z-p‖ < r := by
    have hh := hmono k ht hsk (show t < s k by dsimp [t];linarith [hs k])
    change ‖γ k t-p‖ < ‖γ k (s k)-p‖ at hh
    rwa [hend k] at hh
  have hzb : z ∈ ball p r := by simpa only [mem_ball,dist_eq_norm] using hzlt
  have hznot : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp hpos)
  have hzC : z ∈ C := hboundary k hk hzγ
  have hzpair : z ∈ γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2) := by
    rcases hkad with h | h
    · exact Or.inl (h ▸ hzγ)
    · exact Or.inr (h ▸ hzγ)
  have hzfrontQ : z ∈ frontier Q := by
    have hh : z ∈ (γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2)) ∩ ball p r := ⟨hzpair,hzb⟩
    rw [←hgapfront ij hij] at hh
    exact hh.1
  have hzclosureU : z ∈ closure U := closure_mono hQU (frontier_subset_closure hzfrontQ)
  have hznotU : z ∉ U := by
    intro hzU
    have hzΩ : z ∈ Ω := (connectedComponentIn_subset F x hzU).1
    exact (hCF hzC).2 (hΩ.interior_eq.symm ▸ hzΩ)
  refine ⟨z,⟨hzC,?_⟩,?_⟩
  · simpa only [mem_singleton_iff] using hznot
  · exact hF.connectedComponentIn.frontier_eq.symm ▸ ⟨hzclosureU,hznotU⟩

end MCWDClassification
