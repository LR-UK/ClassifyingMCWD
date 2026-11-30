module
public import MCWDClassification.FiniteStarSectorCardinality
public import MCWDClassification.ThreeRegionsUniqueLocalSectors
@[expose] public section
noncomputable section
open Set Function Metric Filter Schoenflies
open scoped Topology
namespace MCWDClassification
/-- THREE ordinary disjoint regions approaching a genuine THREE-branch
hub have local frontiers consisting of exactly TWO of its ORIGINAL branches.
All gaps, their cardinality, occupied labels and local frontier equalities
are derived. No local component, sector or two-branch frontier conclusion
is supplied as a premise. -/
theorem three_branch_three_region_frontier_germs
    (γ : Fin 3 → ℝ → ℂ) (p : ℂ) (s : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i,0 < s i) (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i)))
    (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    (U : Fin 3 → Set ℂ) (hU : ∀ j,IsOpen (U j))
    (hdis : Pairwise (Disjoint on U)) (happroach : ∀ j,p ∈ closure (U j))
    (hUB : ∀ j,U j ∩ ball p r ⊆ ball p r \ ⋃ i,γ i '' Icc 0 (s i))
    (hfront : ∀ j,frontier (U j) ∩ ball p r ⊆ ⋃ i,γ i '' Icc 0 (s i)) :
    ∃ σ : Fin 3 → Fin 3 × Fin 3,Injective σ ∧
      ∀ j,(σ j).1 ≠ (σ j).2 ∧
        ∀ᶠ z in 𝓝 p,z ∈ frontier (U j) ↔
          z ∈ γ (σ j).1 '' Icc 0 (s (σ j).1) ∪ γ (σ j).2 '' Icc 0 (s (σ j).2) := by
  classical
  obtain ⟨e,P,he,hrad,hPf,hP,htop,hfrontQ,_hcl,_hinc,_hdis,hcover⟩ :=
    complex_original_star_sector_incidence γ p s hr hs hc hzero hmono hend hpair ⟨0,1,by decide⟩
  obtain ⟨g,hg,_hgrad,_himage,_hgc,hgd,hgi,_htrace⟩ :=
    original_star_polar_direction_data γ p s r hs hc hzero hmono hend hpair
  have heg : e = g := by
    funext i
    apply Homeomorph.ext
    intro t
    exact Subtype.ext ((he i t).trans (hg i t).symm)
  subst g
  let ρ : Ioo (0 : ℝ) r := ⟨r/2,by constructor <;> linarith⟩
  let d := fun i => originalStarRadialDirection γ p e i ρ
  have hcard : P.ncard ≤ 3 := by
    have hh := indexed_sector_pairs_ncard_le_branches d (fun i => hgd i ρ) (hgi ρ) P
      (fun ij hij => (hP ij).mp hij ρ)
    simpa only [Fintype.card_fin] using hh
  obtain ⟨σ,hσi,hσP,hσeq⟩ := three_regions_unique_local_sectors P hPf hcard
    (complexOriginalStarGap γ p e) (fun ij hij => (htop ij hij).2.1)
    hr (⋃ i,γ i '' Icc 0 (s i)) hcover U hU hdis happroach hUB hfront
  refine ⟨σ,hσi,?_⟩
  intro j
  have hne : (σ j).1 ≠ (σ j).2 := by
    intro h
    exact ((hP (σ j)).mp (hσP j) ρ).2.2.1 (congrArg d h)
  refine ⟨hne,?_⟩
  have heq : frontier (U j) ∩ ball p r =
      (γ (σ j).1 '' Icc 0 (s (σ j).1) ∪ γ (σ j).2 '' Icc 0 (s (σ j).2)) ∩ ball p r := by
    calc
      frontier (U j) ∩ ball p r = frontier (U j ∩ ball p r) ∩ ball p r :=
        (frontier_inter_open_inter isOpen_ball).symm
      _ = frontier (complexOriginalStarGap γ p e (σ j)) ∩ ball p r := by rw [hσeq j]
      _ = _ := hfrontQ (σ j) (hσP j)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr : p ∈ ball p r)] with z hz
  have hh := Set.ext_iff.mp heq z
  simpa only [mem_inter_iff,hz,and_true] using hh
end MCWDClassification
