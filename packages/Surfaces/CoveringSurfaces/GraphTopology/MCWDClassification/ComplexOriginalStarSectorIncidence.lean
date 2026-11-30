module
public import MCWDClassification.ComplexOriginalStarGapFrontier
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The SAME derived actual complex sectors retain exact local frontiers,
closures and incidence with ORIGINAL branch labels. No tangent separation,
sector or occupied-side conclusion is assumed. -/
theorem complex_original_star_sector_incidence
    {ι : Type*} [Fintype ι] (γ : ι → ℝ → ℂ) (p : ℂ) (s : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ i,0 < s i)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p})
    (h2 : ∃ i j : ι,i ≠ j) :
    ∃ (e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r) (P : Set (ι × ι)),
      (∀ i t,(e i t : ℝ) = ‖γ i t-p‖) ∧
      (∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) ∧ P.Finite ∧
      (∀ ij,ij ∈ P ↔ ∀ ρ,Plane.IsSectorPair
        (range (fun k => originalStarRadialDirection γ p e k ρ))
        (originalStarRadialDirection γ p e ij.1 ρ) (originalStarRadialDirection γ p e ij.2 ρ)) ∧
      (∀ ij ∈ P,IsOpen (complexOriginalStarGap γ p e ij) ∧
        IsConnected (complexOriginalStarGap γ p e ij) ∧
        ∀ z ∈ complexOriginalStarGap γ p e ij,
          connectedComponentIn (ball p r \ ⋃ i,γ i '' Icc 0 (s i)) z = complexOriginalStarGap γ p e ij) ∧
      (∀ ij ∈ P,
        frontier (complexOriginalStarGap γ p e ij) ∩ ball p r =
          (γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2)) ∩ ball p r) ∧
      (∀ ij ∈ P,
        closure (complexOriginalStarGap γ p e ij) ∩ ball p r =
          (complexOriginalStarGap γ p e ij ∪ γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2)) ∩ ball p r) ∧
      (∀ ij ∈ P,∀ k z,z ∈ γ k '' Icc 0 (s k) → z ∈ ball p r → z ≠ p →
        (z ∈ frontier (complexOriginalStarGap γ p e ij) ↔ k = ij.1 ∨ k = ij.2)) ∧
      (∀ ij ∈ P,∀ kl ∈ P,ij ≠ kl → Disjoint (complexOriginalStarGap γ p e ij) (complexOriginalStarGap γ p e kl)) ∧
      (⋃ ij ∈ P,complexOriginalStarGap γ p e ij) = ball p r \ ⋃ i,γ i '' Icc 0 (s i) := by
  obtain ⟨e,P,he,hrad,hfin,hP,htop,hdis,hcover⟩ :=
    complex_original_star_sector_components γ p s hr hs hc hzero hmono hend hpair h2
  obtain ⟨g,hg,_hgrad,_hgimage,hgc,hgd,_hgi,_hgtrace⟩ :=
    original_star_polar_direction_data γ p s r hs hc hzero hmono hend hpair
  have heg : e = g := by
    funext i
    apply Homeomorph.ext
    intro t
    exact Subtype.ext ((he i t).trans (hg i t).symm)
  subst g
  have hfront (ij : ι × ι) (hij : ij ∈ P) :=
    complexOriginalStarGap_frontier_inter_ball γ p hr e he hrad hs hzero hgc hgd ij.1 ij.2
      (fun ρ => ((hP ij).mp hij ρ).2.2.1)
  have hclosure (ij : ι × ι) (hij : ij ∈ P) :=
    complexOriginalStarGap_closure_inter_ball γ p hr e he hrad hs hzero hgc hgd ij.1 ij.2
      (fun ρ => ((hP ij).mp hij ρ).2.2.1)
  refine ⟨e,P,he,hrad,hfin,hP,htop,hfront,hclosure,?_,hdis,hcover⟩
  intro ij hij k z hzk hzb hzp
  constructor
  · intro hzfr
    have hz : z ∈ (γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2)) ∩ ball p r :=
      (hfront ij hij) ▸ ⟨hzfr,hzb⟩
    rcases hz.1 with hzi | hzj
    · left
      by_contra hne
      exact hzp (hpair k ij.1 hne ⟨hzk,hzi⟩)
    · right
      by_contra hne
      exact hzp (hpair k ij.2 hne ⟨hzk,hzj⟩)
  · intro hk
    have hz : z ∈ (γ ij.1 '' Icc 0 (s ij.1) ∪ γ ij.2 '' Icc 0 (s ij.2)) ∩ ball p r := by
      refine ⟨?_,hzb⟩
      rcases hk with rfl | rfl
      · exact Or.inl hzk
      · exact Or.inr hzk
    exact ((hfront ij hij).symm ▸ hz).1
end MCWDClassification
