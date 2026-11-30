module
public import MCWDClassification.RegularPhysicalImageSideMass
public import MCWDClassification.ConnectedEdgeFrontierIncidence
public import MCWDClassification.PhysicalBoundaryBranchGerms
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Whole-plane canonical incidence from the ACTUAL compact analytic
source, including peripheral edges. The physical side profiles are chosen
with target neighborhood univ; no target-boundary neighborhood or supplied
whole-edge incidence is required. The finite exception precedes any graph. -/
theorem exists_compact_source_whole_layer_edge_incidence
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    (C : Set ℂ) (hC : IsOpen C) (hCc : IsConnected C)
    (hK : IsCompact (closure C)) (hreg : closure C ⊆ f.regularSet)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A)
    (T E₀ : Set ℂ) (hE₀ : E₀.Finite) (hTE : f.representative '' T ⊆ E₀)
    (hsource : ∀ p ∈ frontier C,p ∉ T → FunctionTheory.HasRegularAnalyticArcAt (frontier C) p)
    (himage : ∀ y ∈ f.representative '' frontier C,y ∉ E₀ →
      FunctionTheory.HasRegularAnalyticArcAt (f.representative '' frontier C) y)
 :
    ∃ E : Set ℂ,E.Finite ∧
      ∀ B : Set ℂ,IsPreconnected B → B ⊆ (f.representative '' frontier C) \ E →
      ∀ level : ℕ∞,
        B ⊆ frontier {y | level ≤ MCWDClassification.fibreMultiplicity f.representative C y} ∨
          Disjoint B (frontier {y | level ≤ MCWDClassification.fibreMultiplicity f.representative C y}) := by
  classical
  obtain ⟨_N,_hN,E,hE,hfamilies⟩ := f.exists_physical_image_local_canonical_side_mass
    hn C hC hCc hK hreg J hJ hdis hfront T E₀ hE₀ hTE hsource himage univ isOpen_univ
  refine ⟨E,hE,?_⟩
  intro B hB hBQ level
  apply MCWDClassification.frontier_incidence_constant_on_preconnected_edge hB
    (fun y hy => (hBQ hy).1)
  intro y hy
  obtain ⟨e,_hye,_he,_hei,_he0,_haxis,hF,O,q,t,_hO,_hyO,_hpair,_hbranches,_hfull,_hgerm,
    σ,P,_hPsub,_hPtargets,_hLc,_hRc,_hside,hleft,hright,hedge,_hmass⟩ :=
      hfamilies y ⟨(hBQ hy).1,mem_univ _⟩ (hBQ hy).2
  let := hF.fintype
  let v := MCWDClassification.fibreMultiplicity f.representative C
  let base := v y
  let left := base + ((Finset.univ.filter (fun p => σ p = true)).card : ℕ∞)
  let right := base + ((Finset.univ.filter (fun p => σ p = false)).card : ℕ∞)
  have hh := P.superlevel_frontier_inter_neighborhood v base left right level
    hedge hleft hright (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le)
  refine ⟨P.neighborhood,P.neighborhood_open,P.mem_neighborhood,?_⟩
  split_ifs at hh with h
  · exact Or.inl hh
  · exact Or.inr hh
end WanderingDynamics.PlaneMeromorphicMap
