module
public import MCWDClassification.ProperHolomorphicComponentSurjectivity
public import MCWDClassification.ProperOpenPreimageClosure

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Bolsch's full-fibre seed identifies the actual selected component
with the entire open preimage. The seed is an actual connected subset
containing the whole original fibre; connectedness of the full preimage
and component equality are conclusions. -/
theorem proper_holomorphic_full_fibre_seed_component
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (K : Set ℂ) (hK : IsConnected K) (hKW : K ⊆ (U : Set ℂ) ∩ f ⁻¹' Ω)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (hFibre : (U : Set ℂ) ∩ f ⁻¹' {w₀} ⊆ K)
    {a : ℂ} (ha : a ∈ K) :
    connectedComponentIn ((U : Set ℂ) ∩ f ⁻¹' Ω) a = (U : Set ℂ) ∩ f ⁻¹' Ω ∧
      IsConnected ((U : Set ℂ) ∩ f ⁻¹' Ω) := by
  let W := (U : Set ℂ) ∩ f ⁻¹' Ω
  let A := connectedComponentIn W a
  have haW : a ∈ W := hKW ha
  have hKA : K ⊆ A := hK.isPreconnected.subset_connectedComponentIn ha hKW
  have hEq : A = W := by
    apply Subset.antisymm (connectedComponentIn_subset W a)
    intro x hx
    let B := connectedComponentIn W x
    have honto : f '' B = Ω := proper_holomorphic_preimage_component_surjective
      U V hm hf hp ho Ω hΩ hΩconn hΩc hΩV hx
    obtain ⟨y, hyB, hyw₀⟩ := honto.symm ▸ hw₀
    have hyU : y ∈ (U : Set ℂ) := (connectedComponentIn_subset W x hyB).1
    have hyK : y ∈ K := hFibre ⟨hyU, hyw₀⟩
    have hyA : y ∈ A := hKA hyK
    have hpre : IsPreconnected (A ∪ B) :=
      IsPreconnected.union y hyA hyB
        isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
    have hsub : A ∪ B ⊆ W :=
      union_subset (connectedComponentIn_subset W a) (connectedComponentIn_subset W x)
    have hwhole := hpre.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn haW)) hsub
    exact hwhole (Or.inr (mem_connectedComponentIn hx))
  refine ⟨hEq, ?_⟩
  change IsConnected W
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr haW

end MCWDClassification
