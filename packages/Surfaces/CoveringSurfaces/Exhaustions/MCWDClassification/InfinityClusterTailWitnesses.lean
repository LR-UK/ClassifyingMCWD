module
public import MCWDClassification.MeromorphicNonproperInfinityCluster

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology OnePoint
namespace MCWDClassification

/-- An actual finite cluster value at infinity is approached outside every
compact source set. This is the tail-localisation step in the classical
single-exception-point argument; no openness of the cluster set is claimed. -/
theorem exists_cluster_witness_outside_compact
    (U : Set ℂ) (g : ℂ → ℂ) (H : OnePoint ℂ → OnePoint ℂ)
    (hH : ∀ x ∈ U, H (x : OnePoint ℂ) = (g x : OnePoint ℂ))
    {b : ℂ} (hb : (b : OnePoint ℂ) ∈ TauCeti.clusterSetOn H
      (((↑) : ℂ → OnePoint ℂ) '' U) ∞)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ U, x ∉ K ∧ g x ∈ ball b ε := by
  have htarget : (((↑) : ℂ → OnePoint ℂ) '' ball b ε) ∈ 𝓝 (b : OnePoint ℂ) :=
    (OnePoint.isOpen_image_coe.mpr isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hε))
  have hfreq := TauCeti.mem_clusterSetOn_iff_frequently.mp hb _ htarget
  have hclosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' K) :=
    (hK.image OnePoint.continuous_coe).isClosed
  have htail : ∀ᶠ q in 𝓝[(((↑) : ℂ → OnePoint ℂ) '' U)] (∞ : OnePoint ℂ),
      q ∈ ((↑) : ℂ → OnePoint ℂ) '' U ∧ q ∉ ((↑) : ℂ → OnePoint ℂ) '' K := by
    have hs : ∀ᶠ q in 𝓝[(((↑) : ℂ → OnePoint ℂ) '' U)] (∞ : OnePoint ℂ),
        q ∈ ((↑) : ℂ → OnePoint ℂ) '' U := self_mem_nhdsWithin
    exact hs.and
      (mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds
        OnePoint.infty_notMem_image_coe))
  obtain ⟨q, hq, hqU, hqK⟩ := (hfreq.and_eventually htail).exists
  obtain ⟨x, hx, rfl⟩ := hqU
  refine ⟨x, hx, fun hxK => hqK (mem_image_of_mem _ hxK), ?_⟩
  rw [hH x hx] at hq
  exact OnePoint.coe_injective.mem_set_image.mp hq

end MCWDClassification

namespace WanderingDynamics.PlaneMeromorphicMap
open MCWDClassification

/-- Nonproperness supplies actual target-interior tail witnesses at all
scales, using the proved infinity cluster theorem and actual representative. -/
theorem nonproper_forwardComponent_tail_witnesses
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c, ∀ w, f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    (hnp : ¬ IsProperMap (f.forwardComponentMap hn hz n)) :
    ∃ b ∈ (f.forwardComponent z (n+1) : Set ℂ),
      ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
        ∃ x ∈ (f.forwardComponent z n : Set ℂ), x ∉ K ∧
          f.representative x ∈ ball b ε := by
  obtain ⟨_, b, hb, hcl⟩ := f.nonproper_forwardComponent_infinity_cluster hn hz n hnp
  refine ⟨b, hb, fun K hK ε hε => ?_⟩
  apply exists_cluster_witness_outside_compact _ _ _ ?_ hcl hK hε
  intro x hx
  exact FunctionTheory.meromorphicSphereValue_of_analytic
    (f.fatouSet_subset_validOrbitSet
      (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hx) 0)

end WanderingDynamics.PlaneMeromorphicMap
