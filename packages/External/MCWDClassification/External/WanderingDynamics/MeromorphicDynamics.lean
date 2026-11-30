module
public import FunctionTheory.Meromorphic.Sphere
public import ComplexDynamics.Trapping
public import ComplexDynamics.Iteration

@[expose] public section

open Set Filter Function Metric
open scoped Topology OnePoint

namespace WanderingDynamics

set_option autoImplicit false

/-- A meromorphic plane map uses Mathlib's normal representative. Its complex
value at a pole is internal only; its sphere value there is infinity. -/
structure PlaneMeromorphicMap where
  representative : ℂ → ℂ
  normal : MeromorphicNFOn representative univ

namespace PlaneMeromorphicMap

/-- The actual finite-valued domain of a meromorphic map. -/
def regularSet (f : PlaneMeromorphicMap) : Set ℂ :=
  {z | AnalyticAt ℂ f.representative z}

/-- Every input along an infinite orbit must be regular. In particular,
neither poles nor their finite preimages are allowed to continue as orbits. -/
def validOrbitSet (f : PlaneMeromorphicMap) : Set ℂ :=
  {z | ∀ n : ℕ, (f.representative^[n]) z ∈ f.regularSet}

def escapingSet (f : PlaneMeromorphicMap) : Set ℂ :=
  f.validOrbitSet ∩ ComplexDynamics.escapingSet f.representative

/-- Local normality on a neighbourhood all of whose forward iterates exist.
This is independent of the representative's internal finite values at poles. -/
def fatouSet (f : PlaneMeromorphicMap) : Set ℂ :=
  {z | ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ f.validOrbitSet ∧
    ComplexDynamics.IsNormalSequenceOn (ComplexDynamics.sphericalIterate f.representative) U}

def juliaSet (f : PlaneMeromorphicMap) : Set ℂ := f.fatouSetᶜ

theorem isOpen_regularSet (f : PlaneMeromorphicMap) : IsOpen f.regularSet :=
  isOpen_analyticAt ℂ f.representative

theorem analyticOnNhd_regularSet (f : PlaneMeromorphicMap) :
    AnalyticOnNhd ℂ f.representative f.regularSet := fun _ hz => hz

theorem isOpen_fatouSet (f : PlaneMeromorphicMap) : IsOpen f.fatouSet := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨U, hU, hz, hvalid, hnormal⟩
  exact Filter.mem_of_superset (hU.mem_nhds hz)
    (fun w hw => ⟨U, hU, hw, hvalid, hnormal⟩)

theorem continuousOn_iterate_of_valid
    (f : PlaneMeromorphicMap) {U : Set ℂ} (hU : U ⊆ f.validOrbitSet) (n : ℕ) :
    ContinuousOn (f.representative^[n]) U := by
  apply ComplexDynamics.continuousOn_iterate_of_mapsTo f.representative f.regularSet U
    f.analyticOnNhd_regularSet.continuousOn n
  intro k _ z hz
  exact hU hz k

/-- The trapping accumulation criterion only needs continuity of valid
iterates on a Fatou neighbourhood. It therefore applies to meromorphic
maps without pretending they are continuous as plane-valued functions. -/
theorem mem_juliaSet_of_escape_of_closure_trappedSet
    (f : PlaneMeromorphicMap) {B : Set ℂ} (hB : IsCompact B) {z : ℂ}
    (hz : z ∈ f.escapingSet)
    (hacc : z ∈ closure (f.validOrbitSet ∩ ComplexDynamics.trappedSet f.representative B)) :
    z ∈ f.juliaSet := by
  rintro ⟨U, hU, hzU, hvalid, hnormal⟩
  obtain ⟨ψ, hψ, g, hg⟩ := hnormal id strictMono_id
  have hgc : Continuous g := hg.continuous
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n =>
      OnePoint.continuous_coe.comp
        (continuousOn_iff_continuous_domRestrict.mp (f.continuousOn_iterate_of_valid hvalid (ψ n)))))
  let S : Set ComplexDynamics.RiemannSphere :=
    (fun w : ℂ => (w : ComplexDynamics.RiemannSphere)) '' B
  have hS : IsClosed S := (hB.image OnePoint.continuous_coe).isClosed
  have hpoint : ∀ w : U,
      Tendsto (fun n => ComplexDynamics.sphericalIterate f.representative (ψ n) w)
        atTop (𝓝 (g w)) :=
    fun w => hg.tendstoLocallyUniformlyOn.tendsto_at (mem_univ w)
  have hsub : ((↑) : U → ℂ) ⁻¹'
      (f.validOrbitSet ∩ ComplexDynamics.trappedSet f.representative B) ⊆ g ⁻¹' S := by
    intro w hw
    apply hS.mem_of_tendsto (hpoint w)
    exact (hψ.tendsto_atTop.eventually hw.2).mono
      (fun n hn => ⟨(f.representative^[ψ n]) w, hn, rfl⟩)
  have hcl : (⟨z, hzU⟩ : U) ∈ closure (((↑) : U → ℂ) ⁻¹'
      (f.validOrbitSet ∩ ComplexDynamics.trappedSet f.representative B)) :=
    hU.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage hacc
  have hmem : g ⟨z, hzU⟩ ∈ S := closure_minimal hsub (hS.preimage hgc) hcl
  have heq : g ⟨z, hzU⟩ = (∞ : ComplexDynamics.RiemannSphere) :=
    tendsto_nhds_unique (hpoint ⟨z, hzU⟩)
      ((ComplexDynamics.tendsto_sphericalIterate_of_mem_escapingSet hz.2).comp hψ.tendsto_atTop)
  rw [heq] at hmem
  exact OnePoint.infty_notMem_image_coe hmem

end PlaneMeromorphicMap
end WanderingDynamics
