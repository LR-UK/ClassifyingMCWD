module
public import MCWDClassification.TopologicalFiniteStarLocalOpenArcs
public import MCWDClassification.NoncriticalAnalyticBoundaryImages
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Transport an ACTUAL source half-patch through its retained conformal
map chart. All source arcs are first shortened inside the chart AND their
analytic extensions. A smaller open source window is still covered, so the
physical image cover is derived, not substituted by extending curves. -/
theorem conformal_source_half_patch_transport
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} (K : Set ℂ) (p : ℂ)
    (q : OpenPartialHomeomorph ℂ ℂ) (hpq : p ∈ q.source)
    (hqf : (q : ℂ → ℂ) = f)
    (hq : AnalyticOnNhd ℂ q q.source) (hqi : AnalyticOnNhd ℂ q.symm q.target)
    (γ : ι → ℝ → ℂ) (A : ι → Set ℂ)
    (hγ : ∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
      γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K)
    (hA : ∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p)
    (hextend : ∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i)
    (hgerm : ∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1) :
    ∃ (a : ι → ℝ) (β : ι → ℝ → ℂ) (M : Set ℂ),
      (∀ i,0 < a i ∧ a i < 1 ∧ ∀ t,β i t = f (γ i (a i*t))) ∧
      (∀ i,ContinuousOn (β i) (Icc 0 1) ∧ InjOn (β i) (Icc 0 1) ∧
        β i 0 = f p ∧ β i '' Icc 0 1 ⊆ f '' (K ∩ q.source) ∧
        β i '' Icc 0 1 ⊆ f '' (A i ∩ q.source)) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (f '' (A i ∩ q.source)) (f p)) ∧
      IsOpen M ∧ p ∈ M ∧ M ⊆ q.source ∧
      f '' (K ∩ M) ⊆ ⋃ i,β i '' Icc 0 1 := by
  classical
  have hnear : ∀ᶠ z in 𝓝 p,(z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1) ∧
      ∀ i,z ∈ γ i '' Icc 0 1 → z ∈ A i :=
    hgerm.and (Filter.eventually_all.mpr hextend)
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp hnear
  let N := O ∩ q.source
  have hN : IsOpen N := hOo.inter q.open_source
  have hpN : p ∈ N := ⟨hpO,hpq⟩
  have hcover : K ∩ N ⊆ ⋃ i,γ i '' Icc 0 1 := fun z hz => (hO hz.2.1).1.mp hz.1
  obtain ⟨a,M,ha,hM,hpM,hMN,hcoverM⟩ := finite_embedded_star_initial_windows K γ p
    (fun i => (hγ i).1) (fun i => (hγ i).2.1) (fun i => (hγ i).2.2.1) N hN hpN hcover
  let α : ι → ℝ → ℂ := fun i t => γ i (0+(a i-0)*t)
  have hparam (i : ι) := embedded_interval_unit_parameterisation (γ i) 0 (a i) (ha i).1
    ((hγ i).1.mono (Icc_subset_Icc le_rfl (ha i).2.1.le))
    ((hγ i).2.1.mono (Icc_subset_Icc le_rfl (ha i).2.1.le))
  have hclosed (i : ι) : α i '' Icc 0 1 = γ i '' Icc 0 (a i) := (hparam i).2.2.2.2.1
  have hα (i : ι) {t : ℝ} (ht : t ∈ Icc 0 1) : α i t ∈ K ∩ N ∩ A i := by
    have hshort : α i t ∈ γ i '' Icc 0 (a i) := hclosed i ▸ mem_image_of_mem (α i) ht
    have hfull : α i t ∈ γ i '' Icc 0 1 := image_mono (Icc_subset_Icc le_rfl (ha i).2.1.le) hshort
    have hn := (ha i).2.2 hshort
    exact ⟨⟨(hγ i).2.2.2 hfull,hn⟩,(hO hn.1).2 i hfull⟩
  let β := fun i t => f (α i t)
  have hβ (i : ι) : ContinuousOn (β i) (Icc 0 1) ∧ InjOn (β i) (Icc 0 1) ∧
      β i 0 = f p ∧ β i '' Icc 0 1 ⊆ f '' (K ∩ q.source) ∧
      β i '' Icc 0 1 ⊆ f '' (A i ∩ q.source) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · have hh := q.continuousOn.comp (hparam i).1 (fun t ht => (hα i ht).1.2.2)
      simpa only [hqf,β,α,Function.comp_def] using hh
    · intro t ht u hu heq
      apply (hparam i).2.1 ht hu
      apply q.injOn (hα i ht).1.2.2 (hα i hu).1.2.2
      simpa only [hqf] using heq
    · simp only [β,α,mul_zero,add_zero,(hγ i).2.2.1]
    · rintro y ⟨t,ht,rfl⟩
      exact ⟨α i t,⟨(hα i ht).1.1,(hα i ht).1.2.2⟩,rfl⟩
    · rintro y ⟨t,ht,rfl⟩
      exact ⟨α i t,⟨(hα i ht).2,(hα i ht).1.2.2⟩,rfl⟩
  refine ⟨a,β,(M),?_,hβ,?_,hM,hpM,(fun z hz => (hMN hz).2),?_⟩
  · intro i
    exact ⟨(ha i).1,(ha i).2.1,fun t => by simp only [β,α,sub_zero,zero_add]⟩
  · intro i
    simpa only [hqf] using hasRegularAnalyticArcAt_image_conformal_chart q hpq hq hqi (hA i)
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcoverM hz)
    have hzi : z ∈ α i '' Icc 0 1 := by rwa [hclosed i]
    obtain ⟨t,ht,rfl⟩ := hzi
    exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
end MCWDClassification
