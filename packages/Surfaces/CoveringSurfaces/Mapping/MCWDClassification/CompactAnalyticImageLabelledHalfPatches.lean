module
public import MCWDClassification.ConformalSourceHalfPatchTransport
public import MCWDClassification.CompactNoncriticalAnalyticFibreCharts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- Compact noncritical analytic images inherit actual finite half-patches.
The dependent index RETAINS every original central source-fibre point and
its local half-arc label. Compact residual exclusion derives the WHOLE
physical image germ; no target star or image cover is supplied. -/
theorem compact_analytic_image_labelled_half_patches
    {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K) (hd : ∀ p ∈ K,deriv f p ≠ 0)
    (hlocal : ∀ p ∈ K,∃ (m : ℕ) (γ : Fin m → ℝ → ℂ) (A : Fin m → Set ℂ),
      (∀ i,ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧
        γ i 0 = p ∧ γ i '' Icc 0 1 ⊆ K) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (A i) p) ∧
      (∀ i,∀ᶠ z in 𝓝 p,z ∈ γ i '' Icc 0 1 → z ∈ A i) ∧
      (∀ᶠ z in 𝓝 p,z ∈ K ↔ z ∈ ⋃ i,γ i '' Icc 0 1)) (y : ℂ) :
    let B := K ∩ f ⁻¹' {y}
    ∃ _hB : B.Finite,∃ (q : B → OpenPartialHomeomorph ℂ ℂ) (m : B → ℕ)
      (δ : (Σ p : B,Fin (m p)) → ℝ → ℂ) (G : (Σ p : B,Fin (m p)) → Set ℂ),
      (∀ p : B,p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target) ∧
      (∀ i,ContinuousOn (δ i) (Icc 0 1) ∧ InjOn (δ i) (Icc 0 1) ∧
        δ i 0 = y ∧ δ i '' Icc 0 1 ⊆ f '' (K ∩ (q i.1).source)) ∧
      (∀ i,FunctionTheory.HasRegularAnalyticArcAt (G i) y) ∧
      (∀ i,δ i '' Icc 0 1 ⊆ G i) ∧
      (∀ᶠ z in 𝓝 y,z ∈ f '' K ↔ z ∈ ⋃ i,δ i '' Icc 0 1) := by
  classical
  let B := K ∩ f ⁻¹' {y}
  obtain ⟨hB,q,hq,_⟩ := compact_noncritical_analytic_image_finite_branches hK hf hd y
  let : Fintype B := hB.fintype
  choose m γ A hγ hA hextend hgerm using (fun p : B => hlocal p.val p.property.1)
  have htransport (p : B) := conformal_source_half_patch_transport K p.val (q p) (hq p).1
    (hq p).2.2.1 (hq p).2.2.2.1 (hq p).2.2.2.2
    (γ p) (A p) (hγ p) (hA p) (hextend p) (hgerm p)
  choose a β M ha hβ hreg hMo hpM hMq hcover using htransport
  let J := Σ p : B,Fin (m p)
  let δ : J → ℝ → ℂ := fun i => β i.1 i.2
  let G : J → Set ℂ := fun i => f '' (A i.1 i.2 ∩ (q i.1).source)
  have hphysical : ∀ᶠ z in 𝓝 y,z ∈ f '' K ↔ z ∈ ⋃ p : B,f '' (K ∩ M p) := by
    apply compact_image_eventually_eq_union_local_images hK hf.continuousOn M hMo
    intro p hp
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hpM ⟨p,hp⟩⟩
  refine ⟨hB,q,m,δ,G,?_,?_,?_,?_,?_⟩
  · intro p
    exact ⟨(hq p).1,(hq p).2.2.1,(hq p).2.2.2.1,(hq p).2.2.2.2⟩
  · intro i
    have hh := hβ i.1 i.2
    refine ⟨hh.1,hh.2.1,?_,hh.2.2.2.1⟩
    exact hh.2.2.1.trans i.1.property.2
  · intro i
    simpa only [show f i.1.val = y from i.1.property.2] using hreg i.1 i.2
  · intro i
    exact (hβ i.1 i.2).2.2.2.2
  · filter_upwards [hphysical] with z hz
    constructor
    · intro hzf
      obtain ⟨p,hp⟩ := mem_iUnion.mp (hz.mp hzf)
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover p hp)
      exact mem_iUnion.mpr ⟨⟨p,i⟩,hi⟩
    · intro hδ
      obtain ⟨i,hi⟩ := mem_iUnion.mp hδ
      exact image_mono inter_subset_left ((hβ i.1 i.2).2.2.2.1 hi)
end MCWDClassification
