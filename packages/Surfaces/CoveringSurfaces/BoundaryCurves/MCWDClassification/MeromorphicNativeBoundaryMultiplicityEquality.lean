module
public import MCWDClassification.MeromorphicNativeBoundaryMultiplicityLower
public import MCWDClassification.MeromorphicNetworkPieceTraceData
public import MCWDClassification.BoundaryFibreAnalyticMultiplicityUpper
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Nearby INWARD analytic valence equals the full original boundary fibre.
Both inequalities are DERIVED: actual inward inverse branches and compact
noncritical fibre upper bounds. Original endpoint images are the only
source-cut exception here; no side-count or trace equality is assumed. -/
theorem forwardComponent_native_boundary_multiplicity_eq
    {ι : Type*} (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (hA : IsClosed (⋃ j,A j)) (i : ι)
    (havoid : Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n))) :
    let U := (f.forwardComponent z n : Set ℂ)
    let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
    let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
    ∀ x ∈ C \ K,
      let D := connectedComponentIn (C \ K) x
      let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
      ∀ y ∈ A i,y ∉ f.representative '' (K ∩ frontier C) →
      ∀ (e : ℂ ≃ₜ ℂ) (W : Set ℂ),e y = 0 → IsOpen W → y ∈ W →
        (∀ w ∈ W,w ∈ Δ ↔ 0 < (e w).im) →
      ∀ᶠ w in 𝓝 y,w ∈ Δ → MCWDClassification.fibreMultiplicity f.representative D w =
        (closure D ∩ f.representative ⁻¹' {y}).encard := by
  classical
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
  intro y hy hyE e W he0 hW hyW hside
  obtain ⟨DO,VO,hDO,hVO,_hDc,_hVc,hDk,hDreg,hDU,hm⟩ :=
    f.forwardComponent_network_piece_compact_regular_trace_data hn hz n hΩ hΩk hΩV a R
      (⋃ j,A j) hA x hx
  have hnot : y ∉ f.representative '' (DO : Set ℂ) := by
    rintro ⟨p,hp,hpy⟩
    have hpV := hm hp
    rw [hVO] at hpV
    exact (connectedComponentIn_subset _ _ hpV).2 (mem_iUnion.mpr ⟨i,hpy ▸ hy⟩)
  have hd : ∀ p ∈ closure (DO : Set ℂ),f.representative p = y → deriv f.representative p ≠ 0 := by
    intro p hp hpy hzder
    exact disjoint_left.mp havoid hy ⟨p,⟨hDU hp,hzder⟩,hpy⟩
  have hupper := f.compact_regular_source_eventual_multiplicity_le_boundary_fibre hn DO hDk hDreg y hnot hd
  have hlower := f.forwardComponent_native_boundary_multiplicity_lower hn hz n hΩ hΩk hΩV a R A i havoid
    x hx y hy hyE e W he0 hW hyW hside
  filter_upwards [hupper,hlower] with w hwu hwl
  intro hwΔ
  apply le_antisymm
  · calc
      MCWDClassification.fibreMultiplicity f.representative D w =
          MCWDClassification.fibreMultiplicity f.representative DO w := by rw [hDO]
      _ ≤ (frontier (DO : Set ℂ) ∩ f.representative ⁻¹' {y}).encard := hwu
      _ ≤ (closure (DO : Set ℂ) ∩ f.representative ⁻¹' {y}).encard :=
        encard_mono (inter_subset_inter_left _ frontier_subset_closure)
      _ = _ := by rw [hDO]
  · exact hwl hwΔ
end WanderingDynamics.PlaneMeromorphicMap
