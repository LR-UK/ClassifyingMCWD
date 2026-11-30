module
public import MCWDClassification.MeromorphicNativeOneSidedInverse
public import MCWDClassification.FiniteBoundaryInverseSectionLower
public import MCWDClassification.MeromorphicCompactUniformValence
public import MCWDClassification.FiniteRamificationDefects
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace WanderingDynamics.PlaneMeromorphicMap
/-- Actual one-sided LOWER analytic valence at every regular original cut
value off the original endpoint image. All boundary preimages lie in C;
constructed inward inverse branches remain in SAME D and stay distinct.
No lower fibre/trace bound or exact edge-image correspondence is assumed. -/
theorem forwardComponent_native_boundary_multiplicity_lower
    {ι : Type*} (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1)) (a : ℂ) (R : ℝ)
    (A : ι → Set ℂ) (i : ι)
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
      ∀ᶠ w in 𝓝 y,w ∈ Δ → (closure D ∩ f.representative ⁻¹' {y}).encard ≤
        MCWDClassification.fibreMultiplicity f.representative D w := by
  classical
  dsimp only
  intro x hx
  let U := (f.forwardComponent z n : Set ℂ)
  let C := connectedComponentIn ((U ∩ f.representative ⁻¹' Ω) ∩ ball 0 R) a
  let K := closure C ∩ f.representative ⁻¹' (⋃ j,A j)
  let D := connectedComponentIn (C \ K) x
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) (f.representative x)
  intro y hy hyE e W he0 hW hyW hside
  have hC : IsOpen C := ((f.forwardComponent_target_preimage_isOpen hz n hΩ).inter isOpen_ball).connectedComponentIn
  obtain ⟨hCk,hCreg,_harea⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hDC : D ⊆ C := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hDk : IsCompact (closure D) := hCk.of_isClosed_subset isClosed_closure (closure_mono hDC)
  have hDreg : closure D ⊆ f.regularSet := (closure_mono hDC).trans hCreg
  obtain ⟨N,hN⟩ := f.exists_uniform_valence_compact_regular hn hDk hDreg
  let B := closure D ∩ f.representative ⁻¹' {y}
  have hB : B.Finite := (hN y).1
  let := hB.fintype
  have hvy (v : B) : f.representative v = y := v.property.2
  have hBC (v : B) : (v : ℂ) ∈ C := by
    have hvCcl : (v : ℂ) ∈ closure C := closure_mono hDC v.property.1
    have hvK : (v : ℂ) ∈ K := ⟨hvCcl,mem_iUnion.mpr ⟨i,v.property.2 ▸ hy⟩⟩
    by_contra hvC
    have hvfront : (v : ℂ) ∈ frontier C := by rw [hC.frontier_eq];exact ⟨hvCcl,hvC⟩
    exact hyE ⟨v,⟨hvK,hvfront⟩,v.property.2⟩
  have hbranches (v : B) := f.forwardComponent_native_piece_one_sided_boundary_inverse hn hz n
    hΩ hΩk hΩV a R A i havoid x hx v ⟨hBC v,v.property.1⟩ (v.property.2.symm ▸ hy)
    e W (by rw [hvy v];exact he0) hW (v.property.2.symm ▸ hyW) hside
  choose q O hpq hq hqa hqi hO hyO hOT hInv using hbranches
  have hbase (v : B) : (q v).symm y = (v : ℂ) := by
    have hh := (q v).left_inv (hpq v)
    rw [hq v,hvy v] at hh
    exact hh
  have hyO' (v : B) : y ∈ O v := by rw [←hvy v];exact hyO v
  have hcont (v : B) : ContinuousAt ((q v).symm : ℂ → ℂ) y :=
    (q v).symm.continuousAt (hOT v (hyO' v))
  have hsection (v : B) : ∀ᶠ w in 𝓝 y,w ∈ Δ → (q v).symm w ∈ D ∧ f.representative ((q v).symm w) = w := by
    filter_upwards [(hO v).mem_nhds (hyO' v)] with w hw
    intro hwΔ
    exact hInv v w ⟨hw,hwΔ⟩
  have hlower := MCWDClassification.finite_local_sections_eventual_fibre_encard_lower
    (fun v : B => (v : ℂ)) Subtype.val_injective (fun v : B => ((q v).symm : ℂ → ℂ)) hbase hcont hsection
  have hcard : B.encard = (Fintype.card B : ℕ∞) := by
    change ENat.card B = (Fintype.card B : ℕ∞)
    exact ENat.card_eq_coe_fintype_card
  have hfD : AnalyticOnNhd ℂ f.representative D :=
    f.analyticOnNhd_regularSet.mono (subset_closure.trans hDreg)
  have hfinite (w : ℂ) : (D ∩ f.representative ⁻¹' {w}).Finite :=
    ((hN w).1).subset (inter_subset_inter_left _ subset_closure)
  filter_upwards [hlower] with w hw
  intro hwΔ
  change B.encard ≤ _
  rw [hcard]
  calc
    (Fintype.card B : ℕ∞) ≤ (D ∩ f.representative ⁻¹' {w}).encard := hw hwΔ
    _ ≤ MCWDClassification.fibreMultiplicity f.representative D w := by
      rw [MCWDClassification.fibreMultiplicity_eq_encard_add_ramification hfD (hfinite w)]
      exact le_add_of_nonneg_right bot_le
end WanderingDynamics.PlaneMeromorphicMap
