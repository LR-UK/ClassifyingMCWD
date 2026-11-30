module
public import MCWDClassification.CompactAnalyticFibreLocalConstancy
public import MCWDClassification.CompactAnalyticWeightedValence
public import MCWDClassification.PhysicalBoundaryFibreLocalConstancy
public import MCWDClassification.AnalyticAxisParallelBanks
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- The FULL weighted source count is constant on the whole positive bank
rectangle and separately on the whole negative rectangle. Its local constancy
is derived from the actual compact analytic source, not a side-count premise. -/
theorem actual_signed_bank_sheet_constancy
    {f : ℂ → ℂ} {C : Set ℂ} (hC : IsOpen C) (hK : IsCompact (closure C))
    (hf : AnalyticOnNhd ℂ f (closure C))
    (hnc : ∀ z ∈ closure C,¬ ∀ᶠ w in 𝓝 z,f w = f z)
    (e : OpenPartialHomeomorph ℂ ℂ) (d u v η : ℝ) (hη : 0 < η) (huv : u ≤ v)
    (htarget : ∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc u v,inverseAxisOffsetCoord d h t ∈ e.target)
    (hoff : ∀ h : ℝ,0 < |h| → |h| ≤ η → ∀ t ∈ Icc u v,
      inverseAxisBank e d h t ∉ f '' frontier C) :
    ∃ N : ℕ,(∀ y,fibreMultiplicity f C y ≤ (N : ℕ∞)) ∧
    ∃ m : Bool → ℕ∞,(∀ s,m s ≤ (N : ℕ∞)) ∧
      (∀ (s : Bool) (h : ℝ),0 < h → h ≤ η → ∀ t ∈ Icc u v,
        fibreMultiplicity f C (inverseAxisBank e d (if s then h else -h) t) = m s) ∧
      ∀ (s : Bool) (h : ℝ),0 < h → h ≤ η → ∀ t ∈ Icc u v,∀ j : ℕ,
        (j+1 : ℕ∞) ≤ fibreMultiplicity f C (inverseAxisBank e d (if s then h else -h) t) ↔
          (j+1 : ℕ∞) ≤ m s := by
  obtain ⟨N,hN⟩ := exists_uniform_fibreMultiplicity_bound_on_compact f hK hf hnc
  have hbound (y : ℂ) := hN C subset_closure y
  have hlocal := fibreMultiplicity_isLocallyConstant_off_compact_boundary hC hK hf hnc
  let D : Set (ℝ × ℝ) := Ioc 0 η ×ˢ Icc u v
  have hDc : IsPreconnected D := isPreconnected_Ioc.prod isPreconnected_Icc
  let F := fun (s : Bool) (z : ℝ × ℝ) => inverseAxisBank e d (if s then z.1 else -z.1) z.2
  have habs (s : Bool) {h : ℝ} (hh : h ∈ Ioc 0 η) :
      |(if s then h else -h : ℝ)| = h := by
    cases s <;> simp [abs_of_pos hh.1]
  have hF (s : Bool) : ContinuousOn (F s) D := by
    have hc : Continuous (fun z : ℝ × ℝ => inverseAxisOffsetCoord d (if s then z.1 else -z.1) z.2) := by
      cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true]
      all_goals unfold inverseAxisOffsetCoord
      all_goals fun_prop
    exact e.symm.continuousOn.comp hc.continuousOn (fun z hz =>
      htarget _ (by rw [habs s hz.1];exact hz.1.2) _ hz.2)
  have hFoff (s : Bool) : F s '' D ⊆ (f '' frontier C)ᶜ := by
    rintro y ⟨z,hz,rfl⟩
    exact hoff _ (by rw [habs s hz.1];exact hz.1.1)
      (by rw [habs s hz.1];exact hz.1.2) _ hz.2
  let m := fun s => fibreMultiplicity f C (F s (η,u))
  have hmu : (η,u) ∈ D := ⟨⟨hη,le_rfl⟩,⟨le_rfl,huv⟩⟩
  have hconst (s : Bool) {h : ℝ} (hh : h ∈ Ioc 0 η) {t : ℝ} (ht : t ∈ Icc u v) :
      fibreMultiplicity f C (F s (h,t)) = m s := by
    exact locally_constant_restriction_eq_on_preconnected hlocal (hDc.image _ (hF s))
      (hFoff s) ⟨(h,t),⟨hh,ht⟩,rfl⟩ ⟨(η,u),hmu,rfl⟩
  refine ⟨N,hbound,m,(fun s => hbound _),?_,?_⟩
  · intro s h hh hle t ht
    exact hconst s ⟨hh,hle⟩ ht
  · intro s h hh hle t ht j
    rw [hconst s ⟨hh,hle⟩ ht]
end MCWDClassification
