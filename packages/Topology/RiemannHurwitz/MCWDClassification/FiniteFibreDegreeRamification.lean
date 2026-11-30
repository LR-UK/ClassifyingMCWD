module
public import MCWDClassification.FiniteFibreRamificationPartition

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification

/-- Summing the actual weighted fibre degrees supplies the finite
ramification correction, including the exact count of all source discs. -/
theorem finite_fibre_degree_ramification_defect
    {f : ℂ → ℂ} {U M : Set ℂ} (s : Finset ℂ) (d : ℕ)
    (hf : AnalyticOnNhd ℂ f U)
    (hfin : ∀ y : ↥(s : Set ℂ), (U ∩ f ⁻¹' {(y : ℂ)}).Finite)
    (hdegree : ∀ y : ↥(s : Set ℂ), fibreMultiplicity f U y = (d : ℕ∞))
    (hsub : U ∩ f ⁻¹' (s : Set ℂ) ⊆ M) (hMU : M ⊆ U)
    (hzero : ∀ z ∈ M, f z ∉ (s : Set ℂ) → ramificationMultiplicity f z = 0) :
    let J := Σ y : ↥(s : Set ℂ), ↥(U ∩ f ⁻¹' {(y : ℂ)})
    ∃ r : ℕ, totalRamification f M = (r : ℕ∞) ∧
      (Nat.card J : ℤ) + (r : ℤ) = (s.card : ℤ) * (d : ℤ) := by
  classical
  let I := ↥(s : Set ℂ)
  let _ (y : I) : Fintype ↥(U ∩ f ⁻¹' {(y : ℂ)}) := (hfin y).fintype
  let J := Σ y : I, ↥(U ∩ f ⁻¹' {(y : ℂ)})
  have hdef (y : I) : (U ∩ f ⁻¹' {(y : ℂ)}).encard +
      totalRamification f (U ∩ f ⁻¹' {(y : ℂ)}) = (d : ℕ∞) := by
    rw [← fibreMultiplicity_eq_encard_add_ramification hf (hfin y)]
    exact hdegree y
  have hcard (y : I) : (U ∩ f ⁻¹' {(y : ℂ)}).encard =
      (Nat.card ↥(U ∩ f ⁻¹' {(y : ℂ)}) : ℕ∞) := by
    change ENat.card ↥(U ∩ f ⁻¹' {(y : ℂ)}) = _
    simp only [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]
  have hsum : (∑ y : I, (U ∩ f ⁻¹' {(y : ℂ)}).encard) = (Nat.card J : ℕ∞) := by
    simp_rw [hcard]
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Nat.card_sigma).symm
  have hram := totalRamification_eq_sum_fibres s hfin hsub hMU hzero
  have hext : (Nat.card J : ℕ∞) + totalRamification f M = ((s.card * d : ℕ) : ℕ∞) := by
    rw [← hsum, hram, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _y : I, (d : ℕ∞) := Finset.sum_congr rfl (fun y _ => hdef y)
      _ = _ := by simp [I, nsmul_eq_mul]
  have hR : totalRamification f M ≠ ⊤ := by
    intro h
    have hnot : ((s.card * d : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
    apply hnot
    rw [← hext, h, add_top]
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hR
  rw [← hr] at hext
  have hnat : Nat.card J + r = s.card * d := by exact_mod_cast hext
  exact ⟨r, hr.symm, by exact_mod_cast hnat⟩

end MCWDClassification
