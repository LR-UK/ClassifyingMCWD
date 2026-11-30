module
public import MCWDClassification.FiniteRamificationSupport
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped BigOperators
namespace MCWDClassification

/-- Monotonicity of the actual supremum of finite ramification sums. -/
theorem totalRamification_mono {f : ℂ → ℂ} {U V : Set ℂ} (hUV : U ⊆ V) :
    totalRamification f U ≤ totalRamification f V := by
  classical
  apply iSup_le
  intro s
  let e : U ↪ V := ⟨fun z => ⟨z, hUV z.property⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : V → ℂ) h)⟩
  have heq : (∑ z ∈ s, ramificationMultiplicity f z) =
      ∑ z ∈ s.map e, ramificationMultiplicity f z := by
    simp only [Finset.sum_map]
    rfl
  rw [heq]
  exact le_iSup (fun s : Finset V => ∑ z ∈ s, ramificationMultiplicity f z) (s.map e)

/-- A bound on the actual total is exactly a bound on every finite
plane-valued partial sum supported in the domain. -/
theorem totalRamification_le_iff_finset_bound {f : ℂ → ℂ} {U : Set ℂ} {B : ℕ∞} :
    totalRamification f U ≤ B ↔
      ∀ s : Finset ℂ, (s : Set ℂ) ⊆ U → ∑ z ∈ s, ramificationMultiplicity f z ≤ B := by
  classical
  constructor
  · intro h s hs
    have heq : totalRamification f (s : Set ℂ) = ∑ z ∈ s, ramificationMultiplicity f z := by
      simpa using totalRamification_eq_sum_of_finite (f := f) s.finite_toSet
    rw [← heq]
    exact (totalRamification_mono hs).trans h
  · intro h
    apply iSup_le
    intro s
    let e : U ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
    have hs : ((s.map e : Finset ℂ) : Set ℂ) ⊆ U := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
      exact x.property
    simpa [e] using h (s.map e) hs

/-- An integer bound on total ramification forces the actual nonzero
ramification support to be finite. No compactness hypothesis is needed. -/
theorem finite_ramification_support_of_total_le_nat {f : ℂ → ℂ} {U : Set ℂ} {B : ℕ}
    (hB : totalRamification f U ≤ (B : ℕ∞)) :
    {z ∈ U | ramificationMultiplicity f z ≠ 0}.Finite := by
  classical
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h (B + 1)
  have hsum := (totalRamification_le_iff_finset_bound.mp hB) s (fun z hz => (hs hz).1)
  have hones : (s.card : ℕ∞) ≤ ∑ z ∈ s, ramificationMultiplicity f z := by
    simpa using s.card_nsmul_le_sum (ramificationMultiplicity f) (1 : ℕ∞)
      (fun z hz => Order.one_le_iff_ne_zero.mpr (hs hz).2)
  have hbad : ((B + 1 : ℕ) : ℕ∞) ≤ (B : ℕ∞) := by simpa only [hcard] using hones.trans hsum
  have hbadN : B + 1 ≤ B := by exact_mod_cast hbad
  omega

/-- Bolsch's passage from uniformly bounded compact-region sums to the
global sum uses only finite-subset cofinality. The cofinal regions and their
uniform bounds must be supplied by the actual geometric construction. -/
theorem totalRamification_le_of_finset_cofinal_regions
    {ι : Type*} {f : ℂ → ℂ} {U : Set ℂ} (C : ι → Set ℂ) {B : ℕ∞}
    (hcofinal : ∀ s : Finset ℂ, (s : Set ℂ) ⊆ U → ∃ i, (s : Set ℂ) ⊆ C i)
    (hbound : ∀ i, totalRamification f (C i) ≤ B) :
    totalRamification f U ≤ B := by
  apply totalRamification_le_iff_finset_bound.mpr
  intro s hs
  obtain ⟨i, hi⟩ := hcofinal s hs
  exact (totalRamification_le_iff_finset_bound.mp (hbound i)) s hi

/-- A uniformly bounded cofinal family contains the complete finite
ramification support at some stage, so its actual total already equals
the global total there. This is the finite-support stabilization step;
existence/regularity of the geometric family is not asserted here. -/
theorem totalRamification_stabilizes_on_finset_cofinal_regions
    {ι : Type*} {f : ℂ → ℂ} {U : Set ℂ} (C : ι → Set ℂ) {B : ℕ}
    (hCU : ∀ i, C i ⊆ U)
    (hcofinal : ∀ s : Finset ℂ, (s : Set ℂ) ⊆ U → ∃ i, (s : Set ℂ) ⊆ C i)
    (hbound : ∀ i, totalRamification f (C i) ≤ (B : ℕ∞)) :
    totalRamification f U ≤ (B : ℕ∞) ∧
      {z ∈ U | ramificationMultiplicity f z ≠ 0}.Finite ∧
      ∃ i, totalRamification f (C i) = totalRamification f U := by
  classical
  have hB := totalRamification_le_of_finset_cofinal_regions C hcofinal hbound
  have hT := finite_ramification_support_of_total_le_nat hB
  let T := {z ∈ U | ramificationMultiplicity f z ≠ 0}
  have hTU : T ⊆ U := fun _ hz => hz.1
  obtain ⟨i, hi⟩ := hcofinal hT.toFinset (by simpa only [hT.coe_toFinset] using hTU)
  have hTC : T ⊆ C i := by simpa only [hT.coe_toFinset] using hi
  have hzero : ∀ z ∈ U, z ∉ T → ramificationMultiplicity f z = 0 := by
    intro z hz hn
    by_contra hne
    exact hn ⟨hz, hne⟩
  have hglobal := totalRamification_eq_sum_of_finite_support hT hTU hzero
  have hlocal := totalRamification_eq_sum_of_finite_support hT hTC
    (fun z hz hn => hzero z (hCU i hz) hn)
  exact ⟨hB, hT, i, hlocal.trans hglobal.symm⟩


/-- Along an increasing finite-subset-cofinal sequence with one uniform
integer bound, the ACTUAL total ramification equals the global total at
all sufficiently large stages. -/
theorem totalRamification_eventually_eq_on_monotone_cofinal_regions
    {f : ℂ → ℂ} {U : Set ℂ} (C : ℕ → Set ℂ) {B : ℕ}
    (hmono : Monotone C) (hCU : ∀ n, C n ⊆ U)
    (hcofinal : ∀ s : Finset ℂ, (s : Set ℂ) ⊆ U → ∃ n, (s : Set ℂ) ⊆ C n)
    (hbound : ∀ n, totalRamification f (C n) ≤ (B : ℕ∞)) :
    ∃ N, ∀ n ≥ N, totalRamification f (C n) = totalRamification f U := by
  obtain ⟨_, _, N, hN⟩ := totalRamification_stabilizes_on_finset_cofinal_regions C hCU hcofinal hbound
  refine ⟨N, fun n hn => le_antisymm (totalRamification_mono (hCU n)) ?_⟩
  rw [← hN]
  exact totalRamification_mono (hmono hn)

end MCWDClassification
