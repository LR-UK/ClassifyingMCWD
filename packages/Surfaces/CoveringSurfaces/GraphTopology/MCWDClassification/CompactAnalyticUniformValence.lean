module
public import MCWDClassification.HolomorphicLocalPower
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace MCWDClassification

/-- The existing power-coordinate theorem gives one finite valence bound for
ALL target values on an actual open neighborhood, including at critical points. -/
theorem exists_open_uniform_fibre_encard_bound
    (f : ℂ → ℂ) {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hnc : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ (O : Set ℂ) (N : ℕ), IsOpen O ∧ a ∈ O ∧
      ∀ y : ℂ, (O ∩ f ⁻¹' {y}).encard ≤ (N : ℕ∞) := by
  classical
  obtain ⟨n,e,hn,ha,he0,hpow⟩ := exists_local_power_coordinate f a hf (by
    rintro ⟨c,hc⟩
    exact hnc (hc.mono (fun z hz => hz.trans hc.eq_of_nhds.symm)))
  refine ⟨e.source,n,e.open_source,ha,fun y => ?_⟩
  let R := Polynomial.nthRootsFinset n (y - f a)
  have hmap : MapsTo e (e.source ∩ f ⁻¹' {y}) (R : Set ℂ) := by
    intro z hz
    apply (Polynomial.mem_nthRootsFinset hn (y - f a)).mpr
    have h := hpow z hz.1
    have hy : f z = y := hz.2
    rw [hy] at h
    linear_combination -h
  have hcard : R.card ≤ n := by
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (y - f a))
  calc
    (e.source ∩ f ⁻¹' {y}).encard ≤ (R : Set ℂ).encard :=
      Set.encard_le_encard_of_injOn hmap (e.injOn.mono inter_subset_left)
    _ = (R.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard R
    _ ≤ (n : ℕ∞) := by exact_mod_cast hcard

/-- Compactness upgrades local finite power degree to a single uniform bound
on ordinary fibres over all target values. The compact source need not be a
domain, and the map is not assumed proper on any surrounding domain. -/
theorem exists_uniform_fibre_encard_bound_on_compact
    (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hf : AnalyticOnNhd ℂ f K)
    (hnc : ∀ a ∈ K, ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ N : ℕ, ∀ y : ℂ, (K ∩ f ⁻¹' {y}).encard ≤ (N : ℕ∞) := by
  classical
  choose O N hO ha hbound using fun a : K =>
    exists_open_uniform_fibre_encard_bound f (hf a a.property) (hnc a a.property)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O hO (by
    intro a haK
    exact mem_iUnion.mpr ⟨⟨a,haK⟩,ha ⟨a,haK⟩⟩)
  refine ⟨∑ a ∈ s, N a,fun y => ?_⟩
  have hsub : K ∩ f ⁻¹' {y} ⊆ ⋃ a ∈ s, O a ∩ f ⁻¹' {y} := by
    intro z hz
    obtain ⟨a,haS,hza⟩ := mem_iUnion₂.mp (hs hz.1)
    exact mem_iUnion₂.mpr ⟨a,haS,hza,hz.2⟩
  calc
    (K ∩ f ⁻¹' {y}).encard ≤ (⋃ a ∈ s, O a ∩ f ⁻¹' {y}).encard := encard_mono hsub
    _ ≤ ∑ a ∈ s, (O a ∩ f ⁻¹' {y}).encard := s.set_encard_biUnion_le _
    _ ≤ ∑ a ∈ s, (N a : ℕ∞) := Finset.sum_le_sum (fun a _ => hbound a y)
    _ = ((∑ a ∈ s, N a : ℕ) : ℕ∞) := by simp

end MCWDClassification
