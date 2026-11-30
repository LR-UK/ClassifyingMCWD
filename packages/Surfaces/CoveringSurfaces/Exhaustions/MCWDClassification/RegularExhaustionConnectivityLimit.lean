module
public import MCWDClassification.PlaneOpenExhaustionConnectivityBound
public import MCWDClassification.RegularComplementConnectivity
public import Mathlib.Data.ENat.SuccOrder
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace MCWDClassification
/-- The actual connectivity limit (3.18) for nested regular target domains.
The outside-ambient witnesses imply monotonicity; the open exhaustion gives
the converse supremum bound. No eventual connectivity premise is used. -/
theorem regular_open_exhaustion_connectivity_limit
    {V : Set ℂ} {Ω : ℕ → Set ℂ} (ho : ∀ k,IsOpen (Ω k))
    (hm : Monotone Ω) (hunion : (⋃ k,Ω k) = V)
    (hreg : ∀ k,∀ x ∈ sphereComplement (Ω k),∃ y ∈ sphereComplement V,
      y ∈ connectedComponentIn (sphereComplement (Ω k)) x) :
    Monotone (fun k => sphereConnectivity (Ω k)) ∧
      sphereConnectivity V = ⨆ k,sphereConnectivity (Ω k) := by
  have hsub (k : ℕ) : Ω k ⊆ V := by
    intro x hx
    exact hunion ▸ mem_iUnion.mpr ⟨k,hx⟩
  refine ⟨?_,le_antisymm (sphereConnectivity_le_iSup_of_open_exhaustion V Ω ho hm hunion) ?_⟩
  · intro k l hkl
    exact sphereConnectivity_le_of_regular_complement_witnesses (hm hkl) (hsub l) (hreg k)
  · exact iSup_le (fun k => sphereConnectivity_le_of_regular_complement_witnesses
      (hsub k) (Subset.rfl) (hreg k))

/-- Any finite lower connectivity threshold of the ambient target holds
for every sufficiently late regular stage, including the triply connected
threshold required in Bolsch's final estimate. -/
theorem regular_open_exhaustion_eventually_connectivity_ge
    {V : Set ℂ} {Ω : ℕ → Set ℂ} (ho : ∀ k,IsOpen (Ω k))
    (hm : Monotone Ω) (hunion : (⋃ k,Ω k) = V)
    (hreg : ∀ k,∀ x ∈ sphereComplement (Ω k),∃ y ∈ sphereComplement V,
      y ∈ connectedComponentIn (sphereComplement (Ω k)) x)
    (m : ℕ) (h : (m+1 : ℕ∞) ≤ sphereConnectivity V) :
    ∀ᶠ k in atTop,(m+1 : ℕ∞) ≤ sphereConnectivity (Ω k) := by
  obtain ⟨hcmono,heq⟩ := regular_open_exhaustion_connectivity_limit ho hm hunion hreg
  have hex : ∃ k,(m+1 : ℕ∞) ≤ sphereConnectivity (Ω k) := by
    by_contra hn
    push Not at hn
    have hs : (⨆ k,sphereConnectivity (Ω k)) ≤ (m : ℕ∞) :=
      iSup_le (fun k => ENat.lt_natCast_add_one_iff.mp (hn k))
    rw [← heq] at hs
    have hh : (m+1 : ℕ∞) ≤ (m : ℕ∞) := h.trans hs
    have hh' : m+1 ≤ m := by exact_mod_cast hh
    omega
  obtain ⟨K,hK⟩ := hex
  filter_upwards [eventually_ge_atTop K] with k hk
  exact hK.trans (hcmono hk)
end MCWDClassification
