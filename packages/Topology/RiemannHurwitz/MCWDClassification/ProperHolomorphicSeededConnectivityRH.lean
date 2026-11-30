module
public import MCWDClassification.ProperHolomorphicFullFibreSeed
public import MCWDClassification.ProperHolomorphicCompactRH
public import MCWDClassification.ProperHolomorphicSelectedBoundaryCount
public import MCWDClassification.JordanDomainConnectivityEuler
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The compact connectivity form of Bolsch's seeded proper-map argument.
The full-fibre seed proves connectedness and preserves the ORIGINAL map's
analytic degree. Both sphere connectivities are finite; the ramification
correction is actual and satisfies the uniform bound2d-2. No connectivity
or RH identity is assumed for the source. -/
theorem proper_holomorphic_seeded_compact_connectivity_RH
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) [PreconnectedSpace V]
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hB : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hBD : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ b, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0)
    (K : Set ℂ) (hK : IsConnected K) (hKW : K ⊆ (U : Set ℂ) ∩ f ⁻¹' Ω)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (hFibre : (U : Set ℂ) ∩ f ⁻¹' {w₀} ⊆ K)
    {a : ℂ} (ha : a ∈ K) :
    let W := (U : Set ℂ) ∩ f ⁻¹' Ω
    ∃ d r : ℕ, 0 < d ∧ (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      sphereConnectivity W < ⊤ ∧ sphereConnectivity Ω < ⊤ ∧
      totalRamification f (closure W) = (r : ℕ∞) ∧
      ((sphereConnectivity W).toNat : ℤ) - 2 =
        (d : ℤ) * (((sphereConnectivity Ω).toNat : ℤ) - 2) + (r : ℤ) ∧
      r ≤ 2 * d - 2 := by
  classical
  let W := (U : Set ℂ) ∩ f ⁻¹' Ω
  have haW : a ∈ W := hKW ha
  let : Nonempty U := ⟨⟨a, haW.1⟩⟩
  obtain ⟨hAeq, hWconn⟩ := proper_holomorphic_full_fibre_seed_component
    U V hm hf hp ho Ω hΩ hΩconn hΩc hΩV K hK hKW hw₀ hFibre ha
  obtain ⟨hWo, _, hWk, _, _, _, _, _, t, c, _, hct, hTJ, hTD, _, hWfront, _⟩ :=
    proper_holomorphic_selected_component_jordan_boundary U V hm hf hp ho
      Ω hΩ hΩc hΩV b hB hBD hΩfront hreg haW
  rw [hAeq] at hWo hWk hWfront
  have hCJ : ∀ C ∈ c, TauCeti.IsJordanCurve C := fun C hCc => hTJ C (hct hCc)
  have hCD : ∀ C ∈ c, ∀ D ∈ c, C ≠ D → Disjoint C D :=
    fun C hCc D hDc hne => hTD C (hct hCc) D (hct hDc) hne
  obtain ⟨_, hχW⟩ := jordan_closure_euler_eq_two_sub_boundary_card ℚ
    hWo hWconn hWk c hCJ hCD hWfront
  obtain ⟨_, hχΩ⟩ := jordan_closure_euler_eq_two_sub_boundary_card ℚ
    hΩ hΩconn hΩc b hB hBD hΩfront
  have hcW := sphereConnectivity_jordan_domain_eq_boundary_card hWo hWconn hWk c hCJ hCD hWfront
  have hcΩ := sphereConnectivity_jordan_domain_eq_boundary_card hΩ hΩconn hΩc b hB hBD hΩfront
  obtain ⟨d, r, hd, hdegree, _, _, hr, hχ⟩ := proper_holomorphic_compact_riemann_hurwitz
    ℚ U V hm hf hp ho Ω hΩ hΩconn hΩc hΩV b hB hBD hΩfront hreg
  have hcl : closure W = (U : Set ℂ) ∩ f ⁻¹' closure Ω :=
    proper_open_plane_preimage_closure U V hm hp ho Ω hΩc hΩV
  rw [← hcl] at hr hχ
  rw [hχW, hχΩ] at hχ
  have hρ : (c.card : ℤ) - 2 = (d : ℤ) * ((b.card : ℤ) - 2) + (r : ℤ) := by
    linear_combination -hχ
  obtain ⟨d₂, _, hdegree₂, hbound⟩ := proper_holomorphic_selected_boundary_component_bound
    U V hm hf hp ho Ω hΩ hΩc hΩV b hB hBD hΩfront hreg haW
  let v : V := ⟨w₀, hΩV (subset_closure hw₀)⟩
  have hdd : d = d₂ := by
    have heq : (d : ℕ∞) = (d₂ : ℕ∞) := (hdegree v).symm.trans (hdegree₂ v)
    exact_mod_cast heq
  rw [← hdd, hAeq] at hbound
  have hFrontCount : ENat.card (ConnectedComponents ↥(frontier W)) = (c.card : ℕ∞) :=
    (connectedComponents_card_eq_of_homeomorph (Homeomorph.setCongr hWfront)).trans
      (connectedComponents_card_finite_disjoint_closed_family c
        (fun C hCc => (hCJ C hCc).isClosed) (fun C hCc => (hCJ C hCc).isConnected) hCD)
  rw [hFrontCount] at hbound
  have hboundN : c.card ≤ d * b.card := by exact_mod_cast hbound
  have hboundI : (c.card : ℤ) ≤ (d : ℤ) * (b.card : ℤ) := by exact_mod_cast hboundN
  have hrInt : (r : ℤ) + 2 ≤ 2 * (d : ℤ) := by linear_combination hboundI - hρ
  have hrNat : r + 2 ≤ 2 * d := by exact_mod_cast hrInt
  refine ⟨d, r, hd, hdegree, ?_, ?_, hr, ?_, by omega⟩
  · rw [hcW]
    exact ENat.natCast_lt_top _
  · rw [hcΩ]
    exact ENat.natCast_lt_top _
  · rw [hcW, hcΩ]
    simpa only [ENat.toNat_natCast] using hρ

end MCWDClassification
