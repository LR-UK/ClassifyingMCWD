module
public import MCWDClassification.TwoBoundaryJordanPunctureModel
public import MCWDClassification.RegularJordanExhaustion
public import MCWDClassification.RegularSphereConnectivityCofinality
public import MCWDClassification.JordanDomainConnectivityEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- Every compact subset of a doubly connected plane domain is contained in
an actual relatively compact Jordan domain with exactly two boundary curves.
Its actual closure has the literal-inclusion punctured-disc homotopy model.
This is a compact-core conclusion, not a deck-group classification theorem. -/
theorem exists_two_boundary_jordan_core_containing_compact
    {G Q : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G)
    (hGtwo : sphereConnectivity G = 2) (hQ : IsCompact Q) (hQG : Q ⊆ G) :
    ∃ U : Set ℂ, ∃ s : Finset (Set ℂ),
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧ closure U ⊆ G ∧ Q ⊆ U ∧
      s.card = 2 ∧ (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧
      frontier U = ⋃ C ∈ s, C ∧
      ∃ P : Set ℂ, ∃ p : ℂ, IsClosedTopologicalDisc P ∧ p ∈ interior P ∧
        isHomotopyEquivInclusion (closure U) (P \ {p}) := by
  classical
  obtain ⟨U, s, hmono, hunion, hdata, _, _⟩ :=
    exists_regular_jordan_exhaustion_containing_compacts (N := ∅) hG hGc
      Set.countable_empty (fun _ => Q) (fun _ => hQ) (fun _ => hQG)
  have hcount (n : ℕ) : sphereConnectivity (U n) = ((s n).card : ℕ∞) := by
    obtain ⟨ho, hc, hk, _, _, hJ, hd, hf, _, _⟩ := hdata n
    exact sphereConnectivity_jordan_domain_eq_boundary_card ho hc hk (s n) hJ hd hf
  have hsup : sphereConnectivity G = ⨆ n, sphereConnectivity (U n) :=
    sphereConnectivity_eq_iSup_of_regular_open_exhaustion U (fun n => (hdata n).1)
      hmono hunion (fun n => (hdata n).2.2.2.2.2.2.2.2.2)
  have hle (n : ℕ) : (s n).card ≤ 2 := by
    have hn : sphereConnectivity (U n) ≤ (2 : ℕ∞) := by
      rw [← hGtwo, hsup]
      exact le_iSup (fun n => sphereConnectivity (U n)) n
    rw [hcount] at hn
    exact_mod_cast hn
  have hex : ∃ n, 2 ≤ (s n).card := by
    by_contra h
    push Not at h
    have hsmall : (⨆ n, sphereConnectivity (U n)) ≤ (1 : ℕ∞) := by
      apply iSup_le
      intro n
      rw [hcount]
      have hn : (s n).card ≤ 1 := by have := h n; omega
      exact_mod_cast hn
    rw [← hsup, hGtwo] at hsmall
    norm_num at hsmall
  obtain ⟨n, hn⟩ := hex
  have hcard : (s n).card = 2 := le_antisymm (hle n) hn
  obtain ⟨ho, hc, hk, hUG, hQU, hJ, hd, hf, _, _⟩ := hdata n
  exact ⟨U n, s n, ho, hc, hk, hUG, hQU, hcard, hJ, hd, hf,
    two_boundary_jordan_core_puncture_model ho hc hk (s n) hJ hd hf hcard⟩

end MCWDClassification
