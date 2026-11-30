module
public import MCWDClassification.ProperHolomorphicRegularExhaustion
public import MCWDClassification.RegularSphereConnectivityCofinality
public import MCWDClassification.RamificationFiniteExhaustion
public import MCWDClassification.ConnectivityRHCountBounds

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification

/-- Global connectivity Riemann--Hurwitz for an actual proper open
holomorphic map between connected plane domains. The degree and total
ramification are finite and constructed. Infinite connectivities occur
simultaneously; the signed-integer RH formula is asserted in the finite
case only. This is Bolsch's finite-degree branch, assembled from the actual
regular exhaustions and the compact formula, not an arbitrary-genus claim. -/
theorem proper_holomorphic_global_connectivity_riemann_hurwitz
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V)) :
    ∃ d r : ℕ, 0 < d ∧ (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      totalRamification f (U : Set ℂ) = (r : ℕ∞) ∧ r ≤ 2 * d - 2 ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ ↔ sphereConnectivity (V : Set ℂ) < ⊤) ∧
      (sphereConnectivity (U : Set ℂ) = ⊤ ↔ sphereConnectivity (V : Set ℂ) = ⊤) ∧
      (sphereConnectivity (U : Set ℂ) < ⊤ →
        ((sphereConnectivity (U : Set ℂ)).toNat : ℤ) - 2 =
          (d : ℤ) * (((sphereConnectivity (V : Set ℂ)).toNat : ℤ) - 2) + (r : ℤ)) := by
  classical
  obtain ⟨d, Ω, hd, hdegree, hΩm, hΩunion, hWm, hWunion, hdata⟩ :=
    proper_holomorphic_regular_exhaustion U V hUc hVc hm hf hp ho
  dsimp only at hdata
  choose hΩo hΩc hΩk hΩV hWo hWc hWk hWU hΩreg hWreg hcW hcΩ R hRAM hRH hRbound using hdata
  let W (n : ℕ) := (U : Set ℂ) ∩ f ⁻¹' Ω n
  let C (n : ℕ) := closure (W n)
  have hCm : Monotone C := fun n m h => closure_mono (hWm h)
  have hcofinal (s : Finset ℂ) (hs : (s : Set ℂ) ⊆ U) : ∃ n, (s : Set ℂ) ⊆ C n := by
    obtain ⟨n, hn⟩ := s.finite_toSet.isCompact.elim_directed_cover W hWo
      (hs.trans hWunion.symm.subset) hWm.directed_le
    exact ⟨n, hn.trans subset_closure⟩
  have hbound (n : ℕ) : totalRamification f (C n) ≤ ((2 * d - 2 : ℕ) : ℕ∞) := by
    rw [hRAM n]
    exact_mod_cast hRbound n
  have hglobalbound : totalRamification f (U : Set ℂ) ≤ ((2 * d - 2 : ℕ) : ℕ∞) :=
    totalRamification_le_of_finset_cofinal_regions C hcofinal hbound
  have hfinite : totalRamification f (U : Set ℂ) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hglobalbound (ENat.natCast_lt_top _))
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfinite
  have hglobal : totalRamification f (U : Set ℂ) = (r : ℕ∞) := hr.symm
  have hrbound : r ≤ 2 * d - 2 := by
    rw [hglobal] at hglobalbound
    exact_mod_cast hglobalbound
  obtain ⟨NR, hNR⟩ := totalRamification_eventually_eq_on_monotone_cofinal_regions C hCm hWU hcofinal hbound
  have hSupU : sphereConnectivity (U : Set ℂ) = ⨆ n, sphereConnectivity (W n) :=
    sphereConnectivity_eq_iSup_of_regular_open_exhaustion W hWo hWm hWunion hWreg
  have hSupV : sphereConnectivity (V : Set ℂ) = ⨆ n, sphereConnectivity (Ω n) :=
    sphereConnectivity_eq_iSup_of_regular_open_exhaustion Ω hΩo hΩm hΩunion hΩreg
  have hcounts (n : ℕ) := connectivity_RH_count_bounds hd (hRbound n) (hRH n)
  have hcountW (n : ℕ) : sphereConnectivity (W n) ≤ (d : ℕ∞) * sphereConnectivity (Ω n) := by
    calc
      sphereConnectivity (W n) = (((sphereConnectivity (W n)).toNat : ℕ) : ℕ∞) :=
        (ENat.natCast_toNat (hcW n).ne).symm
      _ ≤ (((d * (sphereConnectivity (Ω n)).toNat : ℕ)) : ℕ∞) := by exact_mod_cast (hcounts n).1
      _ = (d : ℕ∞) * sphereConnectivity (Ω n) := by
        rw [Nat.cast_mul, ENat.natCast_toNat (hcΩ n).ne]
  have hcountΩ (n : ℕ) : sphereConnectivity (Ω n) ≤ sphereConnectivity (W n) + ((2 * d : ℕ) : ℕ∞) := by
    calc
      sphereConnectivity (Ω n) = (((sphereConnectivity (Ω n)).toNat : ℕ) : ℕ∞) :=
        (ENat.natCast_toNat (hcΩ n).ne).symm
      _ ≤ (((sphereConnectivity (W n)).toNat + 2 * d : ℕ) : ℕ∞) := by exact_mod_cast (hcounts n).2
      _ = sphereConnectivity (W n) + ((2 * d : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ENat.natCast_toNat (hcW n).ne]
  have hleUV : sphereConnectivity (U : Set ℂ) ≤ (d : ℕ∞) * sphereConnectivity (V : Set ℂ) := by
    rw [hSupU]
    apply iSup_le
    intro n
    have hs : sphereConnectivity (Ω n) ≤ sphereConnectivity (V : Set ℂ) := by
      rw [hSupV]
      exact le_iSup (fun k : ℕ => sphereConnectivity (Ω k)) n
    exact (hcountW n).trans (mul_le_mul' (le_refl (d : ℕ∞)) hs)
  have hleVU : sphereConnectivity (V : Set ℂ) ≤ sphereConnectivity (U : Set ℂ) + ((2 * d : ℕ) : ℕ∞) := by
    rw [hSupV]
    apply iSup_le
    intro n
    have hs : sphereConnectivity (W n) ≤ sphereConnectivity (U : Set ℂ) := by
      rw [hSupU]
      exact le_iSup (fun k : ℕ => sphereConnectivity (W k)) n
    exact (hcountΩ n).trans (add_le_add hs (le_refl ((2 * d : ℕ) : ℕ∞)))
  have hfiniff : sphereConnectivity (U : Set ℂ) < ⊤ ↔ sphereConnectivity (V : Set ℂ) < ⊤ := by
    constructor
    · intro hu
      apply lt_of_le_of_lt hleVU
      exact ENat.add_lt_top.mpr ⟨hu, ENat.natCast_lt_top _⟩
    · intro hv
      have hboundU : sphereConnectivity (U : Set ℂ) ≤
          ((d * (sphereConnectivity (V : Set ℂ)).toNat : ℕ) : ℕ∞) := by
        calc
          sphereConnectivity (U : Set ℂ) ≤ (d : ℕ∞) * sphereConnectivity (V : Set ℂ) := hleUV
          _ = ((d * (sphereConnectivity (V : Set ℂ)).toNat : ℕ) : ℕ∞) := by
            rw [Nat.cast_mul, ENat.natCast_toNat hv.ne]
      exact lt_of_le_of_lt hboundU (ENat.natCast_lt_top _)
  have hinfiff : sphereConnectivity (U : Set ℂ) = ⊤ ↔ sphereConnectivity (V : Set ℂ) = ⊤ := by
    simpa only [not_lt, top_le_iff] using not_congr hfiniff
  refine ⟨d, r, hd, hdegree, hglobal, hrbound, hfiniff, hinfiff, ?_⟩
  intro hu
  have hv := hfiniff.mp hu
  have hcmU : Monotone (fun n => sphereConnectivity (W n)) := by
    intro n m hnm
    exact sphereConnectivity_le_of_regular_complement_witnesses (hWm hnm)
      (fun x hx => (hWU m) (subset_closure hx)) (hWreg n)
  have hcmV : Monotone (fun n => sphereConnectivity (Ω n)) := by
    intro n m hnm
    exact sphereConnectivity_le_of_regular_complement_witnesses (hΩm hnm)
      (fun x hx => (hΩV m) (subset_closure hx)) (hΩreg n)
  obtain ⟨NU, hNU⟩ := ENat.exists_eq_iSup_of_lt_top (hSupU ▸ hu)
  obtain ⟨NV, hNV⟩ := ENat.exists_eq_iSup_of_lt_top (hSupV ▸ hv)
  rw [← hSupU] at hNU
  rw [← hSupV] at hNV
  let n := max NR (max NU NV)
  have hNRn : NR ≤ n := le_max_left _ _
  have hNUn : NU ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hNVn : NV ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have heqU : sphereConnectivity (W n) = sphereConnectivity (U : Set ℂ) := by
    apply le_antisymm
    · rw [hSupU]
      exact le_iSup (fun k : ℕ => sphereConnectivity (W k)) n
    · rw [← hNU]
      exact hcmU hNUn
  have heqV : sphereConnectivity (Ω n) = sphereConnectivity (V : Set ℂ) := by
    apply le_antisymm
    · rw [hSupV]
      exact le_iSup (fun k : ℕ => sphereConnectivity (Ω k)) n
    · rw [← hNV]
      exact hcmV hNVn
  have heqR : R n = r := by
    have heq : ((R n : ℕ) : ℕ∞) = (r : ℕ∞) :=
      (hRAM n).symm.trans ((hNR n hNRn).trans hglobal)
    exact_mod_cast heq
  have hfinal := hRH n
  change ((sphereConnectivity (W n)).toNat : ℤ) - 2 =
    (d : ℤ) * (((sphereConnectivity (Ω n)).toNat : ℤ) - 2) + (R n : ℤ) at hfinal
  simpa only [heqU, heqV, heqR] using hfinal

end MCWDClassification
