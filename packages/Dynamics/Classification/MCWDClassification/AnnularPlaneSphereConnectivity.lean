module
public import MCWDClassification.AnnularPlaneTwoConnectedExhaustion
public import MCWDClassification.PlaneOpenExhaustionConnectivityBound
public import MCWDClassification.TopologicalAnnulusCircleObstruction
public import MCWDClassification.SphereConnectivityOne
public import Mathlib.Data.ENat.SuccOrder

@[expose] public section
open Set Function Metric Topology
noncomputable section
namespace MCWDClassification

/-- Annular topology of an ACTUAL open plane domain gives connectedness
and at most two complementary sphere components. The proof transports
compact annuli and reuses actual compact-complement intersection counts. -/
theorem isConnected_and_sphereConnectivity_le_two_of_isDoublyConnected
    (U : TopologicalSpace.Opens ℂ) (hU : IsDoublyConnected U) :
    IsConnected (U : Set ℂ) ∧ sphereConnectivity (U : Set ℂ) ≤ 2 := by
  obtain ⟨r,hr,hr1,⟨e⟩⟩ := hU
  obtain ⟨E,hs,ht⟩ := annular_plane_exists_ambient_coordinate U r hr hr1 e
  obtain ⟨Ω,hm,hunion,hΩ⟩ := exists_annular_plane_two_connected_exhaustion E r hr hr1 hs
  have hUnion : (⋃ n, Ω n) = (U : Set ℂ) := hunion.trans ht
  obtain ⟨x,hx⟩ := (hΩ 0).2.1.nonempty
  have hinter : (⋂ n, Ω n).Nonempty := ⟨x,mem_iInter.mpr (fun n => hm (Nat.zero_le n) hx)⟩
  have hpre : IsPreconnected (⋃ n, Ω n) :=
    isPreconnected_iUnion hinter (fun n => (hΩ n).2.1.isPreconnected)
  refine ⟨hUnion ▸ ⟨⟨x,mem_iUnion.mpr ⟨0,hx⟩⟩,hpre⟩,?_⟩
  exact (sphereConnectivity_le_iSup_of_open_exhaustion (U : Set ℂ) Ω
    (fun n => (hΩ n).1) hm hUnion).trans (iSup_le fun n => (hΩ n).2.2.le)

/-- The project's annular-homeomorphism definition of double connectivity
agrees with connectivity TWO for actual open plane domains. Infinity is
included in sphereConnectivity. No assertion about general Riemann surfaces
or homeomorphism invariance of arbitrary complements is made. -/
theorem sphereConnectivity_eq_two_of_isDoublyConnected
    (U : TopologicalSpace.Opens ℂ) (hU : IsDoublyConnected U) :
    sphereConnectivity (U : Set ℂ) = 2 := by
  obtain ⟨hc,hle⟩ := isConnected_and_sphereConnectivity_le_two_of_isDoublyConnected U hU
  have hne : sphereConnectivity (U : Set ℂ) ≠ 1 := by
    intro hh
    let : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
    have hsc : SimplyConnectedSpace U :=
      (isSimplyConnected_of_sphereConnectivity_eq_one U.isOpen hc hh).simplyConnectedSpace
    exact not_simplyConnectedSpace_of_isDoublyConnected U hU hsc
  have hgt : (1 : ℕ∞) < sphereConnectivity (U : Set ℂ) :=
    lt_of_le_of_ne (one_le_sphereConnectivity _) (Ne.symm hne)
  have htwo : (2 : ℕ∞) ≤ sphereConnectivity (U : Set ℂ) := by
    have hh := (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr hgt
    norm_num at hh
    exact hh
  exact le_antisymm hle htwo
end MCWDClassification
