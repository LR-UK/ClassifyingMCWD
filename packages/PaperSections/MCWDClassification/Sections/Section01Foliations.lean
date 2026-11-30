module
public import MCWDClassification.UniqueEventuallyIsometricFoliations
public import MCWDClassification.FoliationOrbitTransport
public import MCWDClassification.ProperHarmonicLeafCompactness
public import MCWDClassification.MeromorphicWanderingModulus
public import MCWDClassification.Sections.Section04DoublyConnected

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                       
                                                                            
                                                                         -/
theorem theorem_1_8
    (f : WanderingDynamics.PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hthin : f.WanderingEssentiallyThin hU)
    (hiso : f.WanderingInfinitesimallyEventuallyIsometric hU) :
    let F := f.wanderingModel hU
    (∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n)) ∧
    (∀ w : U, Tendsto (fun n => f.wanderingDelta hU n w) atTop (𝓝 0)) ∧
    Tendsto (fun n => conformalAnnulusModulus (F.U n)) atTop (𝓝 ⊤) ∧
    ∃ C L : ∀ n, SingularAnalyticFoliation (F.U n),
      F.IsDynamicalFoliation (C 0) ∧ F.IsContractingFoliation (C 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0), F.IsContractingFoliation E →
        ∀ a, E.leaf a = (C 0).leaf a) ∧
      F.IsDynamicalFoliation (L 0) ∧ F.IsEventuallyIsometricFoliation (L 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0), F.IsEventuallyIsometricFoliation E →
        ∀ a, E.leaf a = (L 0).leaf a) ∧
      ∀ n a,
        MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) ∧
        MapsTo (fun x => F.orbit x n) ((L 0).leaf a) ((L n).leaf (F.orbit a n)) := by
  classical
  let F := f.wanderingModel hU
  let e : U ≃ F.U 0 := f.wanderingPointEquiv hU (f.wanderingBasePoint hU)
  have hthinF : F.EssentiallyThin := (f.wanderingEssentiallyThin_iff hU).mp hthin
  have hF : F.InfinitesimallyEventuallyIsometric :=
    (f.wanderingInfinitesimallyEventuallyIsometric_iff hU).mp hiso
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := e (f.wanderingBasePoint hU)
    obtain ⟨N, hN⟩ := hF
    have hs : Summable (fun n => 1 - F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range, not_lt] using hn) z, sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨N, hN⟩ := corollary_4_4 F hF hthinF
  obtain ⟨C, hstepC, huniqC⟩ := exists_unique_contracting_foliations F hnc hthinF
  have hCcontract : F.IsContractingFoliation (C 0) := by
    intro a x y hx hy
    simpa only [F.shift_zero_orbitDistance] using (huniqC 0).1 a x y hx hy
  have hCuniq : ∀ E : SingularAnalyticFoliation (F.U 0),
      F.IsContractingFoliation E → ∀ a, E.leaf a = (C 0).leaf a := by
    intro E hE
    apply (huniqC 0).2 E
    intro a x y hx hy
    have heq : (fun n => (F.shift 0).orbitDistance n x y) =
        (fun n => F.orbitDistance n x y) := funext (fun n => F.shift_zero_orbitDistance n x y)
    exact heq.symm ▸ hE a x y hx hy
  obtain ⟨L, hL, hstepL, hdynL, hLuniq⟩ :=
    F.exists_unique_dynamical_eventuallyIsometricFoliation_of_thin hthinF hF
  refine ⟨⟨N, fun n hn => (hN n hn).1⟩, ?_,
    thin_eventually_isometric_intrinsic_modulus_tendsto_top F hF hthinF,
    C, L, F.isDynamicalFoliation_of_sequence C hstepC, hCcontract, hCuniq,
    hdynL, hL, hLuniq, fun n a =>
      ⟨mapsTo_orbit_leaf_of_step F C hstepC n a, mapsTo_orbit_leaf_of_step F L hstepL n a⟩⟩
  intro w
  change Tendsto (fun n => F.orbitInjectivityRadius n (e w)) atTop (𝓝 0)
  exact F.radius_tendsto_zero_of_thin_noncontracting hthinF hnc (e w)

end MCWDClassification
