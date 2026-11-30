module
public import MCWDClassification.ThinSystemAbsorbingAnnuli
public import MCWDClassification.DynamicalFoliation
public import MCWDClassification.ThinClassification
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.ProperHarmonicLeafCompactness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                      
                                                                        
                                                                            
                                                                           
                                                                           -/
theorem theorem_1_9
    (f : WanderingDynamics.PlaneMeromorphicMap) {U : Set ℂ} (hU : f.IsWanderingDomain U)
    (hthin : f.WanderingEssentiallyThin hU)
    (hsemi : f.WanderingInfinitesimallySemiContracting hU) :
    let F := f.wanderingModel hU
    (∀ w : U, Tendsto (fun n => f.wanderingDelta hU n w) atTop (𝓝 0)) ∧
    ∃ (C : ∀ n, SingularAnalyticFoliation (F.U n))
      (A : ∀ n, Set (F.U n)) (V : ∀ n, TopologicalSpace.Opens (F.U n)) (n₀ : ℕ),
      (∀ n ≥ n₀,
        ContainsEssentialLoop (A n) ∧ IsCompact (A n) ∧
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
          ((A n) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
        interior (A n) = V n ∧ A n = closure (V n : Set (F.U n)) ∧
        MapsTo (F.map n) (A n) (A (n + 1)) ∧
        ∀ x ∈ A n, deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (V n)) atTop (𝓝 ⊤) ∧
      (∀ K : Set U, IsCompact K → ∀ᶠ n in atTop, ∀ w ∈ K,
        F.orbit (f.wanderingPointEquiv hU (f.wanderingBasePoint hU) w) n ∈ A n) ∧
      F.IsDynamicalFoliation (C 0) ∧ F.IsContractingFoliation (C 0) ∧
      (∀ E : SingularAnalyticFoliation (F.U 0),
        F.IsContractingFoliation E → ∀ a, E.leaf a = (C 0).leaf a) ∧
      ∀ n a, MapsTo (fun x => F.orbit x n) ((C 0).leaf a) ((C n).leaf (F.orbit a n)) := by
  classical
  let F := f.wanderingModel hU
  let e : U ≃ F.U 0 := f.wanderingPointEquiv hU (f.wanderingBasePoint hU)
  have hthinF : F.EssentiallyThin := (f.wanderingEssentiallyThin_iff hU).mp hthin
  have hsF : F.InfinitesimallySemiContracting :=
    (f.wanderingInfinitesimallySemiContracting_iff hU).mp hsemi
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    let z : F.U 0 := Classical.choice inferInstance
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hsF z).1
  let z : F.U 0 := e (f.wanderingBasePoint hU)
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G, H, c, u, C, A, V, hc, hcanonical, hh, hrec, hd,
    hgeom, hmod, habs, hsat, hunique, hstep, horbit⟩ :=
    P.exists_compact_absorbing_closed_annuli hnc hthinF
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hgeom
  have hcontract : F.IsContractingFoliation (C 0) := by
    intro a x y hx hy
    simpa only [F.shift_zero_orbitDistance] using (hunique 0).1 a x y hx hy
  have huniq : ∀ E : SingularAnalyticFoliation (F.U 0),
      F.IsContractingFoliation E → ∀ a, E.leaf a = (C 0).leaf a := by
    intro E hE
    apply (hunique 0).2 E
    intro a x y hx hy
    have heq : (fun n => (F.shift 0).orbitDistance n x y) =
        (fun n => F.orbitDistance n x y) := funext (fun n => F.shift_zero_orbitDistance n x y)
    exact heq.symm ▸ hE a x y hx hy
  refine ⟨?_, C, A, V, n₀, hn₀, hmod, ?_,
    F.isDynamicalFoliation_of_sequence C hstep, hcontract, huniq, horbit⟩
  · intro w
    change Tendsto (fun n => F.orbitInjectivityRadius n (e w)) atTop (𝓝 0)
    exact F.radius_tendsto_zero_of_thin_noncontracting hthinF hnc (e w)
  · intro K hK
    have he : Continuous (e : U → F.U 0) :=
      (continuous_subtype_val : Continuous (fun w : U => (w : ℂ))).subtype_mk _
    filter_upwards [habs (e '' K) (hK.image he)] with n hn
    intro w hw
    exact hn (mem_image_of_mem e hw)

end MCWDClassification
