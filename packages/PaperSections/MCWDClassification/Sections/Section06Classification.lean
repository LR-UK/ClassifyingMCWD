module
public import MCWDClassification.Sections.Section04DoublyConnected
public import MCWDClassification.ThinClassification
public import MCWDClassification.ClassificationRadiusMonotonicity
public import MCWDClassification.EventualIdentityRadiusStabilisation

@[expose] public section
open Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                        
                                                                                
                                                                           
                                                                           
                                                                              
                                                                                   
                                                                              -/
theorem theorem_6_1 (F : HyperbolicSystem) :
    F.GloballyContracting ∨
    (F.EssentiallyThick ∧ F.GloballySemiContracting ∧
      ((∀ z : F.U 0,
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 ⊤)) ∨
       (∀ z : F.U 0, ∃ r : ℝ≥0∞, 0 < r ∧ r < ⊤ ∧
          Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 r) ∧
          ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
            F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z))) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallySemiContracting ∧ F.Bimodal ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0) ∧
        ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m,
          F.orbitInjectivityRadius n z ≤ F.orbitInjectivityRadius m z) ∨
    (F.EssentiallyThick ∧ F.LocallyEventuallyIsometric ∧
      ∀ z : F.U 0, ∃ N : ℕ, ∀ n ≥ N,
        F.orbitInjectivityRadius n z = F.orbitInjectivityRadius N z) ∨
    (F.EssentiallyThin ∧ F.InfinitesimallyEventuallyIsometric ∧ F.Trimodal ∧
      (∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n)) ∧
      ∀ z : F.U 0,
        Tendsto (fun n => F.orbitInjectivityRadius n z) atTop (𝓝 0)) := by
  rcases F.infinitesimal_cases with hc | hs | hi
  · exact Or.inl (F.globallyContracting_of_infinitesimallyContracting hc)
  · have hnc : ¬ F.InfinitesimallyContracting := by
      intro hc
      let z : F.U 0 := Classical.choice inferInstance
      exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) (hs z).1
    by_cases hthin : F.EssentiallyThin
    · exact Or.inr (Or.inr (Or.inl ⟨hthin, hs,
        (F.bimodal_and_radius_zero_of_thin_semicontracting hthin hs).1,
        F.thin_radius_zero_and_eventually_nonincreasing hnc hthin⟩))
    · exact Or.inr (Or.inl ⟨hthin,
        F.globallySemiContracting_of_thick hs hthin,
        F.thick_radius_common_monotone_alternative hnc hthin⟩)
  · by_cases hthin : F.EssentiallyThin
    · obtain ⟨hm, hr⟩ := F.trimodal_and_radius_zero_of_thin_eventuallyIsometric hthin hi
      obtain ⟨N, hN⟩ := corollary_4_4 F hi hthin
      have hconn : ∃ N : ℕ, ∀ n ≥ N, IsDoublyConnected (F.U n) :=
        ⟨N, fun n hn => (hN n hn).1⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hthin, hi, hm, hconn, hr⟩)))
    · have hlocal : F.LocallyEventuallyIsometric := by
        let z : F.U 0 := Classical.choice inferInstance
        obtain ⟨P⟩ := nonempty_preferredDiscLift F z
        exact P.locallyEventuallyIsometric_of_thick hi hthin
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hthin, hlocal, ?_⟩)))
      intro z
      obtain ⟨P⟩ := nonempty_preferredDiscLift F z
      exact P.radius_stabilisation_of_thick_eventuallyIsometric hi hthin

end MCWDClassification
