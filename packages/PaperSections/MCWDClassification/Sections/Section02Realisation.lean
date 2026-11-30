module
public import MCWDClassification.External.WanderingDynamics.EscapingRealisationOnDomains

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                        
                                                                      
                                                                        
                                                         -/
theorem theorem_2_1
    (K : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K n, R < ‖z‖)
    (U : Set ℂ) (hU : IsOpen U) (hKU : ∀ n, K n ⊆ U)
    (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ U)
    (ho : IsOpenMap (fun z : U => φ z))
    (hmaps : ∀ n, MapsTo φ (K n) (K (n + 1)))
    (hfront : ∀ n, MapsTo φ (frontier (K n)) (frontier (K (n + 1))))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (G : WanderingDynamics.PlaneMeromorphicMap) (Θ : ℂ ≃ₜ ℂ),
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      EqOn (fun z => FunctionTheory.meromorphicSphereValue G.representative (Θ z))
        (fun z => (Θ (φ z) : OnePoint ℂ)) (⋃ n, K n) ∧
      Θ '' frontier (⋃ n, K n) ⊆ G.juliaSet ∧
      (∀ z ∈ interior (⋃ n, K n), ConformalAt (Θ : ℂ → ℂ) z) ∧
      ∀ n z, z ∈ K n → ‖Θ z - z‖ ≤ ε n := by
  obtain ⟨G, Θ, _, hs, hi, hboundary, hconformal, H⟩ :=
    WanderingDynamics.exists_escaping_realisation_on_domains K (fun _ => U) hK
      (fun _ => hU) hKU (fun _ z => φ z)
      (fun _ => FunctionTheory.isHolomorphicFunctionOn_restrict hU hφ)
      (fun _ => ho) (fun n z hz => hmaps n hz)
      (fun n z hz => hfront n hz) hdis hescape
      (fun _ => ∅) (fun _ => finite_empty) (fun _ => empty_subset _) ε hε
  refine ⟨G, Θ, hs, hi, ?_, ?_, hconformal, fun n => (H n).2.1⟩
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    have hregular := ((H n).2.2.2.2.1 (mem_image_of_mem Θ hn)).1 0
    change AnalyticAt ℂ G.representative (Θ z) at hregular
    change FunctionTheory.meromorphicSphereValue G.representative (Θ z) = (Θ (φ z) : OnePoint ℂ)
    rw [FunctionTheory.meromorphicSphereValue_of_analytic hregular]
    exact congrArg (fun a : ℂ => (a : OnePoint ℂ)) ((H n).2.2.2.1 z hn)
  · simpa only [Θ.image_frontier] using hboundary

end MCWDClassification
