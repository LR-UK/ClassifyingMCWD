module
public import MCWDClassification.External.WanderingDynamics.TranscendentalEscapingRealisation
public import MCWDClassification.External.WanderingDynamics.MeromorphicWandering
public import MCWDClassification.External.WanderingDynamics.ForwardMarks
public import FunctionTheory.Topology.LocallyFiniteBoundary
public import Mathlib.Analysis.Complex.Conformal

@[expose] public section

/-!
# Realising escaping dynamics on actual open domains

This is the manuscript's theorem labelled thm:main-escaping. The input
markings are arbitrary finite subsets. Critical points and their forward
images are added internally by the proved construction.
-/

open Set Filter
open scoped Topology ContDiff

namespace WanderingDynamics

set_option autoImplicit false

/-- Open holomorphic dynamics on an escaping disjoint compact family can
be realised by a transcendental meromorphic function and a smooth global
change of coordinates. This includes every conclusion of the main escaping
theorem, and additionally uniform escape and Fatou interiors. -/
theorem exists_escaping_realisation_on_domains
    (K U : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n)) (hU : ∀ n, IsOpen (U n))
    (hKU : ∀ n, K n ⊆ U n) (φ : ∀ n, U n → ℂ)
    (hφ : ∀ n, FunctionTheory.IsHolomorphicFunctionOn (U n) (φ n))
    (ho : ∀ n, IsOpenMap (φ n))
    (hmaps : ∀ n z (hz : z ∈ K n), φ n ⟨z, hKU n hz⟩ ∈ K (n + 1))
    (hfront : ∀ n z (hz : z ∈ frontier (K n)),
      φ n ⟨z, hKU n ((hK n).isClosed.frontier_subset hz)⟩ ∈ frontier (K (n + 1)))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hescape : ∀ R : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K n, R < ‖z‖)
    (C : ℕ → Set ℂ) (hC : ∀ n, (C n).Finite) (hCK : ∀ n, C n ⊆ K n)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ (G : PlaneMeromorphicMap) (Θ : ℂ ≃ₜ ℂ),
      (¬ FunctionTheory.IsRationalMeromorphic G.representative) ∧
      ContDiff ℝ ∞ (Θ : ℂ → ℂ) ∧ ContDiff ℝ ∞ (Θ.symm : ℂ → ℂ) ∧
      (frontier (Θ '' (⋃ n, K n)) ⊆ G.juliaSet) ∧
      (∀ a ∈ interior (⋃ n, K n), ConformalAt (Θ : ℂ → ℂ) a) ∧
      ∀ n,
        EqOn (Θ : ℂ → ℂ) id (C n) ∧
        (∀ a ∈ K n, ‖Θ a - a‖ ≤ ε n) ∧
        (∀ a ∈ K n, DifferentiableAt ℂ (Θ : ℂ → ℂ) a) ∧
        (∀ a (ha : a ∈ K n), G.representative (Θ a) = Θ (φ n ⟨a, hKU n ha⟩)) ∧
        Θ '' K n ⊆ G.escapingSet ∧
        ComplexDynamics.EscapesUniformlyOn G.representative (Θ '' K n) ∧
        interior (Θ '' K n) ⊆ G.fatouSet ∧
        G.IsWanderingCompact (Θ '' K n) := by
  let Φ := MarkedHolomorphicSystem.ofOpenMaps K U hK hU hKU φ hφ ho hmaps C hC hCK
  have hΦfront : ∀ n, MapsTo (Φ.eval n) (frontier (Φ.compactSet n))
      (frontier (Φ.compactSet (n + 1))) := by
    intro n z hz
    rw [Φ.eval_apply n z (hKU n ((hK n).isClosed.frontier_subset hz))]
    exact hfront n z hz
  obtain ⟨G, Θ, hnr, hs, hi, H⟩ :=
    exists_transcendental_escaping_realisation Φ hdis hescape hΦfront ε hε
  have hconj : ∀ n a (ha : a ∈ K n),
      G.representative (Θ a) = Θ (φ n ⟨a, hKU n ha⟩) := by
    intro n a ha
    exact ((H n).2.2.2.1 a ha).trans
      (congrArg Θ (Φ.eval_apply n a (hKU n ha)))
  have hmap : ∀ n, MapsTo G.representative (Θ '' K n) (Θ '' K (n + 1)) := by
    intro n z hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨φ n ⟨a, hKU n ha⟩, hmaps n a ha, (hconj n a ha).symm⟩
  have hvalid : ∀ n, Θ '' K n ⊆ G.validOrbitSet :=
    fun n z hz => ((H n).2.2.2.2.1 hz).1
  have hboundary : ∀ n, frontier (Θ '' K n) ⊆ G.juliaSet :=
    fun n => (H n).2.2.2.2.2.2.2
  have hdisimage : Pairwise (fun i j => Disjoint (Θ '' K i) (Θ '' K j)) := by
    intro i j hij
    exact (hdis hij).image Θ.injective.injOn (subset_univ _) (subset_univ _)
  have hwandering := G.isWanderingCompact_of_forward_family
    (fun n => Θ '' K n) (fun n => (hK n).image Θ.continuous)
    hvalid hmap hdisimage hboundary
  have hwholeboundary : frontier (Θ '' (⋃ n, K n)) ⊆ G.juliaSet := by
    rw [← Θ.image_frontier]
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp
      (FunctionTheory.frontier_iUnion_subset_of_locallyFinite K
        (FunctionTheory.locallyFinite_of_uniform_norm_escape K hescape)
        (fun n => (hK n).isClosed) ha)
    apply hboundary n
    rw [← Θ.image_frontier]
    exact mem_image_of_mem Θ hn
  have hdiff : DifferentiableOn ℂ (Θ : ℂ → ℂ) (interior (⋃ n, K n)) := by
    intro a ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp (interior_subset ha)
    exact ((H n).2.2.1 a hn).differentiableWithinAt
  refine ⟨G, Θ, hnr, hs, hi, hwholeboundary, ?_, ?_⟩
  · intro a ha
    exact (hdiff.differentiableAt (isOpen_interior.mem_nhds ha)).conformalAt
      (TauCeti.deriv_ne_zero_of_injOn hdiff isOpen_interior Θ.injective.injOn ha)
  · intro n
    exact ⟨(H n).1.mono (MarkedHolomorphicSystem.original_marks_subset_ofOpenMaps
      K U hK hU hKU φ hφ ho hmaps C hC hCK n),
      (H n).2.1, (H n).2.2.1, hconj n, (H n).2.2.2.2.1,
      (H n).2.2.2.2.2.1, (H n).2.2.2.2.2.2.1, hwandering n⟩

end WanderingDynamics
