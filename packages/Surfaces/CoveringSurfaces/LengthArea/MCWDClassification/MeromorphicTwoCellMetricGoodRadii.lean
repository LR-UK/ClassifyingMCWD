module
public import MCWDClassification.MeromorphicCellFrontierCircleGoodRadii
public import MCWDClassification.MeromorphicNetworkCellCriticalRadii
public import MCWDClassification.MeromorphicCriticalPointRadii
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace WanderingDynamics.PlaneMeromorphicMap

/-- ONE null exceptional-radius set simultaneously excludes ALL source
critical points on the cutting circle and gives finite full-preimage
frontier/circle intersections for EVERY actual cell of the original
two-cell network (including the empty component outside the network).
Actual cell Sard/corners and countable critical norms are derived; no
finite-intersection or cell-polygonality conclusion is assumed. -/
theorem forwardComponent_two_cell_metric_good_radii
    {ι : Type*} [Fintype ι] (f : PlaneMeromorphicMap)
    (hn : ¬ ∃ c,∀ w,f.representative w = c) {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩk : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (havoidBoundary : Disjoint (frontier Ω)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (A : ι → Set ℂ) (p q : ι → ℂ)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,Schoenflies.IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω) (hpair : Pairwise (Disjoint on A))
    (havoid : ∀ i,Disjoint (A i)
      (MCWDClassification.planeCriticalValues f.representative (f.forwardComponent z n)))
    (l u : ℂ)
    (hCells : connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
      {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) u}) :
    ∃ M : Set ℝ,volume M = 0 ∧ (0 : ℝ) ∈ M ∧ ∀ R : ℝ,0 < R → R ∉ M →
      (∀ v ∈ (f.forwardComponent z n : Set ℂ),‖v‖ = R → deriv f.representative v ≠ 0) ∧
      ∀ b : ℂ,(frontier ((f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹'
        connectedComponentIn (Ω \ ⋃ i,A i) b) ∩ sphere (0 : ℂ) R).Finite := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let K := ⋃ i,A i
  let Δ := fun b : ℂ => connectedComponentIn (Ω \ K) b
  have hAc (i : ι) : IsClosed (A i) := by
    have hi : H.symm '' (H '' A i) = A i := H.symm_image_image _
    exact (hi ▸ ((harc i).isArc.isCompact.image H.symm.continuous)).isClosed
  have hK : IsClosed K := isClosed_iUnion_of_finite hAc
  have hΔo (b : ℂ) : IsOpen (Δ b) := (hΩ.sdiff hK).connectedComponentIn
  have hΔsub (b : ℂ) : Δ b ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hΔk (b : ℂ) : IsCompact (closure (Δ b)) :=
    hΩk.of_isClosed_subset isClosed_closure (closure_mono (hΔsub b))
  have hΔV (b : ℂ) : closure (Δ b) ⊆ f.forwardComponent z (n+1) := (closure_mono (hΔsub b)).trans hΩV
  obtain ⟨P,hP,hSard⟩ := f.forwardComponent_network_cell_null_critical_radii z n
    hΩ s hJ hdis hfront hPoly havoidBoundary A p q hpoly harc hinterior hpair havoid
  obtain ⟨Nl,hNl,h0l,hSl⟩ := hSard l
  obtain ⟨Nu,hNu,h0u,hSu⟩ := hSard u
  obtain ⟨Ml,hMl,h0Ml,hFl⟩ := f.forwardComponent_analytic_cell_good_radii_finite_frontier_circle
    hn hz n (hΔo l) (hΔk l) (hΔV l) P hP Nl hNl h0l hSl
  obtain ⟨Mu,hMu,_h0Mu,hFu⟩ := f.forwardComponent_analytic_cell_good_radii_finite_frontier_circle
    hn hz n (hΔo u) (hΔk u) (hΔV u) P hP Nu hNu h0u hSu
  let U := f.forwardComponent z n
  have hUreg : (U : Set ℂ) ⊆ f.regularSet := by
    intro v hv
    exact f.fatouSet_subset_validOrbitSet (f.fatouComponent_subset_fatouSet ((f.representative^[n]) z) hv) 0
  let Q := norm '' MCWDClassification.planeCriticalPoints f.representative U
  obtain ⟨hQ,hCritical⟩ := f.null_critical_point_radii_on_regular_open hn U hUreg
  refine ⟨(Ml ∪ Mu) ∪ Q,measure_union_null (measure_union_null hMl hMu) hQ,Or.inl (Or.inl h0Ml),?_⟩
  intro R hR hRM
  refine ⟨hCritical R (fun h => hRM (Or.inr h)),?_⟩
  intro b
  change (frontier ((U : Set ℂ) ∩ f.representative ⁻¹' Δ b) ∩ sphere (0 : ℂ) R).Finite
  by_cases hb : b ∈ Ω \ K
  · have hset : connectedComponentIn (Ω \ K) '' (Ω \ K) = {Δ l,Δ u} := hCells
    have hmem : Δ b ∈ connectedComponentIn (Ω \ K) '' (Ω \ K) := mem_image_of_mem _ hb
    rw [hset] at hmem
    rcases mem_insert_iff.mp hmem with heq | heq
    · rw [heq]
      exact hFl R hR (fun h => hRM (Or.inl (Or.inl h)))
    · rw [mem_singleton_iff.mp heq]
      exact hFu R hR (fun h => hRM (Or.inl (Or.inr h)))
  · have heq : Δ b = ∅ := connectedComponentIn_eq_empty hb
    rw [heq]
    simp
end WanderingDynamics.PlaneMeromorphicMap
