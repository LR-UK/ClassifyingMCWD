module
public import MCWDClassification.ProperHolomorphicCompactCoreCovering
public import MCWDClassification.ProperHolomorphicFiniteSourceDiscs

@[expose] public section
open Set Function Topology Metric
noncomputable section
namespace MCWDClassification

/-- All source holes and the compact covering are assembled with the
same actual branch-value set and the same chosen radii. The source family
is finite and disjoint, and the compact-covering source is exactly the
original full compact preimage with those disc interiors removed. -/
theorem proper_holomorphic_compact_core_source_assembly
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ (s : Finset ℂ) (r : ↥(s : Set ℂ) → ℝ) (d : ℕ),
      (s : Set ℂ) = closure Ω ∩ planeCriticalValues f U ∧ 0 < d ∧
      (∀ y : ↥(s : Set ℂ), 0 < r y) ∧
      (∀ y : ↥(s : Set ℂ), closedBall (y : ℂ) (r y) ⊆ Ω) ∧
      Pairwise (fun (y w : ↥(s : Set ℂ)) =>
        Disjoint (closedBall (y : ℂ) (r y)) (closedBall (w : ℂ) (r w))) ∧
      let J := Σ y : ↥(s : Set ℂ), ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
      Finite J ∧ ∃ O : J → Set ℂ,
        (∀ a : J, IsOpen (O a) ∧ IsConnected (O a) ∧ (a.2 : ℂ) ∈ O a ∧
          closure (O a) ⊆ (U : Set ℂ) ∩ f ⁻¹' Ω ∧
          IsClosedTopologicalDisc (closure (O a)) ∧ interior (closure (O a)) = O a ∧
          TauCeti.IsJordanCurve (frontier (O a))) ∧
        Pairwise (fun (a b : J) => Disjoint (closure (O a)) (closure (O b))) ∧
        (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), closedBall (y : ℂ) (r y)) =
          ⋃ a : J, closure (O a) ∧
        (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)) = ⋃ a : J, O a ∧
        (U : Set ℂ) ∩ f ⁻¹' (⋃ y : ↥(s : Set ℂ), sphere (y : ℂ) (r y)) =
          ⋃ a : J, frontier (O a) ∧
        let K := closure Ω \ ⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)
        let C : Set V := (Subtype.val : V → ℂ) ⁻¹' K
        let p := C.restrictPreimage (hm.restrict f U V)
        (U : Set ℂ) ∩ f ⁻¹' K = ((U : Set ℂ) ∩ f ⁻¹' closure Ω) \ ⋃ a : J, O a ∧
          IsCompact K ∧ K ⊆ V ∧ Disjoint K (planeCriticalValues f U) ∧
          IsCompact ((U : Set ℂ) ∩ f ⁻¹' K) ∧
          IsCoveringMap p ∧ IsProperMap p ∧
          ∀ y : C, ENat.card (p ⁻¹' {y}) = (d : ℕ∞) := by
  classical
  obtain ⟨s, r, d, hs, hd, hr, hrΩ, htD, hmodels, hKdata⟩ :=
    proper_holomorphic_compact_core_covering U V hm hf hp ho Ω hΩ hΩc hΩV hreg
  let I := ↥(s : Set ℂ)
  let J := Σ y : I, ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
  let : ∀ y : I, Finite ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}) := fun y =>
    (plane_fibre_finite_of_proper_open U V hm hf hp ho
      (⟨y, (subset_closure.trans hΩV) (hrΩ y (mem_closedBall_self (hr y).le))⟩ : V)).to_subtype
  have hJfinite : Finite J := inferInstance
  choose P hP hPD hD hB hF using hmodels
  let O : J → Set ℂ := fun a => P a.1 a.2
  have hpart (a : J) : closure (O a) ⊆
      (U : Set ℂ) ∩ f ⁻¹' closedBall (a.1 : ℂ) (r a.1) := by
    intro z hz
    exact (hD a.1).symm ▸ mem_iUnion.mpr ⟨a.2, hz⟩
  have hOD : Pairwise (fun (a b : J) => Disjoint (closure (O a)) (closure (O b))) :=
    pairwise_disjoint_preimage_pieces f (U : Set ℂ)
      (fun y : I => closedBall (y : ℂ) (r y)) (fun y a => closure (P y a)) hD htD hPD
  have hClosed := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => closedBall (y : ℂ) (r y)) (fun y a => closure (P y a)) hD
  have hOpen := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => ball (y : ℂ) (r y)) P hB
  have hFront := full_preimage_union_of_fibre_partitions f (U : Set ℂ)
    (fun y : I => sphere (y : ℂ) (r y)) (fun y a => frontier (P y a)) hF
  refine ⟨s, r, d, hs, hd, hr, hrΩ, htD, hJfinite, O, ?_, hOD,
    hClosed, hOpen, hFront, ?_, hKdata⟩
  · intro a
    obtain ⟨hPo, hPc, hcentre, hPU, hDisc, hI, hJ⟩ := hP a.1 a.2
    refine ⟨hPo, hPc, hcentre, ?_, hDisc, hI, hJ⟩
    intro z hz
    have hzP := hpart a hz
    exact ⟨hzP.1, hrΩ a.1 hzP.2⟩
  · rw [← hOpen]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_sdiff]
    tauto

end MCWDClassification