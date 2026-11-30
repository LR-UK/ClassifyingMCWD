module
public import MCWDClassification.CompactCriticalValueCentres
public import MCWDClassification.ProperHolomorphicFiniteDiscDecompositions
public import MCWDClassification.ProperHolomorphicPreimageComponents

@[expose] public section
open Set Function Topology Metric
noncomputable section
namespace MCWDClassification

/-- Restricting a map to the full preimage of a target subset retains
exactly the same fibre over every point of that subset. -/
theorem encard_fibre_restrictPreimage
    {X Y : Type*} (g : X → Y) (S : Set Y) (y : S) :
    ENat.card ((S.restrictPreimage g) ⁻¹' {y}) = ENat.card (g ⁻¹' {(y : Y)}) := by
  let e : ↥((S.restrictPreimage g) ⁻¹' {y}) ≃ ↥(g ⁻¹' {(y : Y)}) := {
    toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
    invFun := fun x => ⟨⟨x.val, by
      change g x.val ∈ S
      rw [show g x.val = (y : Y) from x.property]
      exact y.property⟩, Subtype.ext x.property⟩
    left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
    right_inv := fun x => by apply Subtype.ext; rfl }
  exact ENat.card_congr e

/-- Excision of the actual finite branch-value set in a relatively compact
region with regular frontier gives an actual compact unbranched covering
of the original analytic degree. Disjoint target discs and the full source
preimage are constructed; regularity of the resulting core is proved. -/
theorem proper_holomorphic_compact_core_covering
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
      (∀ y : ↥(s : Set ℂ),
        ∃ O : ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}) → Set ℂ,
          (∀ a, IsOpen (O a) ∧ IsConnected (O a) ∧ (a : ℂ) ∈ O a ∧
            closure (O a) ⊆ U ∧ IsClosedTopologicalDisc (closure (O a)) ∧
            interior (closure (O a)) = O a ∧ TauCeti.IsJordanCurve (frontier (O a))) ∧
          Pairwise (fun a b => Disjoint (closure (O a)) (closure (O b))) ∧
          (U : Set ℂ) ∩ f ⁻¹' closedBall (y : ℂ) (r y) = ⋃ a, closure (O a) ∧
          (U : Set ℂ) ∩ f ⁻¹' ball (y : ℂ) (r y) = ⋃ a, O a ∧
          (U : Set ℂ) ∩ f ⁻¹' sphere (y : ℂ) (r y) = ⋃ a, frontier (O a)) ∧
      let K := closure Ω \ ⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)
      let C : Set V := (Subtype.val : V → ℂ) ⁻¹' K
      let p := C.restrictPreimage (hm.restrict f U V)
      IsCompact K ∧ K ⊆ V ∧ Disjoint K (planeCriticalValues f U) ∧
        IsCompact ((U : Set ℂ) ∩ f ⁻¹' K) ∧
        IsCoveringMap p ∧ IsProperMap p ∧
        ∀ y : C, ENat.card (p ⁻¹' {y}) = (d : ℕ∞) := by
  classical
  obtain ⟨s, hs, hsΩ⟩ := finite_critical_values_inside_regular_frontier
    U V hm hf hp ho Ω hΩ hΩc hΩV hreg
  obtain ⟨r, hr, hrΩ, hdis, hmodels⟩ := proper_holomorphic_finite_disc_decompositions
    U V hm hf hp ho Ω hΩ (subset_closure.trans hΩV) s hsΩ
  obtain ⟨d, hd, hdeg, hcovreg, hsheets⟩ :=
    exists_regular_covering_degree_of_proper_open U V hm hf hp ho
  let K := closure Ω \ ⋃ y : ↥(s : Set ℂ), ball (y : ℂ) (r y)
  let C : Set V := (Subtype.val : V → ℂ) ⁻¹' K
  let g := hm.restrict f U V
  let p := C.restrictPreimage g
  have hK : IsCompact K := hΩc.diff (isOpen_iUnion (fun _ => isOpen_ball))
  have hKV : K ⊆ V := sdiff_subset.trans hΩV
  have hKreg : Disjoint K (planeCriticalValues f U) := by
    apply disjoint_left.mpr
    intro y hyK hycrit
    have hys : y ∈ (s : Set ℂ) := by
      rw [hs]
      exact ⟨hyK.1, hycrit⟩
    exact hyK.2 (mem_iUnion.mpr ⟨⟨y, hys⟩, mem_ball_self (hr ⟨y, hys⟩)⟩)
  have hCK : (Subtype.val : V → ℂ) '' C = K := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨⟨z, hKV hz⟩, hz, rfl⟩
  have hC : IsCompact C := IsEmbedding.subtypeVal.isCompact_iff.mpr (hCK.symm ▸ hK)
  have hcov : IsCoveringMap p := by
    apply IsCoveringMapOn.isCoveringMap_restrictPreimage
    apply plane_restriction_coveringOn_of_proper_regular U V hm hf hp ho C
    intro x hx hxd
    exact disjoint_left.mp hKreg hx ⟨x, ⟨x.property, hxd⟩, rfl⟩
  let : CompactSpace ↥(g ⁻¹' C) := isCompact_iff_compactSpace.mp (hp.isCompact_preimage hC)
  have hproper : IsProperMap p := hcov.continuous.isProperMap
  refine ⟨s, r, d, hs, hd, hr, hrΩ, hdis, hmodels, hK, hKV, hKreg,
    compact_plane_preimage_of_proper_restriction U V hm hp K hK hKV, hcov, hproper, ?_⟩
  intro y
  exact (encard_fibre_restrictPreimage g C y).trans
    (hsheets y.val (fun hy => disjoint_left.mp hKreg y.property hy))

end MCWDClassification