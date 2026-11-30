module
public import MCWDClassification.CoveringPathConnectedFamilyCounts
public import MCWDClassification.ProperHolomorphicRegularCovering
public import TauCeti.Topology.JordanCurve.Basic

@[expose] public section
open Set Function Topology
noncomputable section
namespace MCWDClassification

/-- The actual full inverse image of a finite regular Jordan family has
at most `d` times as many connected components as target curves. The sheet
count is supplied by the already proved analytic weighted degree, and its
transport through both actual subtype restrictions is proved explicitly. -/
theorem proper_holomorphic_boundary_components_le_degree
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C) (hCV : ∀ C ∈ s, C ⊆ V)
    (hreg : ∀ z ∈ U, f z ∈ ⋃ C ∈ s, C → deriv f z ≠ 0)
    (d : ℕ) (hd : ∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) :
    ENat.card (ConnectedComponents ↥((U : Set ℂ) ∩ f ⁻¹' (⋃ C ∈ s, C))) ≤
      ((d * s.card : ℕ) : ℕ∞) := by
  classical
  let g : U → V := hm.restrict f U V
  let B : Set ℂ := ⋃ C ∈ s, C
  let T : Set V := (Subtype.val : V → ℂ) ⁻¹' B
  let P : Set ℂ := (U : Set ℂ) ∩ f ⁻¹' B
  let J := ↥(s : Set (Set ℂ))
  let e : P ≃ₜ ↥(g ⁻¹' T) := {
    toFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
    invFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let q : P → T := fun z => ⟨⟨f z, hm z.property.1⟩, z.property.2⟩
  have hqc : IsCoveringMap q := by
    have hg : IsCoveringMap (T.restrictPreimage g) :=
      (plane_restriction_coveringOn_of_proper_regular U V hm hf hp ho T
        (fun z hz => hreg z z.property hz)).isCoveringMap_restrictPreimage
    exact hg.comp_homeomorph e
  let k (C : J) : C.val → T := fun z =>
    ⟨⟨z.val, hCV C C.property z.property⟩, mem_iUnion₂.mpr ⟨C, C.property, z.property⟩⟩
  let S : J → Set T := fun C => {z | z.val.val ∈ C.val}
  have hSp (C : J) : IsPathConnected (S C) := by
    let : PathConnectedSpace C.val := isPathConnected_iff_pathConnectedSpace.mp
      (hJ C C.property).isPathConnected
    have hk : Continuous (k C) := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hr : range (k C) = S C := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact w.property
      · intro hz
        exact ⟨⟨z.val.val, hz⟩, Subtype.ext (Subtype.ext rfl)⟩
    rw [← hr]
    exact isPathConnected_range hk
  have hcover (z : T) : ∃ C : J, z ∈ S C := by
    obtain ⟨C, hCs, hzC⟩ := mem_iUnion₂.mp z.property
    exact ⟨⟨C, hCs⟩, hzC⟩
  choose c hc using fun C : J => (hJ C C.property).nonempty
  let y : J → T := fun C => k C ⟨c C, hc C⟩
  have hy (C : J) : y C ∈ S C := hc C
  let E (C : J) : ↥(q ⁻¹' {y C}) ≃ ↥(g ⁻¹' {(y C).val}) := {
    toFun := fun z => ⟨⟨z.val.val, z.val.property.1⟩, congrArg Subtype.val z.property⟩
    invFun := fun z => ⟨⟨z.val.val, z.val.property, by
      change f (z.val : ℂ) ∈ B
      rw [show f (z.val : ℂ) = (y C).val.val from congrArg Subtype.val z.property]
      exact (y C).property⟩, Subtype.ext z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let finG : ∀ C : J, Finite ↥(g ⁻¹' {(y C).val}) := fun C =>
    (finite_fibre_of_proper_open_holomorphic (X := U) (Y := V) hp ho
      (plane_restriction_mdifferentiable U V hm hf) (y C).val).to_subtype
  let finQ : ∀ C : J, Finite ↥(q ⁻¹' {y C}) := fun C => Finite.of_equiv _ (E C).symm
  have hdegree (C : J) : Nat.card ↥(q ⁻¹' {y C}) = d := by
    have hregular : (y C).val.val ∉ planeCriticalValues f U := by
      rintro ⟨z, ⟨hzU, hzd⟩, hzy⟩
      have hzB : f z ∈ B := hzy.symm ▸ (y C).property
      exact hreg z hzU hzB hzd
    have hcard : ENat.card (g ⁻¹' {(y C).val}) = (d : ℕ∞) :=
      (restriction_fibre_card_eq_fibreMultiplicity_of_regular U V hm hf hp ho
        (y C).val hregular).trans (hd (y C).val)
    let := Fintype.ofFinite ↥(g ⁻¹' {(y C).val})
    rw [Nat.card_congr (E C)]
    have ht := congrArg ENat.toNat hcard
    simpa [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card, Set.ncard_def] using ht
  obtain ⟨hfinite, hbound⟩ := covering_components_bound_of_pathConnected_cover
    q hqc S hSp hcover y hy d hdegree
  let := hfinite
  let := Fintype.ofFinite (ConnectedComponents P)
  have hcast : ENat.card (ConnectedComponents P) ≤ ((d * Nat.card J : ℕ) : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by simpa only [Nat.card_eq_fintype_card] using hbound)
  simpa [J, Nat.card_eq_fintype_card] using hcast

end MCWDClassification
