module
public import MCWDClassification.CountableCarrierTranslations
public import MCWDClassification.PolygonalFiniteCarrierInterior
public import MCWDClassification.RegularJordanStrictHoleWitnesses
@[expose] public section
noncomputable section
open Set Function Schoenflies Metric
namespace MCWDClassification

/-- Jointly translate an ACTUAL regular Jordan target and its WHOLE finite
polygonal cut network off countably many forbidden points. The compact
seed, closure containment and actual spherical regularity are ALL retained.
Outside-ambient fixed hole witnesses are DERIVED from original regularity
and kept strictly inside the translated holes, not transported outside G. -/
theorem exists_small_regular_target_network_translation
    (e : Plane ≃ₜ ℂ) {Ω G K N : Set Plane}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hG : IsOpen G) (hclG : closure Ω ⊆ G) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hreg : ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x)
    (T : Finset (Set Plane)) (hT : ∀ P ∈ T,IsPolygonal P) (hN : N.Countable)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : Plane,‖a‖ < r ∧ K ⊆ (Homeomorph.addRight a) '' Ω ∧
      closure ((Homeomorph.addRight a) '' Ω) ⊆ G ∧
      Disjoint ((Homeomorph.addRight a) '' (frontier Ω ∪ ⋃ P ∈ T,P)) N ∧
      (∀ x ∈ sphereComplement (e '' ((Homeomorph.addRight a) '' Ω)),
        ∃ y ∈ sphereComplement (e '' G),
          y ∈ connectedComponentIn (sphereComplement (e '' ((Homeomorph.addRight a) '' Ω))) x) := by
  classical
  obtain ⟨D,hD,t,hts,_hDt,_hst,hCS,hfilled,hcell,_hcl,hfront',_hcard⟩ :=
    exists_bounded_jordan_domain_decomposition hΩ hΩc hΩk s hJ hdis hfront
  have hJt : ∀ C ∈ t,TauCeti.IsJordanCurve C := fun C hC => hJ C (hts hC)
  have hw := regular_jordan_cell_strict_hole_witnesses e (hJ D hD) t hJt hCS hfilled
    hcell hfront' hclG hreg
  let I := ↥(t : Set (Set Plane))
  let Q : I → Set Plane := fun i => inside i.val
  let w : I → Plane := fun i => (hw i.val i.property).choose
  have hwQ (i : I) : w i ∈ Q i := (hw i.val i.property).choose_spec.1
  have hwG (i : I) : w i ∉ G := (hw i.val i.property).choose_spec.2
  have hQo (i : I) : IsOpen (Q i) := (jordan_curve_isSeparating (hJt i.val i.property)).isOpen_inside
  obtain ⟨hA,hAI⟩ := finite_polygonal_boundary_cut_carrier_closed_empty_interior hΩ T hT
  obtain ⟨a,ha,hseed,hcont,havoid,hwRet⟩ :=
    exists_small_carrier_translation_preserving_seed_containment_and_witnesses hK hΩ hKΩ hΩk
      hG hclG hA hAI hN (Finset.univ : Finset I) Q w (fun i _ => hQo i) (fun i _ => hwQ i) hr
  refine ⟨a,ha,hseed,hcont,havoid,?_⟩
  apply transported_jordan_cell_regular_of_fixed_hole_witnesses e (Homeomorph.addRight a)
    (hJ D hD) t hJt hcell
  intro C hC
  let i : I := ⟨C,hC⟩
  exact ⟨w i,hwRet i (Finset.mem_univ i),hwG i⟩

end MCWDClassification
