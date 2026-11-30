module
public import MCWDClassification.RegularPolygonalNetworkTranslations
public import MCWDClassification.OriginalPolygonalQCutBothCellTraces
public import MCWDClassification.ComponentFrontierTraceHomeomorphTransport
public import MCWDClassification.PolygonalCutFamilyTranslationGeometry
public import MCWDClassification.PolygonalCirclePredicates
public import MCWDClassification.PolygonalJordanNeighborhoodExistence
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1600000
namespace MCWDClassification

/-- Stronger actual Ahlfors target selection WITH EVERY cut incident to BOTH
actual cells. A constructed global Jordan seam derives the incidence; it is
preserved under joint critical-avoiding translation. Actual target selection: construct q disjoint proper polygonal
cuts and two simply connected cells, then jointly translate the SAME
boundary/cut network to avoid EVERY point of a prescribed countable set.
Compact seed, ambient containment and actual spherical regularity all
survive. No target cut system, critical avoidance, cell classification or
regularity preservation is supplied as an assumption. -/
theorem exists_regular_avoiding_polygonal_q_target_both_cell_traces
    (e : Plane ≃ₜ ℂ) {Ω G K N : Set Plane}
    (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (hG : IsOpen G) (hclG : closure Ω ⊆ G) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C) (hq : 2 ≤ s.card)
    (hreg : ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement (e '' G),
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x)
    (hN : N.Countable) {r : ℝ} (hr : 0 < r) :
    ∃ (a : Plane) (V : Set Plane) (b T : Finset (Set Plane)),
      ‖a‖ < r ∧ V = (Homeomorph.addRight a) '' Ω ∧
      b = s.image (fun C => (Homeomorph.addRight a) '' C) ∧
      IsOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧ K ⊆ V ∧ closure V ⊆ G ∧
      b.card = s.card ∧ (∀ C ∈ b,TauCeti.IsJordanCurve C ∧ IsPolygonal C ∧
        ∃ J : PolygonalCircle,J.carrier = C) ∧
      (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧ frontier V = ⋃ C ∈ b,C ∧
      T.card = b.card ∧
      (∀ P ∈ T,∃ p ∈ frontier V,∃ q ∈ frontier V,p ≠ q ∧
        IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ V ∧
        P ∩ frontier V = {p,q} ∧ P ⊆ closure V) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧ IsClosed (⋃ P ∈ T,P) ∧
      Disjoint (frontier V ∪ ⋃ P ∈ T,P) N ∧
      (∀ x ∈ sphereComplement (e '' V),∃ y ∈ sphereComplement (e '' G),
        y ∈ connectedComponentIn (sphereComplement (e '' V)) x) ∧
      ∃ l ∈ V \ ⋃ P ∈ T,P,∃ v ∈ V \ ⋃ P ∈ T,P,
        connectedComponentIn (V \ ⋃ P ∈ T,P) l ≠ connectedComponentIn (V \ ⋃ P ∈ T,P) v ∧
        connectedComponentIn (V \ ⋃ P ∈ T,P) '' (V \ ⋃ P ∈ T,P) =
          {connectedComponentIn (V \ ⋃ P ∈ T,P) l,connectedComponentIn (V \ ⋃ P ∈ T,P) v} ∧
        (∀ x ∈ V \ ⋃ P ∈ T,P,IsSimplyConnected (connectedComponentIn (V \ ⋃ P ∈ T,P) x)) ∧
        ∀ P ∈ T,P ⊆ frontier (connectedComponentIn (V \ ⋃ P ∈ T,P) l) ∩
          frontier (connectedComponentIn (V \ ⋃ P ∈ T,P) v) := by
  classical
  obtain ⟨T,_J,hcard,hgeom,hpair,_hclosed,_hJordan,_hCuts,_hSeam,l,hl,v,hv,_hL,_hR,hne,hcover,hsim,htrace⟩ :=
    exists_original_polygonal_q_cuts_both_cell_traces hΩ hΩc hΩk s hJ hPoly hdis hfront hq
  have hTpoly : ∀ P ∈ T,IsPolygonal P := by
    intro P hP
    obtain ⟨p,_,q,_,_,hpol,_⟩ := hgeom P hP
    exact hpol
  obtain ⟨a,ha,hseed,hcont,havoid,hreg'⟩ := exists_small_regular_target_network_translation
    e hΩ hΩc hΩk hG hclG hK hKΩ s hJ hdis hfront hreg T hTpoly hN hr
  let H : Plane ≃ₜ Plane := Homeomorph.addRight a
  let V := H '' Ω
  let T' := T.image (fun P => H '' P)
  obtain ⟨b,hb,hJb,hdb,hFb⟩ := exists_finite_jordan_frontier_homeomorph H Ω s hJ hdis hfront
  have hcardb : b.card = s.card := by
    rw [hb]
    exact Finset.card_image_of_injOn H.injective.image_injective.injOn
  have hpolyB : ∀ C ∈ b,IsPolygonal C := by
    intro C hC
    rw [hb] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨J,hJC⟩ := hPoly D hD
    have hd : IsPolygonal D := hJC ▸ isPolygonal_polygonalCircle J
    exact isPolygonal_image_addRight hd a
  have hCircleB : ∀ C ∈ b,∃ J : PolygonalCircle,J.carrier = C := by
    intro C hC
    rw [hb] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact exists_polygonalCircle_image_addRight (hPoly D hD) a
  obtain ⟨hcardT,hgeom',hpair',hclosed',hrem⟩ := polygonal_cut_family_translation_geometry T hgeom hpair a
  have hcarrier : frontier V ∪ ⋃ P ∈ T',P = H '' (frontier Ω ∪ ⋃ P ∈ T,P) := by
    rw [image_union,H.image_frontier,homeomorph_finite_family_union_image H T]
  have havoid' : Disjoint (frontier V ∪ ⋃ P ∈ T',P) N := by
    rw [hcarrier]
    exact havoid
  have htop := homeomorph_transport_two_simply_connected_components H hl hv hne hcover hsim
  rw [hrem] at htop
  have hVk : IsCompact (closure V) := by
    rw [show V = H '' Ω from rfl,←H.image_closure]
    exact hΩk.image H.continuous
  refine ⟨a,V,b,T',ha,rfl,hb,H.isOpenMap _ hΩ,hΩc.image H H.continuous.continuousOn,
    hVk,hseed,hcont,hcardb,(fun C hC => ⟨hJb C hC,hpolyB C hC,hCircleB C hC⟩),hdb,hFb,?_,
    hgeom',hpair',hclosed',havoid',hreg',?_⟩
  · exact hcardT.trans (hcard.trans hcardb.symm)
  · refine ⟨H l,htop.1,H v,htop.2.1,htop.2.2.1,htop.2.2.2.1,htop.2.2.2.2,?_⟩
    intro Q hQ
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    have hh := homeomorph_transport_two_component_frontier_trace H hl hv (htrace P hP)
    rw [hrem] at hh
    exact hh

end MCWDClassification
