module
public import MCWDClassification.RegularAvoidingQTargetBothCellTraces
public import MCWDClassification.RegularPolygonalJordanNeighborhoodExistence
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1600000
namespace MCWDClassification

/-- Start from an ordinary regular finite-polygonal-Jordan target and
construct the stronger critically avoiding Ahlfors q-network. The input
cardinality>=2 is explicit; no compact-seed cardinality claim is made.
The SAME translated target retains its original boundary count, regularity,
and whole-cut incidence in BOTH actual simply connected cells. -/
theorem exists_regular_complex_domain_q_network_both_cell_traces
    {U K G N : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hG : IsOpen G) (hUG : closure U ⊆ G)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C) (hq : 2 ≤ s.card)
    (hreg : ∀ x ∈ sphereComplement U,∃ y ∈ sphereComplement G,
      y ∈ connectedComponentIn (sphereComplement U) x)
    (hN : N.Countable) :
    let e := EremenkosConjecture.complexPlaneHomeomorph.symm
    ∃ (Ω : Set Plane) (b T : Finset (Set Plane)),
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ K ⊆ e '' Ω ∧ closure (e '' Ω) ⊆ G ∧
      (∀ C ∈ b,TauCeti.IsJordanCurve C ∧ IsPolygonal C ∧ ∃ J : PolygonalCircle,J.carrier = C) ∧
      (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧ frontier Ω = ⋃ C ∈ b,C ∧
      b.card = s.card ∧ T.card = b.card ∧
      (∀ P ∈ T,∃ p ∈ frontier Ω,∃ q ∈ frontier Ω,p ≠ q ∧
        IsPolygonal P ∧ IsArcBetween P p q ∧ P \ {p,q} ⊆ Ω ∧
        P ∩ frontier Ω = {p,q} ∧ P ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧ IsClosed (⋃ P ∈ T,P) ∧
      Disjoint (e '' (frontier Ω ∪ ⋃ P ∈ T,P)) N ∧
      (∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x) ∧
      ∃ l ∈ Ω \ ⋃ P ∈ T,P,∃ v ∈ Ω \ ⋃ P ∈ T,P,
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) l ≠ connectedComponentIn (Ω \ ⋃ P ∈ T,P) v ∧
        connectedComponentIn (Ω \ ⋃ P ∈ T,P) '' (Ω \ ⋃ P ∈ T,P) =
          {connectedComponentIn (Ω \ ⋃ P ∈ T,P) l,connectedComponentIn (Ω \ ⋃ P ∈ T,P) v} ∧
        (∀ x ∈ Ω \ ⋃ P ∈ T,P,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ P ∈ T,P) x)) ∧
        ∀ P ∈ T,P ⊆ frontier (connectedComponentIn (Ω \ ⋃ P ∈ T,P) l) ∩
          frontier (connectedComponentIn (Ω \ ⋃ P ∈ T,P) v) := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let e := H.symm
  obtain ⟨t,ht,hJt,hdt,hFt⟩ := exists_finite_jordan_frontier_homeomorph H U s hJ hdis hfront
  have hPolyt : ∀ C ∈ t,∃ J : PolygonalCircle,J.carrier = C := by
    intro C hC
    rw [ht] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact hPoly D hD
  have hΩk : IsCompact (closure (H '' U)) := by
    rw [←H.image_closure]
    exact hUk.image H.continuous
  have hclG : closure (H '' U) ⊆ H '' G := by
    rw [←H.image_closure]
    exact image_mono hUG
  have hregNative : ∀ x ∈ sphereComplement (e '' (H '' U)),∃ y ∈ sphereComplement (e '' (H '' G)),
      y ∈ connectedComponentIn (sphereComplement (e '' (H '' U))) x := by
    rw [show e '' (H '' U) = U from H.symm_image_image U,
      show e '' (H '' G) = G from H.symm_image_image G]
    exact hreg
  have hcardt : t.card = s.card := by
    rw [ht]
    exact Finset.card_image_of_injOn H.injective.image_injective.injOn
  have hqt : 2 ≤ t.card := by rwa [hcardt]
  obtain ⟨a,Ω,b,T,_ha,_hΩ,_hb,hΩo,hΩc,hΩcl,hseed,hcont,hcardb,hJb,hdb,hFb,hcardT,
    hcuts,hpair,hclosed,hAvoid,hReg,hCells⟩ :=
    exists_regular_avoiding_polygonal_q_target_both_cell_traces e (H.isOpenMap _ hU)
      (hUc.image H H.continuous.continuousOn) hΩk (H.isOpenMap _ hG) hclG
      (hK.image H.continuous) (image_mono hKU) t hJt hPolyt hdt hFt hqt hregNative
      (hN.image H) (by norm_num : (0 : ℝ) < 1)
  have hseed' : K ⊆ e '' Ω := by
    intro z hz
    exact ⟨H z,hseed (mem_image_of_mem H hz),H.symm_apply_apply z⟩
  have hcont' : closure (e '' Ω) ⊆ G := by
    rw [←e.image_closure]
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hyx⟩ := hcont hx
    change H.symm x ∈ G
    rw [←hyx,H.symm_apply_apply]
    exact hy
  have hAvoid' : Disjoint (e '' (frontier Ω ∪ ⋃ P ∈ T,P)) N := by
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ hzN
    exact disjoint_left.mp hAvoid hx ⟨e x,hzN,H.apply_symm_apply x⟩
  have hReg' : ∀ x ∈ sphereComplement (e '' Ω),∃ y ∈ sphereComplement G,
      y ∈ connectedComponentIn (sphereComplement (e '' Ω)) x := by
    rw [show e '' (H '' G) = G from H.symm_image_image G] at hReg
    exact hReg
  exact ⟨Ω,b,T,hΩo,hΩc,hΩcl,hseed',hcont',hJb,hdb,hFb,hcardb.trans hcardt,hcardT,hcuts,hpair,hclosed,hAvoid',hReg',hCells⟩

end MCWDClassification

