module
public import MCWDClassification.RegularCountableAvoidingPolygonalQTarget
public import MCWDClassification.RegularPolygonalJordanNeighborhoodExistence
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1600000
namespace MCWDClassification

/-- Starting ONLY with a compact connected seed in the open ambient
complex domain, construct the actual regular polygonal target, q proper
disjoint polygonal cuts and TWO simply connected cells, with the ENTIRE
physical boundary/cut network avoiding the prescribed countable set.
The existing regular-neighbourhood construction supplies the initial
target; no Jordan frontier, cut family or regularity premise is required. -/
theorem exists_regular_polygonal_q_target_in_open_complex_domain
    {K G N : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hG : IsOpen G) (hKG : K ⊆ G) (hN : N.Countable) :
    let e := EremenkosConjecture.complexPlaneHomeomorph.symm
    ∃ (Ω : Set Plane) (b T : Finset (Set Plane)),
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ K ⊆ e '' Ω ∧ closure (e '' Ω) ⊆ G ∧
      (∀ C ∈ b,TauCeti.IsJordanCurve C ∧ IsPolygonal C ∧ ∃ J : PolygonalCircle,J.carrier = C) ∧
      (∀ C ∈ b,∀ D ∈ b,C ≠ D → Disjoint C D) ∧ frontier Ω = ⋃ C ∈ b,C ∧
      T.card = b.card ∧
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
        ∀ x ∈ Ω \ ⋃ P ∈ T,P,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ P ∈ T,P) x) := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let e := H.symm
  obtain ⟨U,s,hU,hUc,hUk,hKU,hUG,hJ,hdis,hfront,_havoid,hreg,hPoly⟩ :=
    exists_regular_polygonal_jordan_neighbourhood_avoiding_countable hK hKc hG hKG hN
  obtain ⟨t,ht,hJt,hdt,hFt⟩ := exists_finite_jordan_frontier_homeomorph H U s hJ hdis hfront
  have hPolyt : ∀ C ∈ t,∃ J : PolygonalCircle,J.carrier = C := by
    intro C hC
    rw [ht] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    exact (hPoly D hD).2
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
  obtain ⟨a,Ω,b,T,_ha,_hΩ,_hb,hΩo,hΩc,hΩcl,hseed,hcont,_hcardb,hJb,hdb,hFb,hcardT,
    hcuts,hpair,hclosed,hAvoid,hReg,hCells⟩ :=
    exists_regular_countable_avoiding_polygonal_q_target e (H.isOpenMap _ hU)
      (hUc.image H H.continuous.continuousOn) hΩk (H.isOpenMap _ hG) hclG
      (hK.image H.continuous) (image_mono hKU) t hJt hPolyt hdt hFt hregNative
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
  exact ⟨Ω,b,T,hΩo,hΩc,hΩcl,hseed',hcont',hJb,hdb,hFb,hcardT,hcuts,hpair,hclosed,hAvoid',hReg',hCells⟩

end MCWDClassification

