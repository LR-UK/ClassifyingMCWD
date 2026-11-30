module
public import MCWDClassification.RegularComplexDomainQNetworkBothCellTraces
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
set_option maxHeartbeats 1600000
namespace MCWDClassification

/-- Select a stronger critically avoiding target from ordinary regular
complex target data, then express the SAME physical network in the actual
complex/indexed source interface. EVERY indexed cut is on BOTH actual cell
frontiers, and the original boundary count is preserved. -/
theorem exists_complex_indexed_regular_q_target_both_cell_traces
    {U K G N : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (hG : IsOpen G) (hUG : closure U ⊆ G)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (s₀ : Finset (Set ℂ)) (hJ : ∀ C ∈ s₀,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s₀,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (hdis : ∀ C ∈ s₀,∀ D ∈ s₀,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s₀,C) (hq : 2 ≤ s₀.card)
    (hreg : ∀ x ∈ sphereComplement U,∃ y ∈ sphereComplement G,
      y ∈ connectedComponentIn (sphereComplement U) x)
    (hN : N.Countable) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∃ (Ω : Set ℂ) (s : Finset (Set ℂ)) (T : Finset (Set Plane))
      (A : T → Set ℂ) (p q : T → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ IsCompact (closure Ω) ∧ K ⊆ Ω ∧ closure Ω ⊆ G ∧
      (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
      (∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D) ∧ frontier Ω = ⋃ C ∈ s,C ∧
      s.card = s₀.card ∧ T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
      (∀ i,A i ⊆ closure Ω) ∧
      (∀ i,IsPolygonal (H '' A i)) ∧
      (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
      (∀ i,p i ≠ q i ∧ p i ∈ frontier Ω ∧ q i ∈ frontier Ω) ∧
      (∀ i,A i \ {p i,q i} ⊆ Ω) ∧
      (∀ i,A i ∩ frontier Ω = {p i,q i}) ∧
      Pairwise (Disjoint on A) ∧ Disjoint (frontier Ω ∪ ⋃ i,A i) N ∧
      (∀ x ∈ sphereComplement Ω,∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement Ω) x) ∧
      ∃ l ∈ Ω \ ⋃ i,A i,∃ r ∈ Ω \ ⋃ i,A i,
        connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) r ∧
        connectedComponentIn (Ω \ ⋃ i,A i) '' (Ω \ ⋃ i,A i) =
          {connectedComponentIn (Ω \ ⋃ i,A i) l,connectedComponentIn (Ω \ ⋃ i,A i) r} ∧
        (∀ x ∈ Ω \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (Ω \ ⋃ i,A i) x)) ∧
        ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
          frontier (connectedComponentIn (Ω \ ⋃ i,A i) r) := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let e := H.symm
  obtain ⟨V,b,T,hVo,hVc,hVk,hKV,hVG,hJb,hdb,hFb,hcardb,hcard,hgeom,hpair,_hclosed,havoid,hreg,
    l,hl,r,hr,hne,hcover,hsim,htrace⟩ :=
    exists_regular_complex_domain_q_network_both_cell_traces hU hUc hUk hG hUG hK hKU
      s₀ hJ hPoly hdis hfront hq hreg hN
  let Ω := e '' V
  obtain ⟨s,hs,hJs,hds,hFs⟩ := exists_finite_jordan_frontier_homeomorph e V b
    (fun C hC => (hJb C hC).1) hdb hFb
  have hcircle : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C := by
    intro C hC
    rw [hs] at hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    have he : H '' (e '' D) = D := H.symm.symm_image_image D
    rw [he]
    exact (hJb D hD).2.2
  have hchoice (i : T) : ∃ p ∈ frontier V,∃ q ∈ frontier V,p ≠ q ∧
      IsPolygonal i.val ∧ IsArcBetween i.val p q ∧ i.val \ {p,q} ⊆ V ∧
      i.val ∩ frontier V = {p,q} ∧ i.val ⊆ closure V := hgeom i.val i.property
  choose pn hpn qn hqn hneq hpoly harc hinter hmeet hcl using hchoice
  let A : T → Set ℂ := fun i => e '' i.val
  let p : T → ℂ := fun i => e (pn i)
  let q : T → ℂ := fun i => e (qn i)
  have hphysical (i : T) : H '' A i = i.val := by
    change H '' (H.symm '' i.val) = i.val
    exact H.symm.symm_image_image i.val
  have hAiΩ (i : T) : A i ⊆ closure Ω := by
    change e '' i.val ⊆ closure (e '' V)
    rw [←e.image_closure]
    exact image_mono (hcl i)
  have hEnds (i : T) : p i ≠ q i ∧ p i ∈ frontier Ω ∧ q i ∈ frontier Ω := by
    refine ⟨e.injective.ne (hneq i),?_,?_⟩
    · rw [show Ω = e '' V from rfl,←e.image_frontier]
      exact mem_image_of_mem e (hpn i)
    · rw [show Ω = e '' V from rfl,←e.image_frontier]
      exact mem_image_of_mem e (hqn i)
  have hInside (i : T) : A i \ {p i,q i} ⊆ Ω := by
    change (e '' i.val) \ {e (pn i),e (qn i)} ⊆ e '' V
    rw [←image_pair,←image_sdiff e.injective]
    exact image_mono (hinter i)
  have hMeet (i : T) : A i ∩ frontier Ω = {p i,q i} := by
    change e '' i.val ∩ frontier (e '' V) = {e (pn i),e (qn i)}
    rw [←e.image_frontier,←image_inter e.injective,hmeet i,image_pair]
  have hApair : Pairwise (Disjoint on A) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have he : y = x := e.injective hyx
    subst y
    exact disjoint_left.mp (hpair i.val i.property j.val j.property
      (fun heq => hij (Subtype.ext heq))) hx hy
  have hAU : (⋃ i : T,A i) = e '' (⋃ P ∈ T,P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hz
      exact mem_image_of_mem e (mem_iUnion₂.mpr ⟨i.val,i.property,hx⟩)
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨P,hP,hxP⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨P,hP⟩,mem_image_of_mem e hxP⟩
  have hNet : frontier Ω ∪ ⋃ i : T,A i = e '' (frontier V ∪ ⋃ P ∈ T,P) := by
    rw [image_union,e.image_frontier,←hAU]
  have hAvoid : Disjoint (frontier Ω ∪ ⋃ i : T,A i) N := by
    rw [hNet]
    exact havoid
  have hRem : e '' (V \ ⋃ P ∈ T,P) = Ω \ ⋃ i : T,A i := by
    rw [image_sdiff e.injective,←hAU]
  have htop := homeomorph_transport_two_simply_connected_components e hl hr hne hcover hsim
  rw [hRem] at htop
  have hΩk : IsCompact (closure Ω) := by
    rw [show Ω = e '' V from rfl,←e.image_closure]
    exact hVk.image e.continuous
  have hcards : T.card = s.card := by
    rw [hs,Finset.card_image_of_injOn e.injective.image_injective.injOn]
    exact hcard
  have hcardOrig : s.card = s₀.card := by
    rw [hs,Finset.card_image_of_injOn e.injective.image_injective.injOn]
    exact hcardb
  refine ⟨Ω,s,T,A,p,q,e.isOpenMap _ hVo,hVc.image e e.continuous.continuousOn,hΩk,hKV,hVG,
    hJs,hcircle,hds,hFs,hcardOrig,hcards,hphysical,hAiΩ,?_,?_,hEnds,hInside,hMeet,hApair,hAvoid,hreg,?_⟩
  · intro i
    rw [hphysical]
    exact hpoly i
  · intro i
    change IsArcBetween (H '' A i) (H (H.symm (pn i))) (H (H.symm (qn i)))
    rw [hphysical,H.apply_symm_apply,H.apply_symm_apply]
    exact harc i
  · refine ⟨e l,htop.1,e r,htop.2.1,htop.2.2.1,htop.2.2.2.1,htop.2.2.2.2,?_⟩
    intro i
    have hh := homeomorph_transport_two_component_frontier_trace e hl hr (htrace i.val i.property)
    rw [hRem] at hh
    exact hh

end MCWDClassification


