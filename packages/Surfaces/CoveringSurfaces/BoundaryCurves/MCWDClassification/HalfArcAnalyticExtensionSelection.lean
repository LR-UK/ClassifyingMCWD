module
public import MCWDClassification.FiniteClosedPartitionConnected
public import MCWDClassification.FinitePhysicalAnalyticGermDeduplication
public import MCWDClassification.TopologicalFiniteStarLocalOpenArcs
public import MCWDClassification.EmbeddedHalfArcGermRestriction
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- An actual embedded half-arc in a finite compact analytic full-curve
cover must choose ONE analytic extension germ at its endpoint. Connectedness
of the punctured parameter interval, finite analytic coincidence/isolation,
and the original compact closed pieces derive that choice. The half-arc
itself need not have an analytic parameter. -/
theorem half_arc_eventually_in_one_analytic_extension
    {ι : Type*} [Fintype ι] (K : Set ℂ) (S : ι → Set ℂ) (p : ℂ) (_hpK : p ∈ K)
    (hcover : K ⊆ ⋃ i,S i) (hcompact : ∀ i,IsCompact (K ∩ S i))
    (hregular : ∀ i,∀ z ∈ K ∩ S i,FunctionTheory.HasRegularAnalyticArcAt (S i) z)
    (γ : ℝ → ℂ) (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hzero : γ 0 = p) (hγK : γ '' Icc 0 1 ⊆ K) :
    ∃ i,p ∈ K ∩ S i ∧ (∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → z ∈ S i) := by
  classical
  let I := {i : ι // p ∈ K ∩ S i}
  have hactive : ∀ i : I,FunctionTheory.HasRegularAnalyticArcAt (S i.val) p :=
    fun i => hregular i.val p i.property
  obtain ⟨U,hU,hpU,F,hFcover,hF,hlabel,hpair⟩ :=
    finite_regular_analytic_germs_distinct_physical_carriers (fun i : I => S i.val) p hactive
  choose j hj using (fun B : F => (hF B B.property).2.2.2)
  let bad : Set ℂ := ⋃ i : {i : ι // p ∉ K ∩ S i},K ∩ S i.val
  have hbad : IsClosed bad := isClosed_iUnion_of_finite (fun i => (hcompact i.val).isClosed)
  have hpbad : p ∉ bad := by
    intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact i.property hi
  let V := U ∩ badᶜ
  have hV : IsOpen V := hU.inter hbad.isOpen_compl
  have hpV : p ∈ V := ⟨hpU,hpbad⟩
  have hshortcover : (γ '' Icc 0 1) ∩ V ⊆ ⋃ _ : Unit,γ '' Icc 0 1 := by
    intro z hz
    exact mem_iUnion.mpr ⟨(),hz.1⟩
  obtain ⟨a,M,ha,_,_,_,_⟩ := finite_embedded_star_initial_windows
    (γ '' Icc 0 1) (fun _ : Unit => γ) p (fun _ => hc) (fun _ => hi)
    (fun _ => hzero) V hV hpV hshortcover
  let b := a ()
  have hb : 0 < b := (ha ()).1
  have hb1 : b < 1 := (ha ()).2.1
  have hsmall : γ '' Icc 0 b ⊆ V := (ha ()).2.2
  let D := Ioo (0 : ℝ) b
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let : Nonempty D := ⟨⟨b/2,half_pos hb,half_lt_self hb⟩⟩
  let u : D → ℂ := fun t => γ t
  have hu : Continuous u := (hc.mono (show D ⊆ Icc (0 : ℝ) 1 from
    fun t ht => ⟨ht.1.le,ht.2.le.trans hb1.le⟩)).domRestrict
  let P : F → Set D := fun B => u ⁻¹' (K ∩ S (j B).val)
  have hPclosed (B : F) : IsClosed (P B) := (hcompact (j B).val).isClosed.preimage hu
  have hPu (t : D) : u t ∈ U := (hsmall ⟨t,⟨t.property.1.le,t.property.2.le⟩,rfl⟩).1
  have hPK (t : D) : u t ∈ K := hγK ⟨t,⟨t.property.1.le,t.property.2.le.trans hb1.le⟩,rfl⟩
  have hPpair (B C : F) (hne : B ≠ C) : Disjoint (P B) (P C) := by
    apply disjoint_left.mpr
    intro t htB htC
    have hB : u t ∈ B.val := (hj B).symm ▸ ⟨hPu t,htB.2⟩
    have hC : u t ∈ C.val := (hj C).symm ▸ ⟨hPu t,htC.2⟩
    have htp : u t = p := mem_singleton_iff.mp (hpair B B.property C C.property
      (fun h => hne (Subtype.ext h)) ⟨hB,hC⟩)
    have ht0 := hi ⟨t.property.1.le,t.property.2.le.trans hb1.le⟩
      (left_mem_Icc.mpr zero_le_one) (htp.trans hzero.symm)
    exact t.property.1.ne' ht0
  have hPcover : (⋃ B : F,P B) = univ := by
    apply eq_univ_iff_forall.mpr
    intro t
    obtain ⟨i,hti⟩ := mem_iUnion.mp (hcover (hPK t))
    have hip : p ∈ K ∩ S i := by
      by_contra h
      exact (hsmall ⟨t,⟨t.property.1.le,t.property.2.le⟩,rfl⟩).2
        (mem_iUnion.mpr ⟨⟨i,h⟩,hPK t,hti⟩)
    let B : F := ⟨U ∩ S i,hlabel ⟨i,hip⟩⟩
    have htB : u t ∈ B.val := ⟨hPu t,hti⟩
    exact mem_iUnion.mpr ⟨B,hPK t,(hj B ▸ htB).2⟩
  obtain ⟨B,hBP⟩ := exists_univ_of_finite_disjoint_closed_cover P hPclosed hPpair hPcover
  refine ⟨(j B).val,(j B).property,?_⟩
  have hrestr := embedded_half_arc_initial_germ_eq γ p hc hi hzero (half_pos hb)
    ((half_lt_self hb).le.trans hb1.le)
  filter_upwards [hrestr] with z hz hzγ
  obtain ⟨t,ht,rfl⟩ := hz.mp hzγ
  by_cases ht0 : t = 0
  · simpa only [ht0,hzero] using (j B).property.2
  · have htD : t ∈ D := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2.trans_lt (half_lt_self hb)⟩
    have hmem : (⟨t,htD⟩ : D) ∈ P B := by rw [hBP];trivial
    exact hmem.2
end MCWDClassification
