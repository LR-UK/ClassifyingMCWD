module
public import MCWDClassification.CountableBoundaryTranslations
@[expose] public section
noncomputable section
open Set Metric Topology
namespace MCWDClassification
variable {E : Type*} [NormedAddCommGroup E]

/-- The existing Baire boundary-translation argument applies to ANY actual
closed empty-interior carrier, hence jointly to a finite polygonal target
boundary and its whole cut network. No avoidance conclusion assumed. -/
theorem exists_small_translation_closed_carrier_avoiding_countable [BaireSpace E]
    {A N : Set E} (hA : IsClosed A) (hAI : interior A = ∅)
    (hN : N.Countable) {r : ℝ} (hr : 0 < r) :
    ∃ a : E,‖a‖ < r ∧ Disjoint ((Homeomorph.addRight a) '' A) N := by
  classical
  let : Countable N := hN.to_subtype
  let H : N → E ≃ₜ E := fun p => (Homeomorph.neg E).trans (Homeomorph.addLeft (p : E))
  let F : N → Set E := fun p => (H p) '' A
  have hclosed (p : N) : IsClosed (F p) := (H p).isClosedMap _ hA
  have hdense (p : N) : Dense (F p)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    change interior ((H p) '' A) = ∅
    rw [←(H p).image_interior,hAI,image_empty]
  have hd : Dense (⋂ p : N,(F p)ᶜ) :=
    dense_iInter_of_isOpen (fun p => (hclosed p).isOpen_compl) hdense
  obtain ⟨a,ha,haF⟩ := hd.inter_open_nonempty (ball (0 : E) r) isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨a,mem_ball_zero_iff.mp ha,disjoint_left.mpr ?_⟩
  intro p hp hpN
  obtain ⟨z,hz,hza⟩ := hp
  apply mem_iInter.mp haF ⟨p,hpN⟩
  refine ⟨z,hz,?_⟩
  change p + -z = a
  change z + a = p at hza
  rw [←hza]
  abel

/-- Finitely many fixed points remain inside their SAME translated open
regions for EVERY sufficiently small translation. This is the literal
hole-witness retention needed before choosing a regular target. -/
theorem exists_translation_radius_preserving_finite_open_witnesses
    {ι : Type*} (t : Finset ι) (Q : ι → Set E) (w : ι → E)
    (hQ : ∀ i ∈ t,IsOpen (Q i)) (hw : ∀ i ∈ t,w i ∈ Q i) :
    ∃ ε : ℝ,0 < ε ∧ ∀ a : E,‖a‖ < ε → ∀ i ∈ t,w i ∈ (Homeomorph.addRight a) '' Q i := by
  let W : Set E := ⋂ i ∈ t,{a | w i - a ∈ Q i}
  have hW : IsOpen W := isOpen_biInter_finset
    (fun i hi => (hQ i hi).preimage (continuous_const.sub continuous_id))
  have h0 : (0 : E) ∈ W := by
    apply mem_iInter₂.mpr
    intro i hi
    simpa only [mem_ofPred_eq,sub_zero] using hw i hi
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  refine ⟨ε,hε,?_⟩
  intro a ha i hi
  have hWi := mem_iInter₂.mp (hball (mem_ball_zero_iff.mpr ha)) i hi
  refine ⟨w i - a,hWi,?_⟩
  change w i - a + a = w i
  abel

/-- Joint countable avoidance for the SAME translated whole carrier,
with compact seed, relatively compact ambient containment and ALL finite
fixed hole witnesses retained. No regularity or avoidance premise is
inserted: the translation and positive scale are chosen by Baire. -/
theorem exists_small_carrier_translation_preserving_seed_containment_and_witnesses [BaireSpace E]
    {K U G A N : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUc : IsCompact (closure U)) (hG : IsOpen G) (hUG : closure U ⊆ G)
    (hA : IsClosed A) (hAI : interior A = ∅) (hN : N.Countable)
    {ι : Type*} (t : Finset ι) (Q : ι → Set E) (w : ι → E)
    (hQ : ∀ i ∈ t,IsOpen (Q i)) (hw : ∀ i ∈ t,w i ∈ Q i)
    {r : ℝ} (hr : 0 < r) :
    ∃ a : E,‖a‖ < r ∧ K ⊆ (Homeomorph.addRight a) '' U ∧
      closure ((Homeomorph.addRight a) '' U) ⊆ G ∧
      Disjoint ((Homeomorph.addRight a) '' A) N ∧
      ∀ i ∈ t,w i ∈ (Homeomorph.addRight a) '' Q i := by
  obtain ⟨ε,hε,hεK⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨δ,hδ,hδG⟩ := hUc.exists_thickening_subset_open hG hUG
  obtain ⟨η,hη,hηW⟩ := exists_translation_radius_preserving_finite_open_witnesses t Q w hQ hw
  obtain ⟨a,ha,havoid⟩ := exists_small_translation_closed_carrier_avoiding_countable hA hAI hN
    (lt_min hr (lt_min hε (lt_min hδ hη)))
  have haR : ‖a‖ < r := lt_of_lt_of_le ha (min_le_left _ _)
  have haε : ‖a‖ < ε := lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _))
  have haδ : ‖a‖ < δ := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haη : ‖a‖ < η := lt_of_lt_of_le ha
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨a,haR,?_,?_,havoid,hηW a haη⟩
  · intro z hz
    refine ⟨z-a,hεK (mem_thickening_iff.mpr ⟨z,hz,?_⟩),?_⟩
    · simpa [dist_eq_norm] using haε
    · change z-a+a=z
      abel
  · rw [←(Homeomorph.addRight a).image_closure]
    rintro z ⟨v,hv,rfl⟩
    apply hδG
    refine mem_thickening_iff.mpr ⟨v,hv,?_⟩
    simpa [dist_eq_norm] using haδ

end MCWDClassification

