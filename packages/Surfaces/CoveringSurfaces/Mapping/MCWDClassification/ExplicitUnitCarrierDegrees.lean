module
public import MCWDClassification.ExplicitUnitIncidenceDegree

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
attribute [local instance] Classical.propDecidable
namespace MCWDClassification

/-- At a designated vertex, membership in an actual carrier is equivalent
to being a drawn endpoint. The explicit open-edge identity excludes every
vertex from Ioo; no ambient interior(carrier) assertion is used. -/
theorem explicit_unit_arc_vertex_mem_iff_endpoint
    {K : Type*} (e : K → Plane) (hei : Injective e) (V A : Set K)
    (δ : ℝ → K) (d : ℝ → Plane)
    (hclosed : A = δ '' Icc 0 1) (hopen : A \ V = δ '' Ioo 0 1)
    (hmap : ∀ t,d t = e (δ t)) {p : K} (hpV : p ∈ V) :
    p ∈ A ↔ e p = d 0 ∨ e p = d 1 := by
  constructor
  · intro hpA
    obtain ⟨t,ht,htp⟩ := hclosed ▸ hpA
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by
      intro hti
      have hpO : p ∈ A \ V := by rw [hopen];exact ⟨t,hti,htp⟩
      exact hpO.2 hpV
    have hends : t = 0 ∨ t = 1 := by
      rcases ht with ⟨h0,h1⟩
      simp only [mem_Ioo,not_and_or,not_lt] at hnot
      rcases hnot with hn | hn <;> [left;right] <;> linarith
    rcases hends with rfl | rfl
    · left;rw [hmap 0,htp]
    · right;rw [hmap 1,htp]
  · intro hp
    rcases hp with hp0 | hp1
    · have heq : p = δ 0 := hei (hp0.trans (hmap 0))
      rw [hclosed]
      exact ⟨0,⟨le_rfl,zero_le_one⟩,heq.symm⟩
    · have heq : p = δ 1 := hei (hp1.trans (hmap 1))
      rw [hclosed]
      exact ⟨1,⟨zero_le_one,le_rfl⟩,heq.symm⟩

/-- Exact endpoint incidence plus the actual unit parametrizations makes
the graph degree equal the count of actual incident CARRIERS. -/
theorem degree_eq_incident_carrier_count_of_explicit_unit_arcs
    {K : Type*} [TopologicalSpace K] (e : K → Plane) (hei : Injective e)
    (V : Finset K) (F : Finset (Set K)) (G : Graph Plane (Set K)) [G.Finite]
    (d : Set K → ℝ → Plane)
    (hInc : ∀ A x,G.Inc A x ↔ A ∈ F ∧ (x = d A 0 ∨ x = d A 1))
    (hparams : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      (∀ t,d A t = e (δ t)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V)
    {p : K} (hp : p ∈ V) : G.degree (e p) = (F.filter (fun A => p ∈ A)).card := by
  classical
  have hinj : ∀ A ∈ F,InjOn (d A) (Icc 0 1) := by
    intro A hA
    obtain ⟨δ,_,hi,_,_,hm,_⟩ := hparams A hA
    intro s hs t ht heq
    apply hi hs ht
    apply hei
    rw [←hm s,←hm t]
    exact heq
  have hiff (A : Set K) (hA : A ∈ F) : p ∈ A ↔ e p = d A 0 ∨ e p = d A 1 := by
    obtain ⟨δ,_,_,hclosed,hopen,hm,_⟩ := hparams A hA
    exact explicit_unit_arc_vertex_mem_iff_endpoint e hei (V : Set K) A δ (d A) hclosed hopen hm hp
  have hset : G.incidenceSet (e p) = (F.filter (fun A => p ∈ A) : Set (Set K)) := by
    ext A
    simp only [Graph.mem_incidenceSet,Finset.mem_coe,Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨hA,hend⟩ := (hInc A (e p)).mp h
      exact ⟨hA,(hiff A hA).mpr hend⟩
    · rintro ⟨hA,hpA⟩
      exact (hInc A (e p)).mpr ⟨hA,(hiff A hA).mp hpA⟩
  rw [G.degree_eq_ncard_incidenceSet
    (fun A => Graph.not_isLoopAt_of_exact_unit_arc_incidence F d hInc hinj A (e p)),
    hset,Set.ncard_coe_finset]
/-- One actual incident carrier gives degree one, with looplessness and
counting derived from exact incidence and injective unit parameters. -/
theorem degree_eq_one_of_unique_incident_explicit_carrier
    {K : Type*} [TopologicalSpace K] (e : K → Plane) (hei : Injective e)
    (V : Finset K) (F : Finset (Set K)) (G : Graph Plane (Set K)) [G.Finite]
    (d : Set K → ℝ → Plane)
    (hInc : ∀ A x,G.Inc A x ↔ A ∈ F ∧ (x = d A 0 ∨ x = d A 1))
    (hparams : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      (∀ t,d A t = e (δ t)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V)
    {p : K} (hp : p ∈ V)
    (hone : ∃ B ∈ F,∀ A ∈ F,p ∈ A ↔ A = B) : G.degree (e p) = 1 := by
  classical
  rw [degree_eq_incident_carrier_count_of_explicit_unit_arcs e hei V F G d hInc hparams hp]
  obtain ⟨B,hB,hone⟩ := hone
  have hf : F.filter (fun A => p ∈ A) = {B} := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro h;exact (hone A h.1).mp h.2
    · intro h;subst A;exact ⟨hB,(hone B hB).mpr rfl⟩
  rw [hf,Finset.card_singleton]

/-- Two distinct actual incident carrier names give degree two; parallel
named arcs remain distinct names in the finite count. -/
theorem degree_eq_two_of_two_incident_explicit_carriers
    {K : Type*} [TopologicalSpace K] (e : K → Plane) (hei : Injective e)
    (V : Finset K) (F : Finset (Set K)) (G : Graph Plane (Set K)) [G.Finite]
    (d : Set K → ℝ → Plane)
    (hInc : ∀ A x,G.Inc A x ↔ A ∈ F ∧ (x = d A 0 ∨ x = d A 1))
    (hparams : ∀ A ∈ F,∃ δ : ℝ → K,ContinuousOn δ (Icc 0 1) ∧ InjOn δ (Icc 0 1) ∧
      A = δ '' Icc 0 1 ∧ A \ (V : Set K) = δ '' Ioo 0 1 ∧
      (∀ t,d A t = e (δ t)) ∧ δ 0 ≠ δ 1 ∧ δ 0 ∈ V ∧ δ 1 ∈ V)
    {p : K} (hp : p ∈ V)
    (htwo : ∃ B ∈ F,∃ C ∈ F,B ≠ C ∧ ∀ A ∈ F,p ∈ A ↔ A = B ∨ A = C) :
    G.degree (e p) = 2 := by
  classical
  rw [degree_eq_incident_carrier_count_of_explicit_unit_arcs e hei V F G d hInc hparams hp]
  obtain ⟨B,hB,C,hC,hne,htwo⟩ := htwo
  have hf : F.filter (fun A => p ∈ A) = {B,C} := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h;exact (htwo A h.1).mp h.2
    · intro h
      rcases h with rfl | rfl
      · exact ⟨hB,(htwo A hB).mpr (Or.inl rfl)⟩
      · exact ⟨hC,(htwo A hC).mpr (Or.inr rfl)⟩
  rw [hf]
  simp [hne]

end MCWDClassification



