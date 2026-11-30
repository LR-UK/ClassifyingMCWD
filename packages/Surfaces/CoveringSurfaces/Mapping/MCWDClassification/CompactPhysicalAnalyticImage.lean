module
public import MCWDClassification.CompactFiniteCurveFragmentCover

@[expose] public section
noncomputable section
open Set Filter Function Metric
open scoped Topology
namespace MCWDClassification

/-- A genuine regular analytic arc contained locally in another has the same
actual set germ. Isolated intersection is excluded by the retained arc parameter. -/
theorem regular_analytic_arcs_germ_eq_of_eventually_subset
    {A B : Set ℂ} {y : ℂ}
    (hA : FunctionTheory.HasRegularAnalyticArcAt A y)
    (hB : FunctionTheory.HasRegularAnalyticArcAt B y)
    (hsub : ∀ᶠ z in 𝓝 y, z ∈ A → z ∈ B) :
    ∀ᶠ z in 𝓝 y, z ∈ A ↔ z ∈ B := by
  rcases regular_analytic_arcs_coincide_or_intersection_isolated hA hB with h | h
  · exact h
  · exfalso
    apply regular_analytic_arc_not_locally_singleton hA
    filter_upwards [hsub, h] with z hz hi hzA
    exact hi ⟨hzA, hz hzA⟩

/-- Finite CLOSED fragments exclude every nonincident fragment near a point.
This is the physical exclusion step, not just a statement about extending curves. -/
theorem finite_closed_fragments_eventually_incident
    {ι : Type*} [Fintype ι] (F : ι → Set ℂ)
    (hF : ∀ i, IsClosed (F i)) (y : ℂ) :
    ∀ᶠ z in 𝓝 y, ∀ i, z ∈ F i → y ∈ F i := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hy : y ∈ F i
  · exact Filter.Eventually.of_forall (fun _ _ => hy)
  · filter_upwards [(hF i).isOpen_compl.mem_nhds hy] with z hz hzi
    exact (hz hzi).elim

/-- If all incident extending arcs agree, a genuine contained regular arc
forces the WHOLE physical compact-fragment union to have that exact arc germ.
The lower arc will be derived from an actual source inverse chart. -/
theorem physical_fragment_union_regular_of_incident_germs
    {ι : Type*} [Fintype ι] (F G : ι → Set ℂ)
    (hF : ∀ i, IsClosed (F i)) (hFG : ∀ i, F i ⊆ G i)
    {y : ℂ} (i : ι) (_hyi : y ∈ F i)
    (hGi : FunctionTheory.HasRegularAnalyticArcAt (G i) y)
    (hcommon : ∀ j, y ∈ F j → ∀ᶠ z in 𝓝 y, z ∈ G j ↔ z ∈ G i)
    {A : Set ℂ} (hA : FunctionTheory.HasRegularAnalyticArcAt A y)
    (hAF : A ⊆ ⋃ j, F j) :
    FunctionTheory.HasRegularAnalyticArcAt (⋃ j, F j) y ∧
      (∀ᶠ z in 𝓝 y, z ∈ (⋃ j, F j) ↔ z ∈ G i) := by
  have hc : ∀ᶠ z in 𝓝 y, ∀ j, y ∈ F j → (z ∈ G j ↔ z ∈ G i) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hyj : y ∈ F j
    · filter_upwards [hcommon j hyj] with z hz _
      exact hz
    · exact Filter.Eventually.of_forall (fun _ h => (hyj h).elim)
  have hupper : ∀ᶠ z in 𝓝 y, z ∈ (⋃ j, F j) → z ∈ G i := by
    filter_upwards [finite_closed_fragments_eventually_incident F hF y, hc] with z hz hc hzF
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzF
    exact (hc j (hz j hzj)).mp (hFG j hzj)
  have hAG : ∀ᶠ z in 𝓝 y, z ∈ A ↔ z ∈ G i :=
    regular_analytic_arcs_germ_eq_of_eventually_subset hA hGi
      (hupper.mono (fun _ h hz => h (hAF hz)))
  have heq : ∀ᶠ z in 𝓝 y, z ∈ (⋃ j, F j) ↔ z ∈ G i := by
    filter_upwards [hupper, hAG] with z hu ha
    exact ⟨hu, fun hz => hAF (ha.mpr hz)⟩
  exact ⟨hasRegularAnalyticArcAt_congr_nhds hGi (heq.mono (fun _ h => h.symm)), heq⟩

/-- Actual compact noncritical analytic images are regular arcs away from a
DERIVED finite target exception set. Source corners are explicitly included.
The finite extending-curve cover is ordinary source data; physical target arc
regularity is proved using exclusion of nonincident compact fragments and a
full source arc, rather than assumed as an overlay condition. -/
theorem compact_analytic_image_regular_off_finite
    {ι : Type*} [Fintype ι] {f : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f K)
    (hd : ∀ p ∈ K, deriv f p ≠ 0)
    (S : ι → Set ℂ) (hcover : K ⊆ ⋃ i, S i)
    (hKS : ∀ i, IsCompact (K ∩ S i))
    (hreg : ∀ i, ∀ p ∈ K ∩ S i, FunctionTheory.HasRegularAnalyticArcAt (S i) p)
    (T : Set ℂ) (hT : T.Finite)
    (hactual : ∀ p ∈ K, p ∉ T → FunctionTheory.HasRegularAnalyticArcAt K p) :
    ∃ E : Set ℂ, E.Finite ∧ f '' T ⊆ E ∧ E ⊆ f '' K ∪ f '' T ∧
      ∀ y ∈ f '' K, y ∉ E → FunctionTheory.HasRegularAnalyticArcAt (f '' K) y := by
  classical
  obtain ⟨s, q, r, hq, hMcover, E, hE, hEs, hcommon⟩ :=
    exists_compact_finite_curve_fragment_overlay hK hf hd S hcover hKS hreg
  let M := fun a : s × ι => (K ∩ S a.2) ∩ closedBall a.1.val.val (r a.1.val)
  let F := fun a : s × ι => f '' M a
  let G := fun a : s × ι => f '' (S a.2 ∩ (q a.1.val).source)
  have hMq (a : s × ι) : M a ⊆ (q a.1.val).source := fun _ hp => (hq a.1.val).2.2.1 hp.2
  have hF (a : s × ι) : IsCompact (F a) :=
    ((hKS a.2).inter (isCompact_closedBall _ _)).image_of_continuousOn
      (hf.continuousOn.mono (fun _ hp => hp.1.1))
  have hFG (a : s × ι) : F a ⊆ G a :=
    image_mono (fun _ hp => ⟨hp.1.2, hMq a hp⟩)
  have hFcover : f '' K = ⋃ a, F a := by
    calc
      f '' K = f '' (⋃ a, M a) := congrArg (fun X : Set ℂ => f '' X) hMcover
      _ = ⋃ a, F a := image_iUnion
  refine ⟨E ∪ f '' T, hE.union (hT.image f), subset_union_right, ?_, ?_⟩
  · exact union_subset_union hEs subset_rfl
  · intro y hy hye
    obtain ⟨p, hpK, hpy⟩ := hy
    have hpT : p ∉ T := fun hp => hye (Or.inr ⟨p, hp, hpy⟩)
    let b : K := ⟨p, hpK⟩
    let A := f '' (K ∩ (q b).source)
    have hA : FunctionTheory.HasRegularAnalyticArcAt A y := by
      have hh := hasRegularAnalyticArcAt_image_conformal_chart (q b) (hq b).2.1
        (hq b).2.2.2.2.1 (hq b).2.2.2.2.2 (hactual p hpK hpT)
      rw [(hq b).2.2.2.1] at hh
      change FunctionTheory.HasRegularAnalyticArcAt A (f p) at hh
      exact hpy ▸ hh
    have hyF : y ∈ ⋃ a, F a := hFcover ▸ ⟨p, hpK, hpy⟩
    obtain ⟨a, hya⟩ := mem_iUnion.mp hyF
    have hGa : FunctionTheory.HasRegularAnalyticArcAt (G a) y := by
      obtain ⟨w, hw, rfl⟩ := hya
      have hh := hasRegularAnalyticArcAt_image_conformal_chart (q a.1.val) (hMq a hw)
        (hq a.1.val).2.2.2.2.1 (hq a.1.val).2.2.2.2.2 (hreg a.2 w hw.1)
      simpa only [(hq a.1.val).2.2.2.1] using hh
    have hphysical := physical_fragment_union_regular_of_incident_germs F G
      (fun a => (hF a).isClosed) hFG a hya hGa
      (fun j hyj => hcommon j a y ⟨hyj, hya⟩ (fun he => hye (Or.inl he))) hA
      (hFcover ▸ image_mono (inter_subset_left : K ∩ (q b).source ⊆ K))
    simpa only [← hFcover] using hphysical.1

end MCWDClassification
