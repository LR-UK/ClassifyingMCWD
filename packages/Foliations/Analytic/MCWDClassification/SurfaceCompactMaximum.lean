module
/- Adapted from RiemannDynamics/Uniformization/Perron/BipolarGreen/Pieces.lean.
Copyright (c) 2026 Will (Ziang) Li. Apache 2.0 license. -/
public import MCWDClassification.SurfaceCompactPerron

@[expose] public section
open Metric InnerProductSpace MeasureTheory Topology Filter TopologicalSpace
open scoped Real Manifold ContDiff
namespace MCWDClassification
open RiemannDynamics
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [ConnectedSpace M]

theorem surface_subharmonic_compact_maximum : ∀ (Ω : Set M) (w : M → ℝ) (m : ℝ) (Kc : Set M),
    IsOpen Ω → Ω ≠ Set.univ → MSubharmonicOn w Ω → IsCompact Kc →
    (∀ x ∈ Ω, x ∉ Kc → w x ≤ m) →
    (∀ y ∈ closure Ω \ Ω, ContinuousAt w y ∧ w y ≤ m) →
    ∀ x ∈ Ω, w x ≤ m  := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  -- ## Constancy propagation from an interior maximum (clopen argument).
  have propagate : ∀ (Ω : Set M) (w : M → ℝ) (xm : M),
      IsOpen Ω → IsPreconnected Ω →
      xm ∈ Ω → MSubharmonicOn w Ω → (∀ x ∈ Ω, w x ≤ w xm) → ∀ x ∈ Ω, w x = w
          xm := by
    intro Ω w xm hΩo hΩc hxm hwsub hmax
    have hso : IsOpen {x | x ∈ Ω ∧ w x = w xm} := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxΩ, hxw⟩
      have hmax' : ∀ y ∈ Ω, w y ≤ w x := fun y hy ↦ (hmax y hy).trans_eq hxw.symm
      have hev := MSubharmonicAt.eventually_eq_of_le hΩo hxΩ hwsub hmax'
      filter_upwards [hev, hΩo.mem_nhds hxΩ] with y hy hyΩ
      exact ⟨hyΩ, hy.trans hxw⟩
    have hto : IsOpen {x | x ∈ Ω ∧ w x ≠ w xm} := by
      rw [isOpen_iff_mem_nhds]
      rintro x ⟨hxΩ, hxw⟩
      have hcont : ContinuousAt w x := (hwsub x hxΩ).continuousAt
      filter_upwards [hcont.eventually_ne hxw, hΩo.mem_nhds hxΩ] with y hy hyΩ
      exact ⟨hyΩ, hy⟩
    have hsub : Ω ⊆ {x | x ∈ Ω ∧ w x = w xm} ∪ {x | x ∈ Ω ∧ w x ≠ w xm} := by
      intro x hx
      by_cases hxw : w x = w xm
      · exact Or.inl ⟨hx, hxw⟩
      · exact Or.inr ⟨hx, hxw⟩
    have hdisj : Disjoint {x | x ∈ Ω ∧ w x = w xm} {x | x ∈ Ω ∧ w x ≠ w xm} := by
      rw [Set.disjoint_iff]
      rintro x ⟨⟨-, h1⟩, -, h2⟩
      exact h2 h1
    have hres := hΩc.subset_left_of_subset_union hso hto hdisj hsub ⟨xm, hxm, hxm, rfl⟩
    exact fun x hx ↦ (hres hx).2
  -- ## Maximum principle on a proper open subset of the piece.

  intro Ω w m Kc hΩo hΩne hwsub hKc hout hfr
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀Ω, hx₀⟩ := hcon
  have hcontcl : ContinuousOn w (closure Ω) := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact ((hwsub y hyΩ).continuousAt).continuousWithinAt
    · exact ((hfr y ⟨hy, hyΩ⟩).1).continuousWithinAt
  have hB : IsCompact (closure Ω ∩ Kc) := hKc.inter_left isClosed_closure
  have hx₀B : x₀ ∈ closure Ω ∩ Kc := by
    refine ⟨subset_closure hx₀Ω, ?_⟩
    by_contra hxK
    exact absurd (hout x₀ hx₀Ω hxK) (not_le.2 hx₀)
  obtain ⟨xm, hxmB, hxmax⟩ :=
    hB.exists_isMaxOn ⟨x₀, hx₀B⟩ (hcontcl.mono Set.inter_subset_left)
  have hTgt : m < w xm := lt_of_lt_of_le hx₀ (hxmax hx₀B)
  have hxmΩ : xm ∈ Ω := by
    by_contra hxΩ
    exact absurd (hfr xm ⟨hxmB.1, hxΩ⟩).2 (not_le.2 hTgt)
  have hall : ∀ x ∈ Ω, w x ≤ w xm := by
    intro x hx
    by_cases hxK : x ∈ Kc
    · exact hxmax ⟨subset_closure hx, hxK⟩
    · exact (hout x hx hxK).trans hTgt.le
  have hCco : IsOpen (connectedComponentIn Ω xm) := hΩo.connectedComponentIn
  have hCcx : xm ∈ connectedComponentIn Ω xm := mem_connectedComponentIn hxmΩ
  have hCcΩ : connectedComponentIn Ω xm ⊆ Ω := connectedComponentIn_subset _ _
  have hconst := propagate (connectedComponentIn Ω xm) w xm hCco
    isPreconnected_connectedComponentIn hCcx
    (fun x hx ↦ hwsub x (hCcΩ hx)) (fun x hx ↦ hall x (hCcΩ hx))
  have hfrne :
      (closure (connectedComponentIn Ω xm) \ connectedComponentIn Ω xm).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    have hclopen : IsClopen (connectedComponentIn Ω xm) :=
      ⟨closure_eq_iff_isClosed.1 (Set.Subset.antisymm hem subset_closure), hCco⟩
    have huniv : connectedComponentIn Ω xm = Set.univ := hclopen.eq_univ ⟨xm, hCcx⟩
    apply hΩne
    apply Set.eq_univ_of_univ_subset
    rw [← huniv]
    exact hCcΩ
  obtain ⟨y, hycl, hyC⟩ := hfrne
  have hyΩ : y ∉ Ω := by
    intro hyΩ
    have hyC' : y ∈ connectedComponentIn Ω y := mem_connectedComponentIn hyΩ
    have hopen' : IsOpen (connectedComponentIn Ω y) := hΩo.connectedComponentIn
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hycl _ hopen' hyC'
    have he1 : connectedComponentIn Ω y = connectedComponentIn Ω z :=
      connectedComponentIn_eq hz1
    have he2 : connectedComponentIn Ω xm = connectedComponentIn Ω z :=
      connectedComponentIn_eq hz2
    exact hyC (he2.trans he1.symm ▸ hyC')
  have hyfr : y ∈ closure Ω \ Ω := ⟨closure_mono hCcΩ hycl, hyΩ⟩
  obtain ⟨hyct, hyle⟩ := hfr y hyfr
  have hne : (𝓝[connectedComponentIn Ω xm] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hycl
  have h1 : Tendsto w (𝓝[connectedComponentIn Ω xm] y) (𝓝 (w y)) :=
    hyct.continuousWithinAt
  have h2 : Tendsto w (𝓝[connectedComponentIn Ω xm] y) (𝓝 (w xm)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hconst z hz).symm
  have heq : w y = w xm := tendsto_nhds_unique h1 h2
  exact absurd hyle (not_le.2 (heq ▸ hTgt))

end MCWDClassification
