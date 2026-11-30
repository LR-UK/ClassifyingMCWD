module
public import MCWDClassification.LocalPowerDiscGeometry
public import MCWDClassification.ProperHolomorphicFibreCharts

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The entire preimage of every sufficiently small closed disc under an
actual proper open holomorphic plane restriction splits into disjoint
closed topological discs indexed by its whole central fibre. Their actual
interiors and Jordan frontiers are precisely the corresponding open-disc
and circle preimages. No connectedness, normal-cover or regular-value
assumption is needed. This is the local geometric input for branch-value
excision in the finite-cell proof of Riemann-Hurwitz. -/
theorem proper_holomorphic_small_disc_decomposition
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ) (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (y : V) :
    let C := ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      closedBall (y : ℂ) ε ⊆ V ∧ ∃ O : C → Set ℂ,
        (∀ a, IsOpen (O a) ∧ IsConnected (O a) ∧ (a : ℂ) ∈ O a ∧
          closure (O a) ⊆ U ∧ IsClosedTopologicalDisc (closure (O a)) ∧
          interior (closure (O a)) = O a ∧ TauCeti.IsJordanCurve (frontier (O a))) ∧
        Pairwise (fun a b => Disjoint (closure (O a)) (closure (O b))) ∧
        (U : Set ℂ) ∩ f ⁻¹' closedBall (y : ℂ) ε = ⋃ a, closure (O a) ∧
        (U : Set ℂ) ∩ f ⁻¹' ball (y : ℂ) ε = ⋃ a, O a ∧
        (U : Set ℂ) ∩ f ⁻¹' sphere (y : ℂ) ε = ⋃ a, frontier (O a) := by
  classical
  let C := ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
  have hfin := plane_fibre_finite_of_proper_open U V hm hf hp ho y
  let := hfin.fintype
  obtain ⟨n, e, hdata, hdis, d, hd, hdV, hcontrol⟩ :=
    proper_holomorphic_fibre_power_charts U V hm hf hp ho y
  have hfa (a : C) : f a = (y : ℂ) := a.property.2
  have hmodels (a : C) := local_power_disc_models f a (n a) (e a)
    (hdata a).1 (hdata a).2.1 (hdata a).2.2.1
    (by intro z hz; simpa only [hfa a] using (hdata a).2.2.2.2 z hz)
  choose da hda hmodel using hmodels
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ a : C, t < da a :=
    eventually_all.mpr (fun a => eventually_lt_nhds (hda a))
  obtain ⟨s, hs, hsall⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨min d (s / 2), lt_min hd (by positivity), ?_⟩
  intro ε hε hεδ
  have hεd : ε ≤ d := hεδ.trans (min_le_left _ _)
  have hεs : ε < s := (hεδ.trans (min_le_right _ _)).trans_lt (by linarith)
  have hεall : ∀ a : C, ε ≤ da a := fun a =>
    (hsall (by simpa only [mem_ball, dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_pos hε] using hεs) a).le
  choose ρ hρ hpow hT hD hB hF using (fun a : C => hmodel a ε hε (hεall a))
  simp_rw [hfa] at hD hB hF
  let O : C → Set ℂ := fun a => (e a).symm '' ball (0 : ℂ) (ρ a)
  have hgeo (a : C) := partial_coordinate_disc_geometry (e a) (hρ a) (hT a)
  have hcl (a : C) : closure (O a) = (e a).symm '' closedBall (0 : ℂ) (ρ a) :=
    (hgeo a).2.2.2.1
  have hfront (a : C) : frontier (O a) = (e a).symm '' sphere (0 : ℂ) (ρ a) :=
    (hgeo a).2.2.2.2.1
  have hclsource (a : C) : closure (O a) ⊆ (e a).source := by
    rw [hcl a, ← hD a]
    exact inter_subset_left
  have hdecomp (W : Set ℂ) (hW : W ⊆ closedBall (y : ℂ) d) :
      (U : Set ℂ) ∩ f ⁻¹' W = ⋃ a : C, (e a).source ∩ f ⁻¹' W := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, hza⟩ := mem_iUnion.mp (hcontrol ⟨hz.1, hW hz.2⟩)
      exact mem_iUnion.mpr ⟨a, hza, hz.2⟩
    · intro hz
      obtain ⟨a, hza, hzf⟩ := mem_iUnion.mp hz
      exact ⟨(hdata a).2.2.2.1 hza, hzf⟩
  refine ⟨(closedBall_subset_closedBall hεd).trans hdV, O, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hcentre : (a : ℂ) ∈ O a := by
      change (a : ℂ) ∈ (e a).symm '' ball (0 : ℂ) (ρ a)
      rw [← hB a]
      exact ⟨(hdata a).2.1, by simpa only [mem_preimage, hfa a] using
        (mem_ball_self hε : (y : ℂ) ∈ ball (y : ℂ) ε)⟩
    refine ⟨(hgeo a).2.1, (hgeo a).2.2.1, hcentre,
      (hclsource a).trans (hdata a).2.2.2.1, ?_, ?_, ?_⟩
    · rw [hcl a]
      exact (hgeo a).1
    · rw [hcl a]
      exact partial_coordinate_disc_interior (e a) (hρ a) (hT a)
    · rw [hfront a]
      exact (hgeo a).2.2.2.2.2
  · intro a b hab
    exact (hdis hab).mono (hclsource a) (hclsource b)
  · rw [hdecomp _ (closedBall_subset_closedBall hεd)]
    exact iUnion_congr (fun a => (hD a).trans (hcl a).symm)
  · rw [hdecomp _ (ball_subset_closedBall.trans (closedBall_subset_closedBall hεd))]
    exact iUnion_congr hB
  · rw [hdecomp _ (sphere_subset_closedBall.trans (closedBall_subset_closedBall hεd))]
    exact iUnion_congr (fun a => (hF a).trans (hfront a).symm)

end MCWDClassification