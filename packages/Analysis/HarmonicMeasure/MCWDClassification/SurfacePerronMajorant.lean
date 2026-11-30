module
public import MCWDClassification.SurfaceCompactMaximum

@[expose] public section
open Set Topology Filter
open scoped Manifold
namespace MCWDClassification
open RiemannDynamics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M]

omit [T2Space M] in
/-- Comparison with a positive harmonic majorant equal to or above one on
 the removed set. Interior level sets avoid any boundary-continuity assumption
 on the compact-support competitors. -/
theorem compactSupportPerronFamily_le_harmonic
    (K : Set M) (hne : K.Nonempty) (h : M → ℝ)
    (hh : MHarmonicOn h univ) (hpos : ∀ x, 0 < h x)
    (hK : ∀ x ∈ K, 1 ≤ h x)
    (v : M → ℝ) (hv : v ∈ compactSupportPerronFamily Kᶜ) :
    ∀ x ∈ Kᶜ, v x ≤ h x := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr
    (fun x => (hh x (mem_univ x)).msubharmonicAt.continuousAt)
  obtain ⟨hs, hb, L, hL, hz⟩ := hv
  intro x hx
  by_contra hbad
  have hgap : h x < v x := lt_of_not_ge hbad
  let ε : ℝ := (v x - h x) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  let Ω : Set M := {y | h y < 1 - ε}
  have hopen : IsOpen Ω := isOpen_lt hc continuous_const
  have hcl : closure Ω ⊆ {y | h y ≤ 1 - ε} :=
    closure_minimal (fun y hy => (show h y < 1 - ε from hy).le)
      (isClosed_le hc continuous_const)
  have hclK : closure Ω ⊆ Kᶜ := by
    intro y hy hyK
    have := hcl hy
    have := hK y hyK
    dsimp only [mem_ofPred_eq] at *
    linarith
  have hsub : Ω ⊆ Kᶜ := subset_closure.trans hclK
  have hneU : Ω ≠ univ := by
    obtain ⟨a, ha⟩ := hne
    intro heq
    have ham : a ∈ Ω := heq ▸ mem_univ a
    exact hsub ham ha
  have hxΩ : x ∈ Ω := by
    have := hb x hx
    change h x < 1 - ε
    dsimp [ε]
    linarith
  have hw : MSubharmonicOn (fun y => v y - (h y + ε)) Ω := by
    intro y hy
    exact (hs y (hsub hy)).sub_mharmonicAt
      ((hh y (mem_univ y)).add (mharmonicAt_const (a := ε)))
  have hout : ∀ y ∈ Ω, y ∉ L → v y - (h y + ε) ≤ 0 := by
    intro y hy hyL
    rw [hz y (hsub hy) hyL]
    linarith [hpos y]
  have hfront : ∀ y ∈ closure Ω \ Ω,
      ContinuousAt (fun y => v y - (h y + ε)) y ∧
        v y - (h y + ε) ≤ 0 := by
    intro y hy
    have hyK := hclK hy.1
    refine ⟨(hs y hyK).continuousAt.sub (hc.continuousAt.add continuousAt_const), ?_⟩
    have hbnd := hb y hyK
    have hnot : 1 - ε ≤ h y := le_of_not_gt hy.2
    linarith
  have hle := surface_subharmonic_compact_maximum Ω
    (fun y => v y - (h y + ε)) 0 L hopen hneU hw hL hout hfront x hxΩ
  dsimp [ε] at hle
  linarith

omit [T2Space M] in
/-- The entire exterior Perron envelope lies below every such harmonic
majorant, not merely each selected competitor. -/
theorem compactSupportPerronEnvelope_le_harmonic
    (K : Set M) (hne : K.Nonempty) (h : M → ℝ)
    (hh : MHarmonicOn h univ) (hpos : ∀ x, 0 < h x)
    (hK : ∀ x ∈ K, 1 ≤ h x) :
    ∀ x ∈ Kᶜ, compactSupportPerronEnvelope Kᶜ x ≤ h x := by
  intro x hx
  have hzero : (fun _ : M => (0 : ℝ)) ∈ compactSupportPerronFamily Kᶜ := by
    exact ⟨fun y _ => (mharmonicAt_const (a := (0 : ℝ))).msubharmonicAt,
      fun _ _ => zero_le_one, ∅, isCompact_empty, fun _ _ _ => rfl⟩
  apply csSup_le
  · exact ⟨0, (fun _ => 0), hzero, rfl⟩
  · rintro b ⟨v, hv, rfl⟩
    exact compactSupportPerronFamily_le_harmonic K hne h hh hpos hK v hv x hx

end MCWDClassification
