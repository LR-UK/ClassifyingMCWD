module
public import MCWDClassification.TopologicalFiniteStarLocalOpenArcs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- An ACTUAL embedded compact half-arc contained near its endpoint in an
axis-charted full curve chooses exactly one coordinate half-axis germ.
The original chart and original compact image are retained; continuity and
injectivity derive the orientation and exclude all remote tail points. -/
theorem embedded_half_arc_has_oriented_axis_germ
    (γ : ℝ → ℂ) (p : ℂ)
    (hc : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hzero : γ 0 = p)
    (e : OpenPartialHomeomorph ℂ ℂ) (hp : p ∈ e.source) (he0 : e p = 0)
    (haxis : ∀ᶠ z in 𝓝 p,z ∈ γ '' Icc 0 1 → (e z).re = 0) :
    ∃ (N : Set ℂ) (σ : ℝ), IsOpen N ∧ p ∈ N ∧ N ⊆ e.source ∧
      (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ N,z ∈ γ '' Icc 0 1 ↔ (e z).re = 0 ∧ 0 ≤ σ*(e z).im := by
  obtain ⟨O,hO,hOo,hpO⟩ := _root_.mem_nhds_iff.mp haxis
  let V := e.source ∩ O
  have hV : IsOpen V := e.open_source.inter hOo
  have hpV : p ∈ V := ⟨hp,hpO⟩
  obtain ⟨a,M,ha,hM,hpM,hMV,hcover⟩ := finite_embedded_star_initial_windows
    (γ '' Icc 0 1) (fun _ : Unit => γ) p (fun _ => hc) (fun _ => hi) (fun _ => hzero)
    V hV hpV (fun z hz => mem_iUnion.mpr ⟨(),hz.1⟩)
  let b := a ()
  have hb : 0 < b := (ha ()).1
  have hb1 : b < 1 := (ha ()).2.1
  have hsmall : γ '' Icc 0 b ⊆ V := (ha ()).2.2
  have hI : Icc (0 : ℝ) b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hb1.le
  have hsrc (t : ℝ) (ht : t ∈ Icc 0 b) : γ t ∈ e.source := (hsmall ⟨t,ht,rfl⟩).1
  have hre (t : ℝ) (ht : t ∈ Icc 0 b) : (e (γ t)).re = 0 :=
    hO (hsmall ⟨t,ht,rfl⟩).2 ⟨t,hI ht,rfl⟩
  let u : ℝ → ℝ := fun t => (e (γ t)).im
  have huc : ContinuousOn u (Icc 0 b) := Complex.continuous_im.comp_continuousOn
    (e.continuousOn.comp (hc.mono hI) hsrc)
  have hui : InjOn u (Icc 0 b) := by
    intro t ht v hv huv
    apply hi (hI ht) (hI hv)
    apply e.injOn (hsrc t ht) (hsrc v hv)
    apply Complex.ext
    · rw [hre t ht,hre v hv]
    · exact huv
  have hu0 : u 0 = 0 := by simp only [u,hzero,he0,Complex.zero_im]
  have horient : ∃ σ : ℝ,(σ = 1 ∨ σ = -1) ∧
      StrictMonoOn (fun t => σ*u t) (Icc 0 b) := by
    rcases huc.strictMonoOn_of_injOn_Icc' hb.le hui with hm | hm
    · exact ⟨1,Or.inl rfl,by simpa only [one_mul] using hm⟩
    · exact ⟨-1,Or.inr rfl,by simpa only [neg_one_mul] using hm.neg⟩
  obtain ⟨σ,hσ,hmono⟩ := horient
  have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let v : ℝ → ℝ := fun t => σ*u t
  have hv0 : v 0 = 0 := by simp only [v,hu0,mul_zero]
  have hvc : ContinuousOn v (Icc 0 b) := continuousOn_const.mul huc
  have hpos : 0 < v b := by
    change 0 < σ*u b
    simpa only [hu0,mul_zero] using hmono (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  have himage : v '' Icc 0 b = Icc 0 (v b) := by
    simpa only [hv0] using hvc.image_Icc_of_monotoneOn hb.le hmono.monotoneOn
  let T : Set ℂ := {z | σ*z.im < v b}
  have hT : IsOpen T := isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const
  let N := M ∩ (e.source ∩ e ⁻¹' T)
  have hN : IsOpen N := hM.inter (e.isOpen_inter_preimage hT)
  have hpN : p ∈ N := by
    refine ⟨hpM,hp,?_⟩
    change σ*(e p).im < v b
    simpa only [he0,Complex.zero_im,mul_zero] using hpos
  refine ⟨N,σ,hN,hpN,(fun z hz => hz.2.1),hσ,?_⟩
  intro z hz
  constructor
  · intro hzγ
    obtain ⟨i,t,ht,hzt⟩ := mem_iUnion.mp (hcover ⟨hzγ,hz.1⟩)
    cases i
    have ht' : t ∈ Icc 0 b := ht
    refine ⟨hzt ▸ hre t ht',?_⟩
    have hh := hmono.monotoneOn (left_mem_Icc.mpr hb.le) ht' ht'.1
    simpa only [hv0,v,u,hzt] using hh
  · rintro ⟨hzre,hzpos⟩
    have hzlt : σ*(e z).im < v b := hz.2.2
    have hzin : σ*(e z).im ∈ v '' Icc 0 b := by
      rw [himage]
      exact ⟨hzpos,hzlt.le⟩
    obtain ⟨t,ht,htz⟩ := hzin
    have him : (e (γ t)).im = (e z).im := mul_left_cancel₀ hσne htz
    have heq : γ t = z := e.injOn (hsrc t ht) hz.2.1 (Complex.ext (by rw [hre t ht,hzre]) him)
    exact ⟨t,hI ht,heq⟩
end MCWDClassification
