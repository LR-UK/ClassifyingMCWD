/-
Adapted from FunctionTheory.NormalFamilies.SphericalHurwitz (Apache-2.0).
The existing entire-domain proof is used on an arbitrary connected open
domain; only compact-local omission replaces exhaustion by centred discs.
No new analytic theorem is assumed. Exact source provenance is in the audit.
-/
module
public import FunctionTheory.NormalFamilies.SphericalHurwitz

@[expose] public section
open Set Filter Metric OnePoint
open scoped Topology
noncomputable section
namespace MCWDClassification
open NoWanderingDomains FunctionTheory

/-- The checked spherical Hurwitz proof on connected open domains, with
omission required only eventually on each compact subset. -/
theorem prop52_spherical_hurwitz_finite_on_open
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ̂} {G : ℂ → ℂ̂} {v : ℂ}
    (hGc : ContinuousOn G U) (hFG : TendstoLocallyUniformlyOn F G atTop U)
    (hF : ∀ᶠ n in atTop, SphereHolomorphicOn (F n) U)
    (homit : ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∀ᶠ n in atTop, ∀ z ∈ K, F n z ≠ (v : ℂ̂)) :
    (∀ z ∈ U, G z ≠ (v : ℂ̂)) ∨ (∀ z ∈ U, G z = (v : ℂ̂)) := by
  classical
  by_cases hn : ∀ z ∈ U, G z ≠ (v : ℂ̂)
  · exact Or.inl hn
  push Not at hn
  obtain ⟨z₁,hz₁,hzv⟩ := hn
  let : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  let S : Set U := {z | G z = (v : ℂ̂)}
  have hcl : IsClosed S := isClosed_eq hGc.domRestrict continuous_const
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    change G x = (v : ℂ̂) at hx
    obtain ⟨r,hr,hrU,hGne,hFne,hconv⟩ := exists_finite_chart_convergence
      hU hGc hFG x.2 (by rw [hx]; exact OnePoint.coe_ne_infty v)
    have hev : ∀ᶠ n in atTop,
        DifferentiableOn ℂ (fun w => chartFiniteMap (F n w)) (ball (x : ℂ) r) ∧
        ∀ w ∈ ball (x : ℂ) r, chartFiniteMap (F n w) ≠ v := by
      filter_upwards [hF,hFne,homit (closedBall (x : ℂ) r) (isCompact_closedBall (x : ℂ) r) hrU]
        with n hn hne hnv
      refine ⟨(sphereHolomorphicOn_mono hn isOpen_ball
        (ball_subset_closedBall.trans hrU)).differentiableOn_chartFiniteMap
        (fun w hw => hne w (ball_subset_closedBall hw)),?_⟩
      intro w hw heq
      apply hnv w (ball_subset_closedBall hw)
      cases hp : F n w with
      | infty => exact False.elim (hne w (ball_subset_closedBall hw) hp)
      | coe a =>
        rw [hp] at heq
        exact congrArg (fun a : ℂ => (a : ℂ̂)) heq
    have hgconst : ∀ w ∈ ball (x : ℂ) r, chartFiniteMap (G w) = v := by
      rcases TauCeti.hurwitz_forall_ne_or_forall_eq isOpen_ball (convex_ball (x : ℂ) r).isPreconnected
        (hev.mono fun _ hn => hn.1)
        (hconv.tendstoLocallyUniformlyOn.mono ball_subset_closedBall)
        (hev.mono fun _ hn => hn.2) with h | h
      · exact False.elim (h x (mem_ball_self hr) (by rw [hx]; rfl))
      · exact h
    refine mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds (x : ℂ) hr)) ?_
    intro w hw
    change G w = (v : ℂ̂)
    have heq := hgconst w hw
    cases hp : G w with
    | infty => exact False.elim (hGne w (ball_subset_closedBall hw) hp)
    | coe a =>
      rw [hp] at heq
      exact congrArg (fun a : ℂ => (a : ℂ̂)) heq
  have hall := (show IsClopen S from ⟨hcl,hop⟩).eq_univ ⟨⟨z₁,hz₁⟩,hzv⟩
  refine Or.inr (fun z hz => ?_)
  have hh : (⟨z,hz⟩ : U) ∈ S := by rw [hall]; trivial
  exact hh

/-- The same open-domain adapter for an omitted value at infinity. -/
theorem prop52_spherical_hurwitz_infty_on_open
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ̂} {G : ℂ → ℂ̂}
    (hGc : ContinuousOn G U) (hFG : TendstoLocallyUniformlyOn F G atTop U)
    (hF : ∀ᶠ n in atTop, SphereHolomorphicOn (F n) U)
    (homit : ∀ K : Set ℂ, IsCompact K → K ⊆ U →
      ∀ᶠ n in atTop, ∀ z ∈ K, F n z ≠ ∞) :
    (∀ z ∈ U, G z ≠ ∞) ∨ (∀ z ∈ U, G z = ∞) := by
  have hi : Function.Injective (fun p : ℂ̂ => inversionGL • p) := MulAction.injective inversionGL
  have hv := prop52_spherical_hurwitz_finite_on_open hU hUc
    ((continuous_gl_smul inversionGL).continuousOn.comp hGc (mapsTo_univ _ _))
    (tendstoLocallyUniformlyOn_sphere_inversion hFG) (v := 0)
    (hF.mono fun _ hn => hn.gl_smul inversionGL)
    (fun K hK hKU => (homit K hK hKU).mono fun _ hn z hz heq =>
      hn z hz (hi (heq.trans inversionGL_smul_infty.symm)))
  rcases hv with h | h
  · exact Or.inl (fun z hz heq => h z hz
      (by change inversionGL • G z = _; rw [heq,inversionGL_smul_infty]))
  · exact Or.inr (fun z hz => hi ((h z hz).trans inversionGL_smul_infty.symm))
end MCWDClassification

