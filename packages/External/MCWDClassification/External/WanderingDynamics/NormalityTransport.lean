module
/- Retained complete source from WanderingDynamics (local source snapshot), Apache-2.0.
Only module exposure/import paths and Lean compatibility adapted here.
See audit/references/TheoremAEntirePropagationReuse_2026-11-07.json. -/
public import ComplexDynamics.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped Topology Uniformity

namespace WanderingDynamics

set_option autoImplicit false

/-- Deleting finitely many initial members does not affect normality. -/
theorem isNormalSequenceOn_of_shift
    {α β : Type*} [TopologicalSpace α] [UniformSpace β]
    (F : ℕ → α → β) (U : Set α) (N : ℕ)
    (h : ComplexDynamics.IsNormalSequenceOn (fun n => F (n+N)) U) :
    ComplexDynamics.IsNormalSequenceOn F U := by
  intro φ hφ
  let χ : ℕ → ℕ := fun n => φ (n+N)-N
  have hχ : StrictMono χ := by
    intro i j hij
    have hi : i+N ≤ φ (i+N) := hφ.id_le (i+N)
    have hij' := hφ (by omega : i+N<j+N)
    dsimp only [χ]
    omega
  obtain ⟨ψ,hψ,g,hg⟩ := h χ hχ
  refine ⟨fun n => ψ n+N,fun i j hij => Nat.add_lt_add_right (hψ hij) N,g,?_⟩
  have heq : (fun n (z : U) => F (χ (ψ n)+N) z) =
      (fun n (z : U) => F (φ (ψ n+N)) z) := by
    funext n z
    have hle : ψ n+N ≤ φ (ψ n+N) := hφ.id_le (ψ n+N)
    congr 1
    dsimp only [χ]
    omega
  rwa [heq] at hg

/-- Normality on a compact set passes to each finite iterate image.
Uniform convergence on the compact source may be pulled back along any
choice of preimages, so no global inverse is needed. -/
theorem isNormalSequenceOn_iterate_image_of_compact
    (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h : ComplexDynamics.IsNormalSequenceOn (ComplexDynamics.sphericalIterate f) K)
    (N : ℕ) :
    ComplexDynamics.IsNormalSequenceOn (ComplexDynamics.sphericalIterate f) ((f^[N]) '' K) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let σ : ((f^[N]) '' K) → K := fun z => ⟨z.property.choose,z.property.choose_spec.1⟩
  have hσ : ∀ z : ((f^[N]) '' K), f^[N] (σ z)=z := fun z => z.property.choose_spec.2
  intro φ hφ
  obtain ⟨ψ,hψ,g,hg⟩ := h (fun n => φ n+N)
    (fun i j hij => Nat.add_lt_add_right (hφ hij) N)
  have hu := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hg).comp σ
  refine ⟨ψ,hψ,g ∘ σ,?_⟩
  have heq : (fun n (z : ((f^[N]) '' K)) =>
      ComplexDynamics.sphericalIterate f (φ (ψ n)+N) (σ z)) =
      (fun n (z : ((f^[N]) '' K)) => ComplexDynamics.sphericalIterate f (φ (ψ n)) z) := by
    funext n z
    simp only [ComplexDynamics.sphericalIterate,Function.iterate_add_apply,hσ]
  exact (heq ▸ hu).tendstoLocallyUniformly

/-- Pulling a normal neighbourhood back through a continuous plane map
gives backward invariance of the Fatou set. -/
theorem mem_fatouSet_of_apply_mem {f : ℂ → ℂ} (hf : Continuous f) {z : ℂ}
    (hz : f z ∈ ComplexDynamics.fatouSet f) : z ∈ ComplexDynamics.fatouSet f := by
  obtain ⟨U,hU,hzU,hnormal⟩ := hz
  let V := f ⁻¹' U
  let ι : V → U := fun w => ⟨f w,w.property⟩
  have hι : Continuous ι := (hf.comp continuous_subtype_val).subtype_mk _
  refine ⟨V,hU.preimage hf,hzU,?_⟩
  apply isNormalSequenceOn_of_shift (ComplexDynamics.sphericalIterate f) V 1
  intro φ hφ
  obtain ⟨ψ,hψ,g,hg⟩ := hnormal φ hφ
  refine ⟨ψ,hψ,g ∘ ι,?_⟩
  have H := hg.comp ι hι
  simpa only [ComplexDynamics.sphericalIterate,Function.iterate_succ_apply,
    Function.comp_def,ι] using H

/-- Julia points map to Julia points; this uses only the existing
normal-family definition and continuity of the plane map. -/
theorem mapsTo_juliaSet_of_continuous {f : ℂ → ℂ} (hf : Continuous f) :
    MapsTo f (ComplexDynamics.juliaSet f) (ComplexDynamics.juliaSet f) := by
  intro z hz hF
  exact hz (mem_fatouSet_of_apply_mem hf hF)

end WanderingDynamics
