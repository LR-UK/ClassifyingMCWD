/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.Complex.Conformal.NormalFamilies
public import Mathlib.Topology.UniformSpace.Ascoli

/-! Selected endpoint from TauCeti.Analysis.Complex.Conformal.Vitali,
FunctionTheory commit6e306deb8169e834e9cc6662160c70231a7e2a83.
The statement and proof are unchanged except for the local namespace and
explicit qualification of the already imported local-boundedness predicate.
No Montel/Vitali dependency rebuild or sibling-project edit is needed. -/
@[expose] public section
open Set Filter Metric Topology
namespace MCWDClassification.External.TauCeti

/-- On an actually locally bounded holomorphic family, pointwise convergence
on the whole open domain is locally uniform. Exact Tau Ceti reuse. -/
theorem tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto
    {Ω : Set ℂ} {F : ℕ → ℂ → ℂ} (hΩ : IsOpen Ω)
    (hF : ∀ n, DifferentiableOn ℂ (F n) Ω) (hb : _root_.TauCeti.IsLocallyBoundedOn F Ω) {g : ℂ → ℂ}
    (hpoint : ∀ z ∈ Ω, Tendsto (fun n => F n z) atTop (𝓝 (g z))) :
    TendstoLocallyUniformlyOn F g atTop Ω := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun K hKΩ hK => ?_
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heq : Equicontinuous (K.domRestrict ∘ F) :=
    (equicontinuous_restrict_iff F).2 ((hb.equicontinuousOn hΩ hF).mono hKΩ)
  rw [tendstoUniformlyOn_iff_restrict]
  exact UniformFun.tendsto_iff_tendstoUniformly.1
    ((heq.tendsto_uniformFun_iff_pi atTop (K.domRestrict g)).2
      (tendsto_pi_nhds.2 fun z => hpoint z (hKΩ z.2)))
end MCWDClassification.External.TauCeti
