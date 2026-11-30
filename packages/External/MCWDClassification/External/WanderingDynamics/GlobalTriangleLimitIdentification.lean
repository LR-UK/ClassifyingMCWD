module
public import MCWDClassification.External.WanderingDynamics.TriangleRowLimits

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics.InfiniteTriangle

set_option autoImplicit false

/-- The limit on each row agrees with the single global pointwise limit of
the approximants that supply its columns. -/
theorem rowLimit_eq_global
    {Φ : MarkedHolomorphicSystem} (T : InfiniteTriangle Φ)
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hmap : ∀ n j (hnj : n < j) (z : (T.neighborhood n).carrier),
      T.map n j hnj z = F j z)
    (hF : ∀ z, Tendsto (fun j => F j z) atTop (𝓝 (f z)))
    (g : ℕ → ℂ → ℂ)
    (hg : ∀ n, TendstoUniformlyOn (T.rowFunction n) (g n) atTop
      (T.neighborhood n).carrier) :
    ∀ n, EqOn (g n) f (T.neighborhood n).carrier := by
  intro n z hz
  have H : Tendsto (fun i => T.rowFunction n i z) atTop (𝓝 (f z)) := by
    convert (hF z).comp (tendsto_add_atTop_nat (n + 1)) using 1
    funext i
    dsimp only [Function.comp_def]
    rw [rowFunction, FunctionTheory.domainExtension_apply _ z hz, hmap]
    congr 1
    omega
  exact tendsto_nhds_unique ((hg n).tendsto_at hz) H

end WanderingDynamics.InfiniteTriangle
