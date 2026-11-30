module
public import MCWDClassification.NearIdentityCompactInjectivity

@[expose] public section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification

/-- Uniform convergence to the identity controls displacement even when the
input point moves within the compact set. -/
theorem displacement_tendsto_zero_on_compact
    (g : ℕ → ℂ → ℂ) (K : Set ℂ) (hK : IsCompact K)
    (hg : TendstoLocallyUniformlyOn g id atTop K)
    (x : ℕ → ℂ) (hx : ∀ n, x n ∈ K) :
    Tendsto (fun n => g n (x n) - x n) atTop (𝓝 0) := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp hg
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  simpa [dist_eq_norm, norm_sub_rev] using hn (x n) (hx n)

/-- The uniqueness step in Lemma 4.1 after the corrected factorisation:
the common intermediate points remain compactly bounded, while both tail
factors tend locally uniformly to the identity. -/
theorem eq_of_compact_factorisations_tendsto_id
    {X : Type*} (G H : X → ℂ) (g h : ℕ → ℂ → ℂ)
    (q : ℕ → X → ℂ) (K : X → Set ℂ)
    (hK : ∀ x, IsCompact (K x))
    (hq : ∀ n x, q n x ∈ K x)
    (hg : ∀ x, TendstoLocallyUniformlyOn g id atTop (K x))
    (hh : ∀ x, TendstoLocallyUniformlyOn h id atTop (K x))
    (hG : ∀ n x, G x = g n (q n x))
    (hH : ∀ n x, H x = h n (q n x)) : G = H := by
  funext x
  have h1 := displacement_tendsto_zero_on_compact g (K x) (hK x) (hg x)
    (fun n => q n x) (fun n => hq n x)
  have h2 := displacement_tendsto_zero_on_compact h (K x) (hK x) (hh x)
    (fun n => q n x) (fun n => hq n x)
  have hlim : Tendsto (fun _ : ℕ => G x - H x) atTop (𝓝 0) := by
    convert h1.sub h2 using 1 <;> simp [← hG, ← hH]
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

end MCWDClassification
