module
public import MCWDClassification.DiscNonconstantComposition
public import MCWDClassification.PreferredLimitContraction

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The noncontracting limit maps are nonconstant. A constant limit would,
by compatibility and holomorphic uniqueness on the next map's open image,
force every later limit to be constant zero, contradicting convergence to
identity. This supplies the nonconstancy used in Lemma 4.3. -/
theorem limit_maps_nonconstant
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hh : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G k))
    (hz : ∀ k, G k discZero = discZero)
    (hc : ∀ k, G k = G (k + 1) ∘ L.map k)
    (ht : TendstoLocallyUniformly G id atTop) :
    ∀ k, ¬ ∃ c : unitDisc, ∀ x, G k x = c := by
  intro k hk
  have hconst : ∀ n, ∃ c : unitDisc, ∀ x, G (k + n) x = c := by
    intro n
    induction n with
    | zero => simpa only [Nat.add_zero] using hk
    | succ n ih =>
      apply disc_constant_of_comp_constant (L.map (k + n)) (G (k + n + 1))
        (L.holomorphic _) (hh _) (L.nonconstant _)
      obtain ⟨c, hcst⟩ := ih
      refine ⟨c, fun x => ?_⟩
      have he := congrFun (hc (k + n)) x
      exact he.symm.trans (hcst x)
  have hzero : ∀ n x, G (k + n) x = discZero := by
    intro n x
    obtain ⟨c, hcst⟩ := hconst n
    exact (hcst x).trans ((hcst discZero).symm.trans (hz (k + n)))
  apply zero_limits_not_tendsto_id (fun n => G (k + n)) hzero
  have hs : Tendsto (fun n : ℕ => k + n) atTop atTop :=
    (show StrictMono (fun n : ℕ => k + n) from fun i j hij => Nat.add_lt_add_left hij k).tendsto_atTop
  intro u hu x
  obtain ⟨V, hV, hv⟩ := ht u hu x
  exact ⟨V, hV, hs.eventually hv⟩

end MCWDClassification.PreferredDiscLift
