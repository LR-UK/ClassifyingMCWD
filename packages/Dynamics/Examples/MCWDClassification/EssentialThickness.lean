module
public import MCWDClassification.OrbitBehaviour

@[expose] public section
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Simply connected iterates have infinite injectivity radius, with the
 infinity convention of Definition 2.10 retained. -/
theorem orbitInjectivityRadius_eq_top_of_simplyConnected (F : HyperbolicSystem)
    (n : ℕ) [SimplyConnectedSpace (F.U n)] (z : F.U 0) :
    F.orbitInjectivityRadius n z = ⊤ :=
  injectivityRadius_eq_top_of_simplyConnected (F.discCover n) (F.orbit z n)

/-- The observation at source line 218: eventual simple connectivity implies
 essential thickness. A strict subsequence still eventually has radius infinity. -/
theorem essentiallyThick_of_eventually_simplyConnected (F : HyperbolicSystem)
    (h : ∀ᶠ n : ℕ in atTop, SimplyConnectedSpace (F.U n)) : F.EssentiallyThick := by
  rintro ⟨z, k, hk, hzero⟩
  have hsc : ∀ᶠ j : ℕ in atTop, SimplyConnectedSpace (F.U (k j)) :=
    hk.tendsto_atTop.eventually h
  have htop : ∀ᶠ j : ℕ in atTop, F.orbitInjectivityRadius (k j) z = ⊤ :=
    hsc.mono (fun j hj => by
      let := hj
      exact F.orbitInjectivityRadius_eq_top_of_simplyConnected (k j) z)
  have hlim : Tendsto (fun j => F.orbitInjectivityRadius (k j) z) atTop (𝓝 ⊤) :=
    tendsto_const_nhds.congr' (Filter.EventuallyEq.symm htop)
  exact ENNReal.zero_ne_top (tendsto_nhds_unique hzero hlim)

end MCWDClassification.HyperbolicSystem
