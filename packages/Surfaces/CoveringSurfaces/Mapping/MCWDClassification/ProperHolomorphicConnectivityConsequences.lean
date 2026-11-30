module
public import MCWDClassification.ProperHolomorphicGlobalConnectivityRH
public import MCWDClassification.FiniteConnectivityMappingConsequences

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace MCWDClassification

/-- The actual proper branch of Bolsch's connectivity inequality, with
all analytic degree and global RH inputs now discharged. -/
theorem proper_holomorphic_target_connectivity_le_source
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (hthree : 3 ≤ sphereConnectivity (V : Set ℂ)) :
    sphereConnectivity (V : Set ℂ) ≤ sphereConnectivity (U : Set ℂ) := by
  obtain ⟨d, r, hd, _, _, _, hfin, hinf, hRH⟩ :=
    proper_holomorphic_global_connectivity_riemann_hurwitz U V hUc hVc hm hf hp ho
  by_cases hVtop : sphereConnectivity (V : Set ℂ) = ⊤
  · rw [hVtop, hinf.mpr hVtop]
  have hv : sphereConnectivity (V : Set ℂ) < ⊤ := lt_top_iff_ne_top.mpr hVtop
  have hu := hfin.mpr hv
  have hthreeN : 3 ≤ (sphereConnectivity (V : Set ℂ)).toNat := by
    have hh : ((3 : ℕ) : ℕ∞) ≤ sphereConnectivity (V : Set ℂ) := hthree
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hh hVtop
  have hb := connectivity_le_of_riemannHurwitz
    (sphereConnectivity (U : Set ℂ)).toNat (sphereConnectivity (V : Set ℂ)).toNat d r
    hthreeN (by omega) (hRH hu)
  have he : (((sphereConnectivity (V : Set ℂ)).toNat : ℕ) : ℕ∞) ≤
      (((sphereConnectivity (U : Set ℂ)).toNat : ℕ) : ℕ∞) := by exact_mod_cast hb
  simpa only [ENat.natCast_toNat hu.ne, ENat.natCast_toNat hv.ne] using he

/-- Equal finite connectivities at least three force a conformal
isomorphism in the actual proper branch. The earlier numerical and
holomorphic degree-one consequences are reused unchanged. -/
theorem proper_holomorphic_equal_finite_connectivity_conformal
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (k : ℕ) (hk : 3 ≤ k)
    (hUk : sphereConnectivity (U : Set ℂ) = (k : ℕ∞))
    (hVk : sphereConnectivity (V : Set ℂ) = (k : ℕ∞)) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = U ∧ e.target = V ∧
      (e : ℂ → ℂ) = f ∧ DifferentiableOn ℂ e U ∧ DifferentiableOn ℂ e.symm V := by
  obtain ⟨d, r, hd, hdegree, _, _, _, _, hRH⟩ :=
    proper_holomorphic_global_connectivity_riemann_hurwitz U V hUc hVc hm hf hp ho
  have hu : sphereConnectivity (U : Set ℂ) < ⊤ := by rw [hUk]; exact ENat.natCast_lt_top _
  have heq := hRH hu
  rw [hUk, hVk, ENat.toNat_natCast] at heq
  exact exists_conformal_equivalence_of_equal_connectivity_riemannHurwitz U.isOpen hf hm
    k d r hk (by omega) heq (fun y hy => hdegree ⟨y, hy⟩)

/-- Equal connectivity two gives an actual unbranched covering in the
proper branch. No zero-ramification or RH hypothesis remains. -/
theorem proper_holomorphic_doubly_connected_covering
    {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    (hUc : IsConnected (U : Set ℂ)) (hVc : IsConnected (V : Set ℂ))
    (hm : MapsTo f U V) (hf : DifferentiableOn ℂ f U)
    (hp : IsProperMap (hm.restrict f U V)) (ho : IsOpenMap (hm.restrict f U V))
    (hU2 : sphereConnectivity (U : Set ℂ) = 2)
    (hV2 : sphereConnectivity (V : Set ℂ) = 2) :
    IsCoveringMap (hm.restrict f U V) := by
  obtain ⟨d, r, _, _, hr, _, _, _, hRH⟩ :=
    proper_holomorphic_global_connectivity_riemann_hurwitz U V hUc hVc hm hf hp ho
  have hu : sphereConnectivity (U : Set ℂ) < ⊤ := by rw [hU2]; exact ENat.natCast_lt_top (2 : ℕ)
  have heq := hRH hu
  rw [hU2, hV2] at heq
  have hr0 : r = 0 := by norm_num at heq; exact_mod_cast heq.symm
  apply plane_restriction_covering_of_totalRamification_eq_zero U V hm hf hp
  simpa only [hr0, Nat.cast_zero] using hr

end MCWDClassification
