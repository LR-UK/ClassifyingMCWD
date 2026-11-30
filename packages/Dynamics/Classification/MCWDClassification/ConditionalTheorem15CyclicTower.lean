module
public import MCWDClassification.ConditionalTheorem15ClassicalInputs
public import MCWDClassification.CommutationLimits
public import MCWDClassification.ThickLocalEventualIsometry
public import MCWDClassification.DiscOrbitDistance

@[expose] public section
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold IsMulCommutative
namespace MCWDClassification

/-- A discrete torsion-free geometric limit of eventually cyclic disc groups
is cyclic. Commutation passes to the limit, and the checked Fuchsian
centralizer theorem supplies cyclicity. -/
theorem conditional15_discrete_cyclic_geometric_limit
    (K : ℕ → Subgroup DiscAut) (H : ClosedSubgroup DiscAut)
    (hH : IsTorsionFreeFuchsian H)
    (hlim : EventuallyGeometricallyConverges (fun n => (K n : Set DiscAut)) (H : Set DiscAut))
    (hcyc : ∀ᶠ n in atTop, IsCyclic (K n)) : IsCyclic H := by
  have hcomm : ∀ a b : H, Commute a.val b.val := by
    intro a b
    apply geometric_limit_commute_of_eventually_commuting_groups K H hlim _ a.val b.val a.property b.property
    filter_upwards [hcyc] with n hn
    let : IsCyclic (K n) := hn
    intro e f
    exact congrArg (fun x : K n => (x : DiscAut)) (mul_comm e f)
  by_cases htriv : ∀ e : H, e = 1
  · let : Subsingleton H := ⟨fun e f => (htriv e).trans (htriv f).symm⟩
    infer_instance
  obtain ⟨γ, hγ⟩ := not_forall.mp htriv
  obtain ⟨J,hJ,hJcyc⟩ := prop52_fuchsian_centralizer_cyclic H hH γ hγ
  have heq : J = H := by
    apply SetLike.coe_injective
    rw [hJ]
    ext g
    constructor
    · exact fun h => h.1
    · intro hg
      exact ⟨hg,hcomm γ ⟨g,hg⟩⟩
  exact heq ▸ hJcyc

/-- Once its cyclic discrete limit's generator occurs, every approximating
subgroup equals that limit. There is one threshold for the WHOLE group. -/
theorem conditional15_eventually_eq_cyclic_discrete_limit
    {G : Type*} [Group G] [TopologicalSpace G]
    (H : ClosedSubgroup G) [DiscreteTopology H] [IsCyclic H]
    (K : ℕ → Subgroup G) (hsub : ∀ n, K n ≤ H.toSubgroup)
    (hlim : EventuallyGeometricallyConverges (fun n => (K n : Set G)) (H : Set G)) :
    ∀ᶠ n in atTop, K n = H.toSubgroup := by
  obtain ⟨γ,hγ⟩ := IsCyclic.exists_generator (α := H)
  filter_upwards [eventually_mem_of_discrete_geometric_limit H K hsub hlim γ] with n hn
  apply le_antisymm (hsub n)
  intro g hg
  obtain ⟨j,hj⟩ := hγ ⟨g,hg⟩
  have he : (γ.val)^j = g := congrArg (fun x : H => (x : G)) hj
  exact he ▸ (K n).zpow_mem hn j

namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- The author's identity-lift argument with a common whole-group threshold
proves GLOBAL eventual isometry. Compact-local isometry is not substituted. -/
theorem conditional15_globallyEventuallyIsometric_of_stable_identity_tail
    (P : PreferredDiscLift F z) (hid : ∀ᶠ n in atTop, P.map n = id)
    (H : Subgroup DiscAut)
    (hstable : ∀ᶠ n in atTop, discDeckGroup (P.cover n) = H) :
    F.GloballyEventuallyIsometric := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hid.and hstable)
  have hmap : ∀ n, (P.shift k).map n = id := fun n => (hk (k+n) (by omega)).1
  have hgroups (n : ℕ) : discDeckGroup ((P.shift k).cover n) = H := (hk (k+n) (by omega)).2
  have hdist (n : ℕ) (x y : F.U 0) : F.orbitDistance (k+n) x y = F.orbitDistance k x y := by
    obtain ⟨a,ha⟩ := ((P.shift k).cover 0).surjective (F.orbit x k)
    obtain ⟨b,hb⟩ := ((P.shift k).cover 0).surjective (F.orbit y k)
    have he (m : ℕ) : F.orbitDistance (k+m) x y =
        discInfDist a (range (fun e : H => e.val.val b)) := by
      unfold HyperbolicSystem.orbitDistance
      rw [coverDistance_independent (F.discCover (k+m)) ((P.shift k).cover m)]
      have hax : ((P.shift k).cover m).projection a = F.orbit x (k+m) := by
        rw [(P.shift k).cover_orbit_of_maps_id hmap m a,ha, HyperbolicSystem.shift_orbit]
      have hby : ((P.shift k).cover m).projection b = F.orbit y (k+m) := by
        rw [(P.shift k).cover_orbit_of_maps_id hmap m b,hb, HyperbolicSystem.shift_orbit]
      rw [←hax,←hby]
      change coverDistance (P.cover (k+m)) ((P.cover (k+m)).projection a)
        ((P.cover (k+m)).projection b) = _
      have hg : discDeckGroup (P.cover (k+m)) = H := hgroups m
      have hset : range (fun e : discDeckGroup (P.cover (k+m)) => e.val.val b) =
          range (fun e : H => e.val.val b) := by
        ext w
        constructor
        · rintro ⟨e,rfl⟩
          exact ⟨⟨e.val,hg ▸ e.property⟩,rfl⟩
        · rintro ⟨e,rfl⟩
          exact ⟨⟨e.val,hg.symm ▸ e.property⟩,rfl⟩
      exact (coverDistance_eq_discInfDist_deck_orbit (P.cover (k+m)) a b).trans
        (congrArg (discInfDist a) hset)
    simpa only [Nat.add_zero] using (he n).trans (he 0).symm
  refine ⟨k,fun x y hne => ⟨F.orbitDistance k x y,?_,?_⟩⟩
  · exact coverDistance_pos_of_ne (F.discCover k) (fun he => hne ⟨k,he⟩)
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hdist m x y

/-- The thick case of an eventually cyclic covering tower stabilises globally.
The only annular topology input is the explicitly supplied cyclicity of its
disc deck groups; all limiting-group and metric conclusions are proved. -/
theorem conditional15_globallyEventuallyIsometric_of_thick_cyclic_tail
    (P : PreferredDiscLift F z) (hi : F.InfinitesimallyEventuallyIsometric)
    (ht : F.EssentiallyThick)
    (hcyc : ∀ᶠ n in atTop, IsCyclic (discDeckGroup (P.cover n))) :
    F.GloballyEventuallyIsometric := by
  have hnc : ¬ F.InfinitesimallyContracting := by
    intro hc
    obtain ⟨N,hN⟩ := hi
    have hs : Summable (fun n => 1-F.distortion n z) := by
      apply summable_of_ne_finset_zero (s := Finset.range N)
      intro n hn
      rw [hN n (by simpa only [Finset.mem_range,not_lt] using hn) z,sub_self]
    exact ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n => F.distortion_defect_nonneg n z)).mpr (hc z)) hs
  obtain ⟨G,H,ψ,Ψ,hG,hT,hgeo,hfree,hψ,hΨ,hr,hdis,hrest,hinc⟩ := P.exists_limit_group_geometry hnc
  let : DiscreteTopology H := hdis.mpr ht
  let : IsCyclic H := conditional15_discrete_cyclic_geometric_limit
    (fun n => discDeckGroup (P.cover n)) H ⟨hdis.mpr ht,hfree⟩ hgeo hcyc
  obtain ⟨N,hN⟩ := hinc hi
  let K (n : ℕ) : Subgroup DiscAut := discDeckGroup (P.cover (n+N))
  have hsub : ∀ n, K n ≤ H.toSubgroup := by
    intro n γ hγ
    have hh := (Ψ (n+N) ⟨γ,hγ⟩).property
    rw [(hN (n+N) (by omega)).2 ⟨γ,hγ⟩] at hh
    exact hh
  have hg : EventuallyGeometricallyConverges (fun n => (K n : Set DiscAut)) (H : Set DiscAut) :=
    hgeo.subsequence (show StrictMono (fun n : ℕ => n+N) from fun _ _ h => Nat.add_lt_add_right h N)
  have hs := conditional15_eventually_eq_cyclic_discrete_limit H K hsub hg
  have hs' : ∀ᶠ n in atTop, discDeckGroup (P.cover n) = H.toSubgroup := by
    obtain ⟨M,hM⟩ := eventually_atTop.mp hs
    exact eventually_atTop.mpr ⟨M+N,fun n hn => by
      have hh := hM (n-N) (by omega)
      change discDeckGroup (P.cover (n-N+N)) = H.toSubgroup at hh
      rw [Nat.sub_add_cancel (show N ≤ n by omega)] at hh
      exact hh⟩
  exact P.conditional15_globallyEventuallyIsometric_of_stable_identity_tail
    (P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hi) H.toSubgroup hs'

end PreferredDiscLift
end MCWDClassification



