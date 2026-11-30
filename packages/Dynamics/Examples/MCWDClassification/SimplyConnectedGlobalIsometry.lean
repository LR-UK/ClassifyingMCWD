module
public import MCWDClassification.SimplyConnectedContraction
public import MCWDClassification.PreferredMapIdentity
public import MCWDClassification.ThickDynamicalCases
public import MCWDClassification.EssentialThickness

@[expose] public section
open Set Filter Function AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0}

/-- Injective covers and an identity preferred map preserve every pair's distance. -/
theorem orbitDistance_succ_eq_of_injective_covers
    (P : PreferredDiscLift F z) (n : ℕ)
    (hn : Injective (P.cover n).projection)
    (hs : Injective (P.cover (n + 1)).projection) (hid : P.map n = id)
    (x y : F.U 0) : F.orbitDistance (n + 1) x y = F.orbitDistance n x y := by
  obtain ⟨a, ha⟩ := (P.cover n).surjective (F.orbit x n)
  obtain ⟨b, hb⟩ := (P.cover n).surjective (F.orbit y n)
  have hp (u : unitDisc) := congrFun (P.intertwines n) u
  simp only [Function.comp_apply, hid, id_eq] at hp
  unfold HyperbolicSystem.orbitDistance
  rw [coverDistance_independent (F.discCover (n + 1)) (P.cover (n + 1)),
    coverDistance_independent (F.discCover n) (P.cover n)]
  change coverDistance (P.cover (n + 1)) (F.map n (F.orbit x n))
    (F.map n (F.orbit y n)) = _
  rw [← ha, ← hb, hp a, hp b,
    coverDistance_eq_of_injective (P.cover (n + 1)) hs,
    coverDistance_eq_of_injective (P.cover n) hn]

/--Source: source/MCWD.pdf.                                 
                                                                           
                                                                          -/
theorem globallyEventuallyIsometric_of_eventually_injective
    (P : PreferredDiscLift F z) (hF : F.InfinitesimallyEventuallyIsometric)
    (hinj : ∀ᶠ n in atTop, Injective (P.cover n).projection) :
    F.GloballyEventuallyIsometric := by
  have hid := P.infinitesimallyEventuallyIsometric_iff_eventually_map_id.mp hF
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hinj.and hid)
  refine ⟨N, ?_⟩
  intro x y hne
  refine ⟨F.orbitDistance N x y, ?_, ?_⟩
  · apply coverDistance_pos_of_ne (F.discCover N)
    exact fun he => hne ⟨N, he⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (P.orbitDistance_succ_eq_of_injective_covers (N + k)
        (hN _ (by omega)).1 (hN _ (by omega)).1
        (hN _ (by omega)).2 x y).trans ih

/-- Eventual simple connectivity gives injective universal covers. -/
theorem globallyEventuallyIsometric_of_eventually_simplyConnected
    (P : PreferredDiscLift F z) (hF : F.InfinitesimallyEventuallyIsometric)
    (hsc : ∀ᶠ n in atTop, SimplyConnectedSpace (F.U n)) :
    F.GloballyEventuallyIsometric := by
  apply P.globallyEventuallyIsometric_of_eventually_injective hF
  filter_upwards [hsc] with n hn
  let := hn
  exact (P.cover n).injective_of_simplyConnected
end PreferredDiscLift

/-- System-level alternatives for the cited Theorem A route. Applying this to
its original entire-function statement still requires the forward simple
connectivity bridge; this helper is not the full numbered theorem. -/
theorem HyperbolicSystem.simplyConnected_dynamical_cases (F : HyperbolicSystem)
    (hsc : ∀ᶠ n in atTop, SimplyConnectedSpace (F.U n)) :
    (F.InfinitesimallyContracting ∧ F.GloballyContracting) ∨
    (F.InfinitesimallySemiContracting ∧ F.GloballySemiContracting) ∨
    (F.InfinitesimallyEventuallyIsometric ∧ F.GloballyEventuallyIsometric) := by
  rcases F.infinitesimal_cases with hc | hs | hi
  · exact Or.inl ⟨hc, F.globallyContracting_of_infinitesimallyContracting hc⟩
  · exact Or.inr (Or.inl ⟨hs, F.globallySemiContracting_of_thick hs
      (F.essentiallyThick_of_eventually_simplyConnected hsc)⟩)
  · let z : F.U 0 := Classical.choice inferInstance
    obtain ⟨P⟩ := nonempty_preferredDiscLift F z
    exact Or.inr (Or.inr ⟨hi,
      P.globallyEventuallyIsometric_of_eventually_simplyConnected hi hsc⟩)
end MCWDClassification
