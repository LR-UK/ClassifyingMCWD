module
public import MCWDClassification.GrandOrbitData
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Function AreaDeficit.Surfaces
noncomputable section
namespace MCWDClassification

namespace PreferredDiscLift
variable {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)

/-- The iterated disc lift projects to the orbit in the initial surface. -/
theorem lifted_orbit_projects (n : ℕ) (u : unitDisc) :
    (L.cover n).projection (liftedDiscIterate L.map 0 n u) =
      F.orbit ((L.cover 0).projection u) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [liftedDiscIterate, Nat.zero_add, Function.comp_apply, HyperbolicSystem.orbit_succ]
    rw [← ih]
    exact (congrFun (L.intertwines n) (liftedDiscIterate L.map 0 n u)).symm

/-- The first, independent step of Proposition 4.8 (line 976): eventual
coincidence on the surface is equality of lifted iterates up to a deck map.
No limit functions or disputed subsequent inference are used. -/
theorem mem_grandOrbit_iff_deck (a b : unitDisc) :
    (L.cover 0).projection b ∈ F.grandOrbit ((L.cover 0).projection a) ↔
      ∃ n : ℕ, ∃ γ : discDeckGroup (L.cover n),
        liftedDiscIterate L.map 0 n a = γ.val.val (liftedDiscIterate L.map 0 n b) := by
  change (∃ n, F.orbit ((L.cover 0).projection a) n =
    F.orbit ((L.cover 0).projection b) n) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    rw [← L.lifted_orbit_projects n a, ← L.lifted_orbit_projects n b] at hn
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element (L.cover n)
      (liftedDiscIterate L.map 0 n b) (liftedDiscIterate L.map 0 n a) hn.symm
    exact ⟨n, γ, hγ.symm⟩
  · rintro ⟨n, γ, hγ⟩
    refine ⟨n, ?_⟩
    rw [← L.lifted_orbit_projects n a, ← L.lifted_orbit_projects n b, hγ]
    exact γ.property _

end PreferredDiscLift
end MCWDClassification
