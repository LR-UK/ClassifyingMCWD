module
public import MCWDClassification.PreferredLiftComparison
public import MCWDClassification.GrandOrbits

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Stepwise comparison of two lifted systems persists under every finite
iterate, including iterates beginning at an arbitrary time. -/
theorem liftedDiscIterate_comparison
    (g h : ℕ → unitDisc → unitDisc) (e : ℕ → DiscAut)
    (he : ∀ n, (e (n + 1)).val ∘ g n = h n ∘ (e n).val)
    (k n : ℕ) (a : unitDisc) :
    (e (k + n)).val (liftedDiscIterate g k n a) =
      liftedDiscIterate h k n ((e k).val a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (e (k + n + 1)).val (g (k + n) (liftedDiscIterate g k n a)) =
      h (k + n) (liftedDiscIterate h k n ((e k).val a))
    exact (congrFun (he (k + n)) (liftedDiscIterate g k n a)).trans
      (congrArg (h (k + n)) ih)

/-- Preferred lifts with different base points admit compatible covering
changes. The origin is sent to the orbit of a chosen lift of the first
base point under the second lifted system. -/
theorem PreferredDiscLift.exists_comparison_of_base_points
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w) :
    ∃ (b : unitDisc) (e : ℕ → DiscAut),
      (Q.cover 0).projection b = z ∧
      (∀ n, (e n).val discZero = liftedDiscIterate Q.map 0 n b ∧
        (Q.cover n).projection ∘ (e n).val = (P.cover n).projection ∧
        (e (n + 1)).val ∘ P.map n = Q.map n ∘ (e n).val) ∧
      ∀ k n a, (e (k + n)).val (liftedDiscIterate P.map k n a) =
        liftedDiscIterate Q.map k n ((e k).val a) := by
  obtain ⟨b, hb⟩ := (Q.cover 0).surjective z
  have hproj (n : ℕ) : (P.cover n).projection discZero =
      (Q.cover n).projection (liftedDiscIterate Q.map 0 n b) := by
    rw [P.cover_zero, Q.lifted_orbit_projects, hb]
  choose e he0 he using fun n => exists_pointed_disc_cover_change
    (P.cover n) (Q.cover n) discZero (liftedDiscIterate Q.map 0 n b) (hproj n)
  have hi (n : ℕ) : (e (n + 1)).val ∘ P.map n = Q.map n ∘ (e n).val := by
    let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
    refine (Q.cover (n + 1)).covering.eq_of_comp_eq
      ((e (n + 1)).val.continuous.comp (P.holomorphic n).continuous)
      ((Q.holomorphic n).continuous.comp (e n).val.continuous) ?_ discZero ?_
    · funext a
      exact (congrFun (he (n + 1)) (P.map n a)).trans
        ((congrFun (P.intertwines n) a).symm.trans
          ((congrArg (F.map n) (congrFun (he n) a).symm).trans
            (congrFun (Q.intertwines n) ((e n).val a))))
    · simp only [comp_apply, P.map_zero, he0, liftedDiscIterate, Nat.zero_add]
  exact ⟨b, e, hb, (fun n => ⟨he0 n, he n, hi n⟩),
    liftedDiscIterate_comparison P.map Q.map e hi⟩

end MCWDClassification
