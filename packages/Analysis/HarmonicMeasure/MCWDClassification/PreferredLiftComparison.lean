module
public import MCWDClassification.DiscAutomorphismGroup
public import MCWDClassification.PreferredLiftData

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Two pointed universal disc coverings differ by a holomorphic disc
automorphism, obtained by lifting in both directions. -/
theorem exists_pointed_disc_cover_change
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p q : DiscCover M) (a b : unitDisc)
    (hab : p.projection a = q.projection b) :
    ∃ e : DiscAut, e.val a = b ∧ q.projection ∘ e.val = p.projection := by
  let : LocallyPathConnectedSpace unitDisc := ChartedSpace.locallyPathConnectedSpace ℂ unitDisc
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  obtain ⟨h, ha, hfac, hh⟩ := exists_holomorphic_lift q.holomorphic q.covering
    p.holomorphic a b hab.symm
  obtain ⟨k, kb, kfac, hk⟩ := exists_holomorphic_lift p.holomorphic p.covering
    q.holomorphic b a hab
  have hkh : k ∘ h = id := p.covering.eq_of_comp_eq
    (hk.continuous.comp hh.continuous) continuous_id
    (by rw [← comp_assoc, kfac, hfac]; rfl) a (by simp [ha, kb])
  have hhk : h ∘ k = id := q.covering.eq_of_comp_eq
    (hh.continuous.comp hk.continuous) continuous_id
    (by rw [← comp_assoc, hfac, kfac]; rfl) b (by simp [ha, kb])
  let e : unitDisc ≃ₜ unitDisc :=
    { toFun := h
      invFun := k
      left_inv := fun x => congrFun hkh x
      right_inv := fun x => congrFun hhk x
      continuous_toFun := hh.continuous
      continuous_invFun := hk.continuous }
  exact ⟨⟨e, hh, hk⟩, ha, hfac⟩

/-- Preferred lifts based at the same orbit have compatible covering
changes. Compatibility of the lifted maps follows from uniqueness of lifts,
not from a separate conjugacy assumption. -/
theorem PreferredDiscLift.exists_pointed_comparison
    {F : HyperbolicSystem} {z : F.U 0} (P Q : PreferredDiscLift F z) :
    ∃ e : ℕ → DiscAut, ∀ n,
      (e n).val discZero = discZero ∧
      (Q.cover n).projection ∘ (e n).val = (P.cover n).projection ∧
      (e (n + 1)).val ∘ P.map n = Q.map n ∘ (e n).val := by
  have hex (n : ℕ) := exists_pointed_disc_cover_change (P.cover n) (Q.cover n)
    discZero discZero ((P.cover_zero n).trans (Q.cover_zero n).symm)
  choose e he0 he using hex
  refine ⟨e, fun n => ⟨he0 n, he n, ?_⟩⟩
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  refine (Q.cover (n + 1)).covering.eq_of_comp_eq
    ((e (n + 1)).val.continuous.comp (P.holomorphic n).continuous)
    ((Q.holomorphic n).continuous.comp (e n).val.continuous) ?_ discZero ?_
  · funext x
    change (Q.cover (n + 1)).projection ((e (n + 1)).val (P.map n x)) =
      (Q.cover (n + 1)).projection (Q.map n ((e n).val x))
    exact (congrFun (he (n + 1)) (P.map n x)).trans
      ((congrFun (P.intertwines n) x).symm.trans
        ((congrArg (F.map n) (congrFun (he n) x).symm).trans
          (congrFun (Q.intertwines n) ((e n).val x))))
  · simp only [comp_apply, P.map_zero, Q.map_zero, he0]

end MCWDClassification
