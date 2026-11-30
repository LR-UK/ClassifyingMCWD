module
public import MCWDClassification.NilpotentStageFixedSets

@[expose] public section
open Set AreaDeficit.Surfaces
namespace MCWDClassification

/-- Conjugation inclusion transports fixed sets in the reverse direction,
without requiring equality of the two subgroups. -/
theorem fixedSet_mapsTo_of_conjugate_le
    (N M : Subgroup DiscAut) (e : DiscAut)
    (hn : N.map (MulAut.conj e⁻¹).toMonoidHom ≤ M) :
    MapsTo (discAutClosedSelfMap e) (discGroupClosedFixedSet M) (discGroupClosedFixedSet N) := by
  intro p hp n
  let m : DiscAut := e⁻¹ * n.val * e
  have hm : m ∈ M := by
    apply hn
    exact ⟨n.val, n.property, by simp [m]⟩
  have hfix := hp ⟨m, hm⟩
  have heq : n.val * e = e * m := by dsimp [m]; group
  calc
    discAutClosedSelfMap n.val (discAutClosedSelfMap e p) =
        discAutClosedSelfMap (n.val * e) p := (discAutClosedSelfMap_mul n.val e p).symm
    _ = discAutClosedSelfMap (e * m) p := by rw [heq]
    _ = discAutClosedSelfMap e (discAutClosedSelfMap m p) := discAutClosedSelfMap_mul e m p
    _ = discAutClosedSelfMap e p := congrArg (discAutClosedSelfMap e) hfix

/-- Adjacent nilpotent stages have the same boundary fixed set; the
conjugation inclusion then makes it invariant under inverse generators. -/
theorem nilpotent_stage_inverse_generator_preserves_fixedSet
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (hw : ρ w ≠ 1)
    (n : ℕ)
    (hn : Group.IsNilpotent ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ))
    (hn1 : Group.IsNilpotent ((Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A)).map ρ))
    (a : A) (ha : a ∈ S) :
    MapsTo (discAutClosedSelfMap (ρ a)⁻¹)
      (discBoundaryFixedPoints (ρ w)) (discBoundaryFixedPoints (ρ w)) := by
  have h := fixedSet_mapsTo_of_conjugate_le
    ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ)
    ((Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A)).map ρ) (ρ a)⁻¹
    (by simpa only [inv_inv] using conjugateStage_image_conjugate_le S w ρ n a ha)
  rw [nilpotent_conjugateStage_fixedSet_eq S w H hH ρ hρ hw n hn,
    nilpotent_conjugateStage_fixedSet_eq S w H hH ρ hρ hw (n + 1) hn1] at h
  exact h

end MCWDClassification
