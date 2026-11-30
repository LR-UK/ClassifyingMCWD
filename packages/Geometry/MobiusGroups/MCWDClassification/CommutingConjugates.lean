module
public import MCWDClassification.NilpotentStagesCommutation

@[expose] public section
open Set AreaDeficit.Surfaces
namespace MCWDClassification

/-- Commutation with a conjugate makes the conjugating inverse preserve the
boundary fixed set. This uses the nonelliptic disc classification. -/
theorem inverse_preserves_fixedSet_of_commuting_conjugate
    (e r : DiscAut) (he : ∀ z : unitDisc, e.val z ≠ z)
    (hc : Commute e (r⁻¹ * e * r)) :
    MapsTo (discAutClosedSelfMap r⁻¹) (discBoundaryFixedPoints e)
      (discBoundaryFixedPoints e) := by
  have hf : ∀ z : unitDisc, (r⁻¹ * e * r).val z ≠ z := by
    intro z hz
    have h := congrArg (fun q : unitDisc => r.val q) hz
    have h' : e.val (r.val z) = r.val z := by
      simpa using h
    exact he (r.val z) h'
  have heq := discBoundaryFixedPoints_eq_of_commute e (r⁻¹ * e * r) he hf hc
  intro p hp
  rw [heq]
  exact ⟨discAutClosedMap_norm_eq_one r⁻¹ p hp.1,
    discAutClosed_conjugate_fixed r e p hp.2⟩

/-- For a Fuchsian representation, commuting with the generator conjugates
of a single nonidentity element forces the full image to commute. -/
theorem fuchsian_representation_commute_of_generator_conjugates
    {A : Type*} [Group A] (S : Set A) (hgen : Subgroup.closure S = ⊤)
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (w : A) (hw : ρ w ≠ 1)
    (hc : ∀ a ∈ S, Commute (ρ w) ((ρ a)⁻¹ * ρ w * ρ a)) :
    ∀ a b : A, Commute (ρ a) (ρ b) := by
  have hf : ∀ z : unitDisc, (ρ w).val z ≠ z :=
    fuchsian_fixed_point_free H hH ⟨ρ w, hρ ⟨w, rfl⟩⟩
      (fun h => hw (congrArg (fun e : H => e.val) h))
  have hfin : (discBoundaryFixedPoints (ρ w)).Finite := by
    rcases discBoundaryFixedPoints_singleton_or_pair (ρ w) hf with ⟨p, hs⟩ | ⟨p, q, _, hs⟩
    · rw [hs]; exact finite_singleton p
    · rw [hs]; exact (finite_singleton q).insert p
  apply fuchsian_representation_commute_of_preserved_fixedSet H hH ρ hρ w hw
  apply representation_preserves_finite_set_of_generators S hgen ρ _ hfin
  exact fun a ha => inverse_preserves_fixedSet_of_commuting_conjugate (ρ w) (ρ a) hf (hc a ha)

end MCWDClassification
