module
public import MCWDClassification.FiniteSetGeneratorInvariance

@[expose] public section
open Set AreaDeficit.Surfaces
namespace MCWDClassification

/-- A Fuchsian representation preserving the boundary fixed set of a
nonidentity image is commutative. Freeness excludes swapping the two endpoints. -/
theorem fuchsian_representation_commute_of_preserved_fixedSet
    {A : Type*} [Group A] (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (w : A) (hw : ρ w ≠ 1)
    (hp : ∀ a : A, MapsTo (discAutClosedSelfMap (ρ a))
      (discBoundaryFixedPoints (ρ w)) (discBoundaryFixedPoints (ρ w))) :
    ∀ a b : A, Commute (ρ a) (ρ b) := by
  have hf (a : A) (ha : ρ a ≠ 1) : ∀ z : unitDisc, (ρ a).val z ≠ z :=
    fuchsian_fixed_point_free H hH ⟨ρ a, hρ ⟨a, rfl⟩⟩
      (fun h => ha (congrArg (fun e : H => e.val) h))
  have hex : ∃ p : ClosedDisc, ‖(p : ℂ)‖ = 1 ∧ ∀ a : A, discAutClosedSelfMap (ρ a) p = p := by
    rcases discBoundaryFixedPoints_singleton_or_pair (ρ w) (hf w hw) with ⟨p, hs⟩ | ⟨p, q, hpq, hs⟩
    · have hm : p ∈ discBoundaryFixedPoints (ρ w) := by rw [hs]; simp
      refine ⟨p, hm.1, ?_⟩
      intro a
      have h := hp a hm
      simpa only [hs, mem_singleton_iff] using h
    · have hm : p ∈ discBoundaryFixedPoints (ρ w) := by rw [hs]; simp
      refine ⟨p, hm.1, ?_⟩
      intro a
      have ha : ρ a = 1 ∨ ∀ z : unitDisc, (ρ a).val z ≠ z := by
        by_cases h : ρ a = 1
        · exact Or.inl h
        · exact Or.inr (hf a h)
      exact (discAut_fixes_preserved_pair (ρ a) ha p q hpq (by simpa only [hs] using hp a)).1
  obtain ⟨p, hnorm, hpfix⟩ := hex
  apply fuchsian_representation_elementaryData_commute H hH ρ hρ
  let q : Circle := ⟨(p : ℂ), mem_sphere_zero_iff_norm.mpr hnorm⟩
  refine Or.inr (Or.inl ⟨q, ?_⟩)
  intro e
  obtain ⟨a, ha⟩ := e.property
  have h := hpfix a
  rw [ha] at h
  exact congrArg (fun z : ClosedDisc => (z : ℂ)) h

/-- The finite-stage part of the small-element argument is sufficient for
commutativity once two adjacent stages are nilpotent. Nilpotency is not
assumed as an axiom or asserted to follow here from smallness. -/
theorem fuchsian_representation_commute_of_nilpotent_stages
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (hgen : Subgroup.closure (S : Set A) = ⊤)
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (hw : ρ w ≠ 1)
    (n : ℕ)
    (hn : Group.IsNilpotent ((Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ))
    (hn1 : Group.IsNilpotent ((Subgroup.closure (finiteConjugateStage S w (n + 1) : Set A)).map ρ)) :
    ∀ a b : A, Commute (ρ a) (ρ b) := by
  have hf : ∀ z : unitDisc, (ρ w).val z ≠ z :=
    fuchsian_fixed_point_free H hH ⟨ρ w, hρ ⟨w, rfl⟩⟩
      (fun h => hw (congrArg (fun e : H => e.val) h))
  have hfin : (discBoundaryFixedPoints (ρ w)).Finite := by
    rcases discBoundaryFixedPoints_singleton_or_pair (ρ w) hf with ⟨p, hs⟩ | ⟨p, q, _, hs⟩
    · rw [hs]; exact finite_singleton p
    · rw [hs]; exact (finite_singleton q).insert p
  apply fuchsian_representation_commute_of_preserved_fixedSet H hH ρ hρ w hw
  apply representation_preserves_finite_set_of_generators (S : Set A) hgen ρ _ hfin
  exact fun a ha => nilpotent_stage_inverse_generator_preserves_fixedSet S w H hH ρ hρ hw n hn hn1 a ha

end MCWDClassification
