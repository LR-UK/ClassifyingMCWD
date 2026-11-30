module
public import MCWDClassification.BoundaryPairCommutation
public import MCWDClassification.CommutingDiscBoundaryFixedPoints
public import MCWDClassification.FuchsianFixedPointFree

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A fixed-point-free disc automorphism preserving a pair fixes both points:
injectivity leaves only a swap, which the no-two-cycle theorem excludes. -/
theorem discAut_fixes_preserved_pair (e : DiscAut)
    (hf : e = 1 ∨ ∀ z : unitDisc, e.val z ≠ z)
    (p q : ClosedDisc) (hpq : p ≠ q)
    (hpair : MapsTo (discAutClosedSelfMap e) {p, q} {p, q}) :
    discAutClosedSelfMap e p = p ∧ discAutClosedSelfMap e q = q := by
  rcases hf with rfl | hf
  · simp only [discAutClosedSelfMap_one, and_self]
  have hp := hpair (by simp : p ∈ ({p, q} : Set ClosedDisc))
  have hq := hpair (by simp : q ∈ ({p, q} : Set ClosedDisc))
  simp only [mem_insert_iff, mem_singleton_iff] at hp hq
  rcases hp with hp | hp
  · refine ⟨hp, ?_⟩
    rcases hq with hq | hq
    · have heq : discAutClosedHomeomorph e q = discAutClosedHomeomorph e p := hq.trans hp.symm
      exact False.elim (hpq ((discAutClosedHomeomorph e).injective heq).symm)
    · exact hq
  · rcases hq with hq | hq
    · exact False.elim (discAut_no_closed_two_cycle e hf p q hpq hp hq)
    · have heq : discAutClosedHomeomorph e p = discAutClosedHomeomorph e q := hp.trans hq.symm
      exact False.elim (hpq ((discAutClosedHomeomorph e).injective heq))

/-- A group acting freely in the disc and preserving a boundary pair is abelian. -/
theorem discGroup_commute_of_preserved_boundary_pair (H : Subgroup DiscAut)
    (hf : ∀ e : H, e ≠ 1 → ∀ z : unitDisc, e.val.val z ≠ z)
    (a : Circle) (q : ClosedDisc) (hq : (q : ℂ) ≠ (a : ℂ))
    (hpair : ∀ e : H, MapsTo (discAutClosedSelfMap e.val)
      {(⟨a, by simp⟩ : ClosedDisc), q} {(⟨a, by simp⟩ : ClosedDisc), q}) :
    ∀ e f : H, Commute e.val f.val := by
  have hfixed (e : H) := discAut_fixes_preserved_pair e.val
    (show e.val = 1 ∨ ∀ z : unitDisc, e.val.val z ≠ z from by
      by_cases he : e = 1
      · exact Or.inl (congrArg (fun x : H => x.val) he)
      · exact Or.inr (hf e he))
    (⟨a, by simp⟩ : ClosedDisc) q
    (fun he => hq (congrArg (fun z : ClosedDisc => (z : ℂ)) he).symm) (hpair e)
  intro e f
  exact discAut_commute_of_two_boundary_fixed_points e.val f.val a q hq
    (hfixed e).1 (hfixed f).1 (hfixed e).2 (hfixed f).2

/-- The preserved-pair case for the approximating torsion-free Fuchsian groups. -/
theorem fuchsian_commute_of_preserved_boundary_pair (H : ClosedSubgroup DiscAut)
    (hH : IsTorsionFreeFuchsian H) (a : Circle) (q : ClosedDisc)
    (hq : (q : ℂ) ≠ (a : ℂ))
    (hpair : ∀ e : H, MapsTo (discAutClosedSelfMap e.val)
      {(⟨a, by simp⟩ : ClosedDisc), q} {(⟨a, by simp⟩ : ClosedDisc), q}) :
    ∀ e f : H, Commute e.val f.val :=
  discGroup_commute_of_preserved_boundary_pair H.toSubgroup
    (fun e he z => fuchsian_fixed_point_free H hH e he z) a q hq hpair

end MCWDClassification
