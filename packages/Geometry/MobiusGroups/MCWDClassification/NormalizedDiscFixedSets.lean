module
public import MCWDClassification.GeometricElementaryCriterion
public import Mathlib.Tactic.Group

@[expose] public section
open Set
noncomputable section
namespace MCWDClassification

/-- Common fixed points of a subgroup in the closed-disc compactification. -/
def discGroupClosedFixedSet (N : Subgroup DiscAut) : Set ClosedDisc :=
  {p | ∀ n : N, discAutClosedSelfMap n.val p = p}

/-- The common fixed-point set is closed. -/
theorem discGroupClosedFixedSet_isClosed (N : Subgroup DiscAut) :
    IsClosed (discGroupClosedFixedSet N) := by
  simp only [discGroupClosedFixedSet, Set.ofPred_forall]
  exact isClosed_iInter (fun n => isClosed_eq (discAutClosedSelfMap n.val).continuous continuous_id)

/-- Conjugation invariance transports the entire common fixed-point set. -/
theorem discGroupClosedFixedSet_mapsTo (N : Subgroup DiscAut) (e : DiscAut)
    (hn : N.map (MulAut.conj e⁻¹).toMonoidHom ≤ N) :
    MapsTo (discAutClosedSelfMap e) (discGroupClosedFixedSet N) (discGroupClosedFixedSet N) := by
  intro p hp n
  let m : DiscAut := e⁻¹ * n.val * e
  have hm : m ∈ N := by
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

/-- A unique common fixed point is fixed by every automorphism normalizing the subgroup. -/
theorem normalized_unique_closed_fixed_point (N : Subgroup DiscAut) (e : DiscAut)
    (hn : N.map (MulAut.conj e⁻¹).toMonoidHom ≤ N)
    (p : ClosedDisc) (hp : discGroupClosedFixedSet N = {p}) :
    discAutClosedSelfMap e p = p := by
  have h := discGroupClosedFixedSet_mapsTo N e hn
  rw [hp] at h
  exact h (Set.mem_singleton p)

/-- A normalizing group inherits a unique common fixed point, hence the
verified geometric elementary criterion. -/
theorem geometricElementary_of_normalized_unique_fixed_point
    (K N : Subgroup DiscAut)
    (hn : ∀ e : K, N.map (MulAut.conj e.val⁻¹).toMonoidHom ≤ N)
    (p : ClosedDisc) (hp : discGroupClosedFixedSet N = {p}) : DiscGeometricElementary K := by
  exact Or.inl ⟨p, fun e => normalized_unique_closed_fixed_point N e.val (hn e) p hp⟩

/-- A two-point common fixed set on the circle is preserved by the normalizing group. -/
theorem elementaryData_of_normalized_boundary_fixed_pair
    (K N : Subgroup DiscAut)
    (hn : ∀ e : K, N.map (MulAut.conj e.val⁻¹).toMonoidHom ≤ N)
    (a b : Circle) (hab : a ≠ b)
    (hp : discGroupClosedFixedSet N =
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩}) : DiscElementaryData K := by
  refine Or.inr (Or.inr ⟨a, b, hab, ?_⟩)
  intro e
  rw [← hp]
  exact discGroupClosedFixedSet_mapsTo N e.val (hn e)

end MCWDClassification
