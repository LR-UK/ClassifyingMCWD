module
public import MCWDClassification.ProperLevelLeaves
public import MCWDClassification.Systems

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- Properness in Proposition 5.3 persists under every finite system iterate. -/
theorem iterate_isProperMap (F : HyperbolicSystem)
    (hp : ∀ n, IsProperMap (F.map n)) (n k : ℕ) :
    IsProperMap (F.iterate n k) := by
  induction k with
  | zero => exact isProperMap_id
  | succ k ih => exact (hp (n + k)).comp ih

/--Source: source/MCWD.pdf.                  -/
theorem coordinate_eq_after_iterate (F : HyperbolicSystem)
    (u : ∀ n, F.U n → ℝ)
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x)) (n k : ℕ) :
    ∀ x, u n x = u (n + k) (F.iterate n k x) := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    exact (ih x).trans (hrec (n + k) (F.iterate n k x))

/--Source: source/MCWD.pdf.                        
                                                                          
                                                                          -/
theorem isCompact_leaf_of_compact_iterated_leaf (F : HyperbolicSystem)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (n k : ℕ) (a : F.U n)
    (ht : IsCompact (levelComponent (u (n + k)) (F.iterate n k a))) :
    IsCompact (levelComponent (u n) a) :=
  isCompact_levelComponent_of_proper (F.iterate n k) (u n) (u (n + k))
    (F.iterate_isProperMap hp n k) (u n).continuous
    (F.coordinate_eq_after_iterate (fun j => u j) hrec n k) a ht

end MCWDClassification.HyperbolicSystem
