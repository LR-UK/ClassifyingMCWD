module
public import MCWDClassification.External.WanderingDynamics.MarkedSystem

@[expose] public section

/-!
# Finite and infinite approximation triangles

Every row has one actual open domain shared by all its entries. Interpolation
records both the marked value and the centered local degree. Finite levels
contain only their own data, so a tolerance depending on a finite triangle
cannot inspect future entries. Level zero has exactly one element.
-/

open Set

namespace WanderingDynamics

set_option autoImplicit false

/-- An open working neighbourhood of one compact model set. -/
structure ModelNeighborhood (Φ : MarkedHolomorphicSystem) (n : ℕ) where
  carrier : Set ℂ
  isOpen : IsOpen carrier
  contains_compact : Φ.compactSet n ⊆ carrier
  subset_domain : carrier ⊆ Φ.domain n

namespace ModelNeighborhood

theorem contains_marks {Φ : MarkedHolomorphicSystem} {n : ℕ}
    (U : ModelNeighborhood Φ n) : Φ.marks n ⊆ U.carrier :=
  (Φ.marks_subset_compact n).trans U.contains_compact

end ModelNeighborhood

/-- The finite data through level k. Row n has entries at times n<j≤k. -/
structure FiniteTriangle (Φ : MarkedHolomorphicSystem) (k : ℕ) where
  neighborhood : ∀ n : Fin k, ModelNeighborhood Φ n
  map : ∀ (n : Fin k) (j : Fin (k + 1)), (n : ℕ) < j → (neighborhood n).carrier → ℂ
  holomorphic : ∀ (n : Fin k) (j : Fin (k + 1)) (hnj : (n : ℕ) < j),
    FunctionTheory.IsHolomorphicFunctionOn (neighborhood n).carrier (map n j hnj)
  marked_value : ∀ (n : Fin k) (j : Fin (k + 1)) (hnj : (n : ℕ) < j) (c : Φ.marks n),
    map n j hnj ⟨c, (neighborhood n).contains_marks c.property⟩ =
      Φ.map n ⟨c, Φ.compact_subset_domain n (Φ.marks_subset_compact n c.property)⟩
  marked_degree : ∀ (n : Fin k) (j : Fin (k + 1)) (hnj : (n : ℕ) < j) (c : Φ.marks n),
    analyticOrderAt (fun z =>
      FunctionTheory.domainExtension (map n j hnj) z -
        FunctionTheory.domainExtension (map n j hnj) c) c =
      analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c

namespace FiniteTriangle

variable {Φ : MarkedHolomorphicSystem}

/-- Truncation discards every later entry and its row domains. -/
def restrict {k : ℕ} (T : FiniteTriangle Φ k) (j : ℕ) (hjk : j ≤ k) :
    FiniteTriangle Φ j where
  neighborhood n := T.neighborhood ⟨n, lt_of_lt_of_le n.isLt hjk⟩
  map n r hnr := T.map ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr
  holomorphic n r hnr := T.holomorphic
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr
  marked_value n r hnr c := T.marked_value
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr c
  marked_degree n r hnr c := T.marked_degree
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr c

theorem restrict_refl {k : ℕ} (T : FiniteTriangle Φ k) :
    T.restrict k le_rfl = T := by
  cases T
  rfl

theorem restrict_restrict {k : ℕ} (T : FiniteTriangle Φ k)
    {j i : ℕ} (hjk : j ≤ k) (hij : i ≤ j) :
    (T.restrict j hjk).restrict i hij = T.restrict i (hij.trans hjk) := rfl

/-- The unique empty history used at the first approximation step. -/
def empty (Φ : MarkedHolomorphicSystem) : FiniteTriangle Φ 0 where
  neighborhood n := Fin.elim0 n
  map n := Fin.elim0 n
  holomorphic n := Fin.elim0 n
  marked_value n := Fin.elim0 n
  marked_degree n := Fin.elim0 n

instance : Subsingleton (FiniteTriangle Φ 0) where
  allEq T S := by
    rcases T with ⟨U, f, hf, hval, hdeg⟩
    rcases S with ⟨V, g, hg, hval', hdeg'⟩
    have hUV : U = V := funext (fun n => Fin.elim0 n)
    cases hUV
    have hfg : f = g := funext (fun n => Fin.elim0 n)
    cases hfg
    rfl

theorem eq_empty (T : FiniteTriangle Φ 0) : T = empty Φ := Subsingleton.elim _ _

end FiniteTriangle

/-- An infinite triangle with fixed row domains, marked values and degrees. -/
structure InfiniteTriangle (Φ : MarkedHolomorphicSystem) where
  neighborhood : ∀ n : ℕ, ModelNeighborhood Φ n
  map : ∀ n j : ℕ, n < j → (neighborhood n).carrier → ℂ
  holomorphic : ∀ n j hnj,
    FunctionTheory.IsHolomorphicFunctionOn (neighborhood n).carrier (map n j hnj)
  marked_value : ∀ n j hnj (c : Φ.marks n),
    map n j hnj ⟨c, (neighborhood n).contains_marks c.property⟩ =
      Φ.map n ⟨c, Φ.compact_subset_domain n (Φ.marks_subset_compact n c.property)⟩
  marked_degree : ∀ n j hnj (c : Φ.marks n),
    analyticOrderAt (fun z =>
      FunctionTheory.domainExtension (map n j hnj) z -
        FunctionTheory.domainExtension (map n j hnj) c) c =
      analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c

namespace InfiniteTriangle

variable {Φ : MarkedHolomorphicSystem}

/-- Only data through the specified level are retained. -/
def finitePart (T : InfiniteTriangle Φ) (k : ℕ) : FiniteTriangle Φ k where
  neighborhood n := T.neighborhood n
  map n j hnj := T.map n j hnj
  holomorphic n j hnj := T.holomorphic n j hnj
  marked_value n j hnj c := T.marked_value n j hnj c
  marked_degree n j hnj c := T.marked_degree n j hnj c

theorem restrict_finitePart (T : InfiniteTriangle Φ) {i j : ℕ} (hij : i ≤ j) :
    (T.finitePart j).restrict i hij = T.finitePart i := rfl

end InfiniteTriangle
end WanderingDynamics
