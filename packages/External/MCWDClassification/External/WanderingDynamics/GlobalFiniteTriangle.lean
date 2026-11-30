module
public import MCWDClassification.External.WanderingDynamics.TriangleFunctions
public import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- A finite history of global approximants. Only entries through the current
level are stored. The public triangle is obtained by restricting each column
to the actual row domains. -/
@[ext] structure GlobalFiniteTriangle (Φ : MarkedHolomorphicSystem) (k : ℕ) where
  neighborhood : ∀ n : Fin k, ModelNeighborhood Φ n
  function : Fin (k + 1) → ℂ → ℂ
  holomorphic : ∀ (n : Fin k) (j : Fin (k + 1)), (n : ℕ) < j →
    AnalyticOnNhd ℂ (function j) (neighborhood n).carrier
  marked_value : ∀ (n : Fin k) (j : Fin (k + 1)), (n : ℕ) < j →
    ∀ c ∈ Φ.marks n, function j c = Φ.eval n c
  marked_degree : ∀ (n : Fin k) (j : Fin (k + 1)), (n : ℕ) < j →
    ∀ c ∈ Φ.marks n,
      analyticOrderAt (fun z => function j z - function j c) c =
        analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c

namespace GlobalFiniteTriangle

variable {Φ : MarkedHolomorphicSystem} {k : ℕ}

private theorem restricted_extension_germ {U : Set ℂ} (hU : IsOpen U)
    (f : ℂ → ℂ) {a : ℂ} (ha : a ∈ U) :
    FunctionTheory.domainExtension (fun z : U => f z) =ᶠ[𝓝 a] f := by
  filter_upwards [hU.mem_nhds ha] with z hz
  exact FunctionTheory.domainExtension_apply _ z hz

/-- Forget the global representatives and retain actual-domain row maps. -/
noncomputable def toTriangle (H : GlobalFiniteTriangle Φ k) : FiniteTriangle Φ k where
  neighborhood := H.neighborhood
  map n j _ z := H.function j z
  holomorphic n j hnj := FunctionTheory.isHolomorphicFunctionOn_restrict
    (H.neighborhood n).isOpen (H.holomorphic n j hnj).differentiableOn
  marked_value n j hnj c := by
    rw [H.marked_value n j hnj c c.property]
    exact Φ.eval_apply n c (Φ.compact_subset_domain n (Φ.marks_subset_compact n c.property))
  marked_degree n j hnj c := by
    have hg := restricted_extension_germ (H.neighborhood n).isOpen (H.function j)
      ((H.neighborhood n).contains_marks c.property)
    have hv : FunctionTheory.domainExtension (fun z : (H.neighborhood n).carrier =>
        H.function j z) c = H.function j c :=
      FunctionTheory.domainExtension_apply _ c ((H.neighborhood n).contains_marks c.property)
    have he : (fun z => FunctionTheory.domainExtension
        (fun z : (H.neighborhood n).carrier => H.function j z) z -
        FunctionTheory.domainExtension (fun z : (H.neighborhood n).carrier => H.function j z) c)
        =ᶠ[𝓝 (c : ℂ)] (fun z => H.function j z - H.function j c) := by
      filter_upwards [hg] with z hz
      rw [hz, hv]
    exact (analyticOrderAt_congr he).trans (H.marked_degree n j hnj c c.property)

theorem currentEval_eq (H : GlobalFiniteTriangle Φ k) (n : Fin k)
    {z : ℂ} (hz : z ∈ (H.neighborhood n).carrier) :
    H.toTriangle.currentEval n z = H.function (Fin.last k) z := by
  exact FunctionTheory.domainExtension_apply _ z hz

def empty (Φ : MarkedHolomorphicSystem) (f : ℂ → ℂ) : GlobalFiniteTriangle Φ 0 where
  neighborhood n := Fin.elim0 n
  function _ := f
  holomorphic n := Fin.elim0 n
  marked_value n := Fin.elim0 n
  marked_degree n := Fin.elim0 n

def appendNeighborhood (H : GlobalFiniteTriangle Φ k) (U : ModelNeighborhood Φ k) :
    ∀ n : Fin (k + 1), ModelNeighborhood Φ n :=
  Fin.lastCases U H.neighborhood

theorem appendNeighborhood_castSucc (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (n : Fin k) :
    H.appendNeighborhood U n.castSucc = H.neighborhood n := by
  simp only [appendNeighborhood, Fin.lastCases_castSucc]

theorem appendNeighborhood_last (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) :
    H.appendNeighborhood U (Fin.last k) = U := by
  simp only [appendNeighborhood, Fin.lastCases_last]

/-- Append one global approximant after establishing its regularity and
interpolation on all current row domains. -/
def extend (H : GlobalFiniteTriangle Φ k) (U : ModelNeighborhood Φ k) (g : ℂ → ℂ)
    (hg : ∀ n : Fin (k + 1), AnalyticOnNhd ℂ g (H.appendNeighborhood U n).carrier)
    (hv : ∀ n : Fin (k + 1), ∀ c ∈ Φ.marks n, g c = Φ.eval n c)
    (hd : ∀ n : Fin (k + 1), ∀ c ∈ Φ.marks n,
      analyticOrderAt (fun z => g z - g c) c =
        analyticOrderAt (fun z => Φ.eval n z - Φ.eval n c) c) :
    GlobalFiniteTriangle Φ (k + 1) := by
  refine {
    neighborhood := H.appendNeighborhood U
    function := Fin.lastCases g H.function
    holomorphic := ?_
    marked_value := ?_
    marked_degree := ?_
  }
  · intro n j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      simpa only [Fin.lastCases_last] using hg n
    · refine Fin.lastCases ?_ (fun i => ?_) n
      · intro h
        have hj := j.isLt
        simp only [Fin.val_last, Fin.val_castSucc] at h
        omega
      · intro h
        simpa only [Fin.lastCases_castSucc, appendNeighborhood_castSucc] using
          H.holomorphic i j h
  · intro n j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _ c hc
      simpa only [Fin.lastCases_last] using hv n c hc
    · refine Fin.lastCases ?_ (fun i => ?_) n
      · intro h
        have hj := j.isLt
        simp only [Fin.val_last, Fin.val_castSucc] at h
        omega
      · intro h c hc
        simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using H.marked_value i j h c hc
  · intro n j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _ c hc
      simpa only [Fin.lastCases_last] using hd n c hc
    · refine Fin.lastCases ?_ (fun i => ?_) n
      · intro h
        have hj := j.isLt
        simp only [Fin.val_last, Fin.val_castSucc] at h
        omega
      · intro h c hc
        simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using H.marked_degree i j h c hc

theorem extend_function_last (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (g : ℂ → ℂ) (hg hv hd) :
    (H.extend U g hg hv hd).function (Fin.last (k + 1)) = g := by
  simp only [extend, Fin.lastCases_last]

theorem extend_function_castSucc (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (g : ℂ → ℂ) (hg hv hd) (j : Fin (k + 1)) :
    (H.extend U g hg hv hd).function j.castSucc = H.function j := by
  simp only [extend, Fin.lastCases_castSucc]

def restrict (H : GlobalFiniteTriangle Φ k) (j : ℕ) (hjk : j ≤ k) :
    GlobalFiniteTriangle Φ j where
  neighborhood n := H.neighborhood ⟨n, lt_of_lt_of_le n.isLt hjk⟩
  function r := H.function ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩
  holomorphic n r hnr := H.holomorphic
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr
  marked_value n r hnr := H.marked_value
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr
  marked_degree n r hnr := H.marked_degree
    ⟨n, lt_of_lt_of_le n.isLt hjk⟩
    ⟨r, lt_of_lt_of_le r.isLt (Nat.succ_le_succ hjk)⟩ hnr

theorem restrict_refl (H : GlobalFiniteTriangle Φ k) :
    H.restrict k le_rfl = H := by
  cases H
  rfl

theorem restrict_restrict (H : GlobalFiniteTriangle Φ k)
    {j i : ℕ} (hjk : j ≤ k) (hij : i ≤ j) :
    (H.restrict j hjk).restrict i hij = H.restrict i (hij.trans hjk) := rfl

theorem toTriangle_restrict (H : GlobalFiniteTriangle Φ k) (j : ℕ) (hjk : j ≤ k) :
    (H.restrict j hjk).toTriangle = H.toTriangle.restrict j hjk := rfl

theorem restrict_extend (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (g : ℂ → ℂ) (hg hv hd) :
    (H.extend U g hg hv hd).restrict k (Nat.le_succ k) = H := by
  apply GlobalFiniteTriangle.ext
  · funext n
    exact H.appendNeighborhood_castSucc U n
  · funext j
    exact H.extend_function_castSucc U g hg hv hd j

theorem extend_restrict (H : GlobalFiniteTriangle Φ k)
    (U : ModelNeighborhood Φ k) (g : ℂ → ℂ) (hg hv hd) :
    (H.extend U g hg hv hd).toTriangle.restrict k (Nat.le_succ k) = H.toTriangle := by
  rw [← toTriangle_restrict, restrict_extend]

end GlobalFiniteTriangle
end WanderingDynamics
