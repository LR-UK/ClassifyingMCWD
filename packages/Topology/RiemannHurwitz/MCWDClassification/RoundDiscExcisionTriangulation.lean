module
public import MCWDClassification.JordanDomainDiscExcision
public import MCWDClassification.ClosedRoundDiscs

@[expose] public section
open Set Function Topology Metric
noncomputable section
namespace MCWDClassification

/-- A Jordan-domain core cut out by specified disjoint interior round
discs has an actual finite geometric triangulation. The specified radii
are retained, so this applies directly to the same compact target core
constructed in the proper-holomorphic branch-value excision. -/
theorem exists_finite_geometric_complex_round_disc_core
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (hSk : IsCompact (closure S)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hJD : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hSf : frontier S = ⋃ C ∈ s, C) (c : I → ℂ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hrS : ∀ i, closedBall (c i) (r i) ⊆ S)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)))) :
    ∃ (W : Type) (_ : Fintype W) (K : Geometry.SimplicialComplex ℝ (W → ℝ)),
      K.faces.Finite ∧ (∀ t ∈ K.faces, t.card ≤ 3) ∧
      Nonempty (K.space ≃ₜ ↥(closure S \ ⋃ i, ball (c i) (r i))) := by
  let O : I → Set ℂ := fun i => ball (c i) (r i)
  have hO : ∀ i, IsOpen (O i) := fun _ => isOpen_ball
  have hcl (i : I) : closure (O i) = closedBall (c i) (r i) := closure_ball _ (hr i).ne'
  have hOS (i : I) : closure (O i) ⊆ S := (hcl i).symm ▸ hrS i
  have hDisc (i : I) : IsClosedTopologicalDisc (closure (O i)) :=
    (hcl i).symm ▸ isClosedTopologicalDisc_closedBall (c i) (hr i)
  have hreg (i : I) : interior (closure (O i)) = O i := by
    rw [hcl i, interior_closedBall _ (hr i).ne']
  have hJF (i : I) : TauCeti.IsJordanCurve (frontier (O i)) := by
    change TauCeti.IsJordanCurve (frontier (ball (c i) (r i)))
    rw [frontier_ball _ (hr i).ne']
    exact TauCeti.isJordanCurve_sphere (c i) (hr i)
  have hOD : Pairwise (fun i j => Disjoint (closure (O i)) (closure (O j))) := by
    intro i j hij
    rw [hcl i, hcl j]
    exact hdis hij
  have hresult := exists_finite_geometric_complex_after_disc_excision
    hS hSc hSk s hJ hJD hSf O hO hOS hDisc hreg hJF hOD
  have hcore := (finite_disc_excision_closure_frontier hS O hO hOS hreg hOD).1
  rw [hcore] at hresult
  exact hresult

end MCWDClassification