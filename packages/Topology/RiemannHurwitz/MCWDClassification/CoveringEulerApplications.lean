module
public import MCWDClassification.CoveringEulerHomeomorph
public import MCWDClassification.RoundDiscExcisionTriangulation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- A finite extended-cardinal degree supplies actual fibre finiteness
as well as the natural-cardinal degree used in the Euler count. -/
theorem finite_fibres_and_nat_card_of_encard
    {X Y : Type*} (p : X → Y) (d : ℕ)
    (hdegree : ∀ y : Y, ENat.card (p ⁻¹' {y}) = (d : ℕ∞)) :
    (∀ y : Y, (p ⁻¹' {y}).Finite) ∧
      ∀ y : Y, Nat.card {x : X // p x = y} = d := by
  classical
  have hfinite (y : Y) : Finite ↥(p ⁻¹' {y}) :=
    ENat.card_lt_top.mp (by rw [hdegree y]; simp)
  refine ⟨fun y => by let := hfinite y; exact Set.toFinite _, ?_⟩
  intro y
  let := hfinite y
  let := Fintype.ofFinite ↥(p ⁻¹' {y})
  have hc : (Fintype.card ↥(p ⁻¹' {y}) : ℕ∞) = (d : ℕ∞) := by
    simpa only [ENat.card_eq_coe_fintype_card] using hdegree y
  have hn : Fintype.card ↥(p ⁻¹' {y}) = d := by exact_mod_cast hc
  change Nat.card ↥(p ⁻¹' {y}) = d
  rw [Nat.card_eq_fintype_card]
  exact hn

/-- Euler multiplicativity applies to the same actual round-disc core
used in branch-value excision. Its triangulation and fibre finiteness are
constructed rather than additional assumptions. -/
theorem finite_covering_euler_round_disc_core
    (k : Type) [Field k] {X : Type} [TopologicalSpace X]
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (hSk : IsCompact (closure S)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hJD : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hSf : frontier S = ⋃ C ∈ s, C) (c : I → ℂ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hrS : ∀ i, closedBall (c i) (r i) ⊆ S)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))))
    (p : X → ↥(closure S \ ⋃ i, ball (c i) (r i))) (hp : IsCoveringMap p)
    (d : ℕ) (hdegree : ∀ y, ENat.card (p ⁻¹' {y}) = (d : ℕ∞)) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        (d : ℤ) * eulerChar k (TopCat.of ↥(closure S \ ⋃ i, ball (c i) (r i))) := by
  obtain ⟨W, iW, K, hK, _, ⟨e⟩⟩ :=
    exists_finite_geometric_complex_round_disc_core hS hSc hSk s hJ hJD hSf c r hr hrS hdis
  let := iW
  let : Fintype K.faces := hK.fintype
  obtain ⟨hfin, hnat⟩ := finite_fibres_and_nat_card_of_encard p d hdegree
  exact finite_covering_euler_of_base_homeomorph k K e p hp hfin d hnat

end MCWDClassification
