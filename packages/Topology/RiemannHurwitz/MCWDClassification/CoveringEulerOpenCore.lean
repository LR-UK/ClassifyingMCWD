module
public import MCWDClassification.CoveringEulerApplications

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The covering produced by analytic excision has target nested in the
original plane domain. Flattening that subtype by the existing embedding
homeomorphism gives the Euler formula for exactly the chosen plane core. -/
theorem finite_covering_euler_round_disc_core_in_domain
    (k : Type) [Field k] {X : Type} [TopologicalSpace X]
    {I : Type*} [Finite I] {S : Set ℂ} (hS : IsOpen S) (hSc : IsConnected S)
    (hSk : IsCompact (closure S)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hJD : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hSf : frontier S = ⋃ C ∈ s, C) (c : I → ℂ) (r : I → ℝ)
    (hr : ∀ i, 0 < r i) (hrS : ∀ i, closedBall (c i) (r i) ⊆ S)
    (hdis : Pairwise (fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))))
    (V : Set ℂ) (hKV : closure S \ ⋃ i, ball (c i) (r i) ⊆ V)
    (p : X → ↥((Subtype.val : V → ℂ) ⁻¹' (closure S \ ⋃ i, ball (c i) (r i))))
    (hp : IsCoveringMap p) (d : ℕ)
    (hdegree : ∀ y, ENat.card (p ⁻¹' {y}) = (d : ℕ∞)) :
    finiteHomologyType k (TopCat.of X) ∧
      eulerChar k (TopCat.of X) =
        (d : ℤ) * eulerChar k (TopCat.of ↥(closure S \ ⋃ i, ball (c i) (r i))) := by
  let Kset := closure S \ ⋃ i, ball (c i) (r i)
  let C : Set V := (Subtype.val : V → ℂ) ⁻¹' Kset
  have hrange : Kset ⊆ Set.range (Subtype.val : V → ℂ) := by
    intro z hz
    exact ⟨⟨z, hKV hz⟩, rfl⟩
  let eC : C ≃ₜ Kset := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  obtain ⟨W, iW, K, hK, _, ⟨eK⟩⟩ :=
    exists_finite_geometric_complex_round_disc_core hS hSc hSk s hJ hJD hSf c r hr hrS hdis
  let := iW
  let : Fintype K.faces := hK.fintype
  obtain ⟨hfin, hnat⟩ := finite_fibres_and_nat_card_of_encard p d hdegree
  obtain ⟨hH, hχ⟩ := finite_covering_euler_of_base_homeomorph k K
    (eK.trans eC.symm) p hp hfin d hnat
  refine ⟨hH, hχ.trans ?_⟩
  rw [eulerChar_eq_of_homeomorph k (X := TopCat.of C) (Y := TopCat.of Kset) eC]

end MCWDClassification
