module
public import Schoenflies.Graph.Degree
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Set Function
open scoped Graph BigOperators
namespace Graph

/-- The SAME finite degree-two boundary drawing has E=V, including native
parallel-edge semantics, directly by the already checked handshake lemma. -/
theorem edge_card_eq_vertex_card_of_degree_two
    {α β : Type*} (G : Graph α β) [G.Finite]
    (hdeg : ∀ x ∈ V(G),G.degree x = 2) :
    G.edgeFinset.card = G.vertexFinset.card := by
  classical
  have hs : ∑ x ∈ G.vertexFinset,G.degree x = 2 * G.vertexFinset.card := by
    calc
      ∑ x ∈ G.vertexFinset,G.degree x = ∑ _x ∈ G.vertexFinset,2 :=
        Finset.sum_congr rfl (fun x hx => hdeg x (mem_vertexFinset.mp hx))
      _ = 2 * G.vertexFinset.card := by simp [Nat.mul_comm]
  have hh := G.sum_degree_eq_two_mul_card_edgeFinset
  omega

/-- Every original tagged crosscut contributes EXACTLY one new named
edge; no labels, parallel edges or loops are discarded. -/
theorem tagged_crosscut_augmentation_edge_card
    {α β γ : Type*} (G : Graph α β) [G.Finite]
    (J : Graph α (β ⊕ γ)) [J.Finite] (T : Finset γ)
    (hE : E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set γ)) :
    J.edgeFinset.card = G.edgeFinset.card + T.card := by
  classical
  have hd : Disjoint (Sum.inl '' E(G)) (Sum.inr '' (T : Set γ)) := by
    apply disjoint_left.mpr
    rintro x ⟨a,_,rfl⟩ ⟨b,_,he⟩
    cases he
  rw [card_edgeFinset,hE,ncard_union_eq hd
    ((finite_edgeSet G).image Sum.inl) (T.finite_toSet.image Sum.inr),
    ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective,← card_edgeFinset]
  simp

/-- For the SAME augmented drawing the signed edge-minus-vertex count is
exactly the original crosscut count. This is ONLY handshake/tagged-edge
algebra after genuine degree2; no Euler/face bound is assumed. -/
theorem tagged_crosscut_augmentation_signed_defect
    {α β γ : Type*} (G : Graph α β) [G.Finite]
    (J : Graph α (β ⊕ γ)) [J.Finite] (T : Finset γ)
    (hdeg : ∀ x ∈ V(G),G.degree x = 2) (hV : V(J) = V(G))
    (hE : E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set γ)) :
    (J.edgeFinset.card : ℤ) - J.vertexFinset.card = (T.card : ℤ) := by
  have he := tagged_crosscut_augmentation_edge_card G J T hE
  have hb := edge_card_eq_vertex_card_of_degree_two G hdeg
  have hv : J.vertexFinset.card = G.vertexFinset.card := by
    rw [card_vertexFinset,card_vertexFinset,hV]
  omega

end Graph

