module
public import MCWDClassification.NestedOpenPropertyExhaustion
public import MCWDClassification.ComplexIndexedRegularPolygonalQTarget
public import MCWDClassification.CompactConnectedPlaneSeeds
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- A nested, compact-cofinal regular target exhaustion, with the ENTIRE
actual polygonal boundary/q-cut network avoiding the prescribed countable
set at EVERY stage. All witnesses, including the two simply connected
cells, are derived from the checked target factory and chosen independently
of all later source radii. No target/cut/regularity/avoidance premise. -/
theorem exists_complex_indexed_regular_polygonal_q_exhaustion
    {G N : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G) (hN : N.Countable)
    (B : ℕ → Set ℂ) (hBk : ∀ k,IsCompact (B k)) (hBG : ∀ k,B k ⊆ G) :
    let H := EremenkosConjecture.complexPlaneHomeomorph
    ∃ Ω : ℕ → Set ℂ,Monotone Ω ∧ (⋃ k,Ω k) = G ∧
      (∀ k,IsOpen (Ω k) ∧ IsConnected (Ω k) ∧ IsCompact (closure (Ω k)) ∧
        closure (Ω k) ⊆ G ∧ B k ⊆ Ω k ∧
        let D := Ω k
          ∃ (s : Finset (Set ℂ)) (T : Finset (Set Plane)) (A : T → Set ℂ) (p q : T → ℂ),
            (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
            (∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D) ∧ frontier D = ⋃ C ∈ s,C ∧
            T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
            (∀ i,A i ⊆ closure D) ∧
            (∀ i,IsPolygonal (H '' A i)) ∧
            (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
            (∀ i,p i ≠ q i ∧ p i ∈ frontier D ∧ q i ∈ frontier D) ∧
            (∀ i,A i \ {p i,q i} ⊆ D) ∧
            (∀ i,A i ∩ frontier D = {p i,q i}) ∧
            Pairwise (Disjoint on A) ∧ Disjoint (frontier D ∪ ⋃ i,A i) N ∧
            (∀ x ∈ sphereComplement D,∃ y ∈ sphereComplement G,
              y ∈ connectedComponentIn (sphereComplement D) x) ∧
            ∃ l ∈ D \ ⋃ i,A i,∃ r ∈ D \ ⋃ i,A i,
              connectedComponentIn (D \ ⋃ i,A i) l ≠ connectedComponentIn (D \ ⋃ i,A i) r ∧
              connectedComponentIn (D \ ⋃ i,A i) '' (D \ ⋃ i,A i) =
                {connectedComponentIn (D \ ⋃ i,A i) l,connectedComponentIn (D \ ⋃ i,A i) r} ∧
              ∀ x ∈ D \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (D \ ⋃ i,A i) x)) ∧
      (∀ k,closure (Ω k) ⊆ Ω (k+1)) ∧
      ∀ K : Set ℂ,IsCompact K → K ⊆ G → ∃ k,K ⊆ Ω k := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let P : Set ℂ → Prop := fun D =>
    ∃ (s : Finset (Set ℂ)) (T : Finset (Set Plane)) (A : T → Set ℂ) (p q : T → ℂ),
      (∀ C ∈ s,TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = H '' C) ∧
      (∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D) ∧ frontier D = ⋃ C ∈ s,C ∧
      T.card = s.card ∧ (∀ i,H '' A i = i.val) ∧
      (∀ i,A i ⊆ closure D) ∧
      (∀ i,IsPolygonal (H '' A i)) ∧
      (∀ i,IsArcBetween (H '' A i) (H (p i)) (H (q i))) ∧
      (∀ i,p i ≠ q i ∧ p i ∈ frontier D ∧ q i ∈ frontier D) ∧
      (∀ i,A i \ {p i,q i} ⊆ D) ∧
      (∀ i,A i ∩ frontier D = {p i,q i}) ∧
      Pairwise (Disjoint on A) ∧ Disjoint (frontier D ∪ ⋃ i,A i) N ∧
      (∀ x ∈ sphereComplement D,∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement D) x) ∧
      ∃ l ∈ D \ ⋃ i,A i,∃ r ∈ D \ ⋃ i,A i,
        connectedComponentIn (D \ ⋃ i,A i) l ≠ connectedComponentIn (D \ ⋃ i,A i) r ∧
        connectedComponentIn (D \ ⋃ i,A i) '' (D \ ⋃ i,A i) =
          {connectedComponentIn (D \ ⋃ i,A i) l,connectedComponentIn (D \ ⋃ i,A i) r} ∧
        ∀ x ∈ D \ ⋃ i,A i,IsSimplyConnected (connectedComponentIn (D \ ⋃ i,A i) x)
  apply exists_nested_open_exhaustion_with_property hG P ?_ B hBk hBG
  intro K hK hKG
  obtain ⟨L,hLk,hLc,hKL,hLG⟩ := exists_compact_connected_plane_seed hK hG hGc hKG
  obtain ⟨D,s,T,A,p,q,ho,hc,hcl,hLD,hDG,hrest⟩ :=
    exists_complex_indexed_regular_polygonal_q_target hLk hLc hG hLG hN
  exact ⟨D,ho,hc,hcl,hDG,hKL.trans hLD,s,T,A,p,q,hrest⟩
end MCWDClassification
