module
public import MCWDClassification.NetworkPieceCircleLengthPartition
public import MCWDClassification.SourceDualPhysicalPieceWeights
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology Graph ENNReal BigOperators
namespace MCWDClassification

/-- Literal mark-independent native vertex charges. The ORIGINAL source
circle integral partitions exactly over the SAME native graph; finiteness
and the REAL total are derived, not supplied as a charge dictionary. -/
theorem native_original_free_circle_length_sum
    {β : Type*} {C K W : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C) (hK : IsClosed K)
    (hW : MeasurableSet W) (b : Finset (Set ℂ)) (hJ : ∀ B ∈ b,TauCeti.IsJordanCurve B)
    (hdis : ∀ B ∈ b,∀ D ∈ b,B ≠ D → Disjoint B D)
    (hfront : frontier C = ⋃ B ∈ b,B) (hhits : (K ∩ frontier C).Finite)
    (Q : Graph (Set C) β) [Q.Finite]
    (hQV : V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ) (c : ℂ) {R : ℝ} (hR : 0 < R) (ρ : ℂ → ℝ≥0∞) :
    let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) c R
    let weight := fun S : Set C => TauCeti.circleLIntegral
      (((frontier ((Subtype.val : C → ℂ) '' S) ∩ (frontier C ∩ W)) \ K).indicator ρ) c R
    (∑ S ∈ Q.vertexFinset,weight S) = L ∧
      (L < ∞ → (∀ S ∈ V(Q),weight S < ∞) ∧
        (∀ S : Set C,0 ≤ (weight S).toReal) ∧
        (∑ S ∈ Q.vertexFinset,(weight S).toReal) = L.toReal) := by
  classical
  dsimp only
  let P := connectedComponentIn (C \ K) '' (C \ K)
  obtain ⟨e₀,_he₀⟩ := source_dual_vertex_physical_piece_equiv C K Q hQV
  have hP : P.Finite := by
    have : Finite P := Finite.of_equiv V(Q) e₀
    exact Set.toFinite P
  let := hP.fintype
  let L := TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) c R
  let weight := fun S : Set C => TauCeti.circleLIntegral
    (((frontier ((Subtype.val : C → ℂ) '' S) ∩ (frontier C ∩ W)) \ K).indicator ρ) c R
  let m := fun D : P => TauCeti.circleLIntegral
    (((frontier D.val ∩ (frontier C ∩ W)) \ K).indicator ρ) c R
  obtain ⟨_A,_hAm,_hAeq,_hAd,_hAc,hparts⟩ := finite_source_network_circle_length_partition
    hC hCc hK hW b hJ hdis hfront hP hhits c hR ρ
  obtain ⟨e,w,he,hw,hsum⟩ := source_dual_physical_piece_weight_sum C K Q hQV hP m
  have hsame (S : Set C) (hS : S ∈ V(Q)) : w S = weight S := by
    rw [hw ⟨S,hS⟩]
    dsimp only [m,weight]
    rw [he ⟨S,hS⟩]
  have htotal : (∑ S ∈ Q.vertexFinset,weight S) = L := by
    calc
      _ = ∑ S ∈ Q.vertexFinset,w S := Finset.sum_congr rfl (fun S hS =>
        (hsame S (Graph.mem_vertexFinset.mp hS)).symm)
      _ = ∑ D : P,m D := hsum
      _ = L := hparts.symm
  refine ⟨htotal,?_⟩
  intro hL
  have hweight (S : Set C) (hS : S ∈ V(Q)) : weight S < ∞ := by
    have hle : weight S ≤ ∑ T ∈ Q.vertexFinset,weight T :=
      Finset.single_le_sum (fun _ _ => by positivity) (Graph.mem_vertexFinset.mpr hS)
    exact (hle.trans_eq htotal).trans_lt hL
  refine ⟨hweight,(fun _ => ENNReal.toReal_nonneg),?_⟩
  have hs := ENNReal.toReal_sum (s := Q.vertexFinset) (f := weight)
    (fun S hS => (hweight S (Graph.mem_vertexFinset.mp hS)).ne)
  exact hs.symm.trans (congrArg ENNReal.toReal htotal)
end MCWDClassification
