module
public import MCWDClassification.ProperNetworkFreeBoundaryPartition
public import TauCeti.MeasureTheory.Integral.CircleLIntegral
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace MCWDClassification
/-- Literal angular form of a circle integral restricted to a measurable
source carrier. No regularity of the weight or loss of multiplicity. -/
theorem circleLIntegral_indicator_restricted_angular
    (ρ : ℂ → ℝ≥0∞) {S : Set ℂ} (hS : MeasurableSet S) (c : ℂ) (R : ℝ) :
    TauCeti.circleLIntegral (S.indicator ρ) c R = ENNReal.ofReal R *
      ∫⁻ θ in (circleMap c R ⁻¹' S) ∩ Ioo (-Real.pi) Real.pi,ρ (circleMap c R θ) := by
  rw [TauCeti.circleLIntegral_def]
  congr 1
  have hh : (fun θ => S.indicator ρ (circleMap c R θ)) =
      (circleMap c R ⁻¹' S).indicator (fun θ => ρ (circleMap c R θ)) := by
    funext θ
    rfl
  rw [hh]
  exact setLIntegral_indicator (hS.preimage (continuous_circleMap c R).measurable) _

/-- Construct the actual finite source-piece angular partition and sum the
ORIGINAL circle density exactly. The finite network/frontier hits are null;
all other source boundary points have one derived occupied piece. No source
partition or relative-length identity is an input. -/
theorem finite_source_network_circle_length_partition
    {C K W : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C) (hK : IsClosed K)
    (hW : MeasurableSet W) (b : Finset (Set ℂ)) (hJ : ∀ A ∈ b,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ b,∀ D ∈ b,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ b,A)
    (hpieces : (connectedComponentIn (C \ K) '' (C \ K)).Finite)
    (hhits : (K ∩ frontier C).Finite) (c : ℂ) {R : ℝ} (hR : 0 < R) (ρ : ℂ → ℝ≥0∞) :
    let P := connectedComponentIn (C \ K) '' (C \ K)
    letI := hpieces.fintype
    let γ := circleMap c R
    let Θ := (γ ⁻¹' (frontier C ∩ W)) ∩ Ioo (-Real.pi) Real.pi
    ∃ A : P → Set ℝ,(∀ D,MeasurableSet (A D)) ∧
      (∀ D,A D = (γ ⁻¹' ((frontier D.val ∩ (frontier C ∩ W)) \ K)) ∩ Ioo (-Real.pi) Real.pi) ∧
      Pairwise (Disjoint on A) ∧ (⋃ D,A D) = Θ \ γ ⁻¹' K ∧
      TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) c R =
        ∑ D : P,TauCeti.circleLIntegral (((frontier D.val ∩ (frontier C ∩ W)) \ K).indicator ρ) c R := by
  classical
  let P := connectedComponentIn (C \ K) '' (C \ K)
  let := hpieces.fintype
  let γ := circleMap c R
  let Θ := (γ ⁻¹' (frontier C ∩ W)) ∩ Ioo (-Real.pi) Real.pi
  let B := fun D : P => (frontier D.val ∩ (frontier C ∩ W)) \ K
  let A := fun D : P => γ ⁻¹' B D ∩ Ioo (-Real.pi) Real.pi
  have hBm (D : P) : MeasurableSet (B D) :=
    (isClosed_frontier.measurableSet.inter (isClosed_frontier.measurableSet.inter hW)).diff hK.measurableSet
  have hAm (D : P) : MeasurableSet (A D) :=
    ((hBm D).preimage (continuous_circleMap c R).measurable).inter measurableSet_Ioo
  have hunique := finite_cut_pieces_free_boundary_partition hC hCc hK b hJ hdis hfront hpieces
  have hAd : Pairwise (Disjoint on A) := by
    intro D E hDE
    apply disjoint_left.mpr
    rintro θ ⟨hθD,_⟩ ⟨hθE,_⟩
    obtain ⟨F,_hF,huniq⟩ := hunique (γ θ) ⟨hθD.1.2.1,hθD.2⟩
    have hDF := huniq D.val ⟨D.property,hθD.1.1⟩
    have hEF := huniq E.val ⟨E.property,hθE.1.1⟩
    exact hDE (Subtype.ext (hDF.trans hEF.symm))
  have hAc : (⋃ D,A D) = Θ \ γ ⁻¹' K := by
    ext θ
    constructor
    · intro hθ
      obtain ⟨D,hD⟩ := mem_iUnion.mp hθ
      exact ⟨⟨hD.1.1.2,hD.2⟩,hD.1.2⟩
    · rintro ⟨⟨hθC,hθang⟩,hθK⟩
      obtain ⟨D,hD,_huniq⟩ := hunique (γ θ) ⟨hθC.1,hθK⟩
      exact mem_iUnion.mpr ⟨⟨D,hD.1⟩,⟨⟨⟨hD.2,hθC⟩,hθK⟩,hθang⟩⟩
  have hγi : InjOn γ (Ioo (-Real.pi) Real.pi) :=
    (injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)).mono Ioo_subset_Ico_self
  have hmap : MapsTo γ (Ioo (-Real.pi) Real.pi ∩ γ ⁻¹' (K ∩ frontier C)) (K ∩ frontier C) := fun _ h => h.2
  have hfinite : (Ioo (-Real.pi) Real.pi ∩ γ ⁻¹' (K ∩ frontier C)).Finite :=
    Set.Finite.of_injOn hmap (hγi.mono inter_subset_left) hhits
  have hremove : (∫⁻ θ in Θ,ρ (γ θ)) = ∫⁻ θ in Θ \ γ ⁻¹' K,ρ (γ θ) := by
    apply setLIntegral_congr
    filter_upwards [hfinite.countable.ae_notMem (volume : Measure ℝ)] with θ hθ
    apply propext
    constructor
    · intro hΘ
      exact ⟨hΘ,fun hKθ => hθ ⟨hΘ.2,⟨hKθ,hΘ.1.1⟩⟩⟩
    · exact fun h => h.1
  refine ⟨A,hAm,(fun _ => rfl),hAd,hAc,?_⟩
  calc
    TauCeti.circleLIntegral ((frontier C ∩ W).indicator ρ) c R =
        ENNReal.ofReal R * ∫⁻ θ in Θ,ρ (γ θ) :=
      circleLIntegral_indicator_restricted_angular ρ (isClosed_frontier.measurableSet.inter hW) c R
    _ = ENNReal.ofReal R * ∫⁻ θ in ⋃ D,A D,ρ (γ θ) := by rw [hremove,hAc]
    _ = ENNReal.ofReal R * ∑ D : P,∫⁻ θ in A D,ρ (γ θ) := by
      rw [lintegral_iUnion hAm hAd,tsum_fintype]
    _ = ∑ D : P,ENNReal.ofReal R * ∫⁻ θ in A D,ρ (γ θ) := Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl (fun D _ => (circleLIntegral_indicator_restricted_angular ρ (hBm D) c R).symm)
end MCWDClassification
