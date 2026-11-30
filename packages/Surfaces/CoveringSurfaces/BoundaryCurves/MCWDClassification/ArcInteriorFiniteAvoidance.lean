module
public import MCWDClassification.ProperNetworkFreeBoundaryPartition
@[expose] public section
noncomputable section
open Set Function Schoenflies
namespace MCWDClassification
/-- A genuine original target arc has an interior point outside ANY finite
physical target exception set. Endpoints are excluded by construction. -/
theorem complex_arc_exists_interior_avoiding_finite
    (H : ℂ ≃ₜ Plane) {A : Set ℂ} {p q : ℂ}
    (harc : IsArcBetween (H '' A) (H p) (H q)) {E : Set ℂ} (hE : E.Finite) :
    ∃ y ∈ A \ {p,q},y ∉ E := by
  obtain ⟨g,_hc,hi,him,_hp,_hq⟩ := harc
  have hinf : (H '' A).Infinite := by
    rw [←him]
    exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image hi
  have hAinf : A.Infinite := fun h => hinf (h.image H)
  obtain ⟨y,hyA,hybad⟩ := (hAinf.sdiff (hE.union ((finite_singleton q).insert p))).nonempty
  exact ⟨y,⟨hyA,fun h => hybad (Or.inr h)⟩,fun h => hybad (Or.inl h)⟩
end MCWDClassification
