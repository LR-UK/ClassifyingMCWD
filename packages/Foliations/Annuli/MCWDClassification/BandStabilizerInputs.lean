module
public import MCWDClassification.LiftedLeafStabilizerNontrivial
public import MCWDClassification.CyclicTranslationOrbits

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Return of the chosen deck element to a lifted region component means
that it belongs to the stabilizer of that entire component. -/
theorem mem_lifted_region_stabilizer_iff_return
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (B : Set M) (a : unitDisc) (ha : p.projection a ∈ B)
    (γ : discDeckGroup p) :
    γ ∈ discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' B) a) ↔
      γ.val.val a ∈ connectedComponentIn (p.projection ⁻¹' B) a := by
  have hL : levelComponent ((fun y => y ∈ B) ∘ p.projection) a =
      connectedComponentIn (p.projection ⁻¹' B) a := by
    unfold levelComponent
    congr 1
    ext x
    simp [ha]
  rw [← hL]
  exact mem_lifted_leaf_stabilizer_iff p (fun y => y ∈ B) a γ

/-- A nonidentity deck return supplies the nontrivial stabilizer required
by the annulus quotient theorem. -/
theorem nontrivial_lifted_region_stabilizer_of_return
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (B : Set M) (a : unitDisc) (ha : p.projection a ∈ B)
    (γ : discDeckGroup p) (hne : γ ≠ 1)
    (hret : γ.val.val a ∈ connectedComponentIn (p.projection ⁻¹' B) a) :
    Nontrivial (discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' B) a)) := by
  let δ : discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' B) a) :=
    ⟨γ, (mem_lifted_region_stabilizer_iff_return p B a ha γ).mpr hret⟩
  exact ⟨⟨δ, 1, fun h => hne (congrArg Subtype.val h)⟩⟩

/-- Equivariance gives real translations for every stabilizer element,
and subtracting the lower band height leaves those shifts unchanged. -/
theorem normalized_coordinate_stabilizer_translations
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (V : Set unitDisc) (G : unitDisc → unitDisc)
    (H : ClosedSubgroup DiscAut) (φ : ℂ → ℂ)
    (htrans : ∀ δ ∈ H, ∃ t : ℝ, ∀ x : unitDisc,
      φ (δ.val x : ℂ) = φ (x : ℂ) + (t : ℂ))
    (Ψ : discDeckGroup p →* H)
    (hΨ : ∀ δ x, G (δ.val.val x) = (Ψ δ).val.val (G x)) (l : ℝ) :
    ∀ γ : discRegionStabilizer p V, ∃ t : ℝ, ∀ x ∈ V,
      φ (G (γ.val.val.val x) : ℂ) - (⟨0, l⟩ : ℂ) =
        (φ (G x : ℂ) - (⟨0, l⟩ : ℂ)) + (t : ℂ) := by
  intro γ
  obtain ⟨t, ht⟩ := htrans (Ψ γ.val).val (Ψ γ.val).property
  refine ⟨t, ?_⟩
  intro x _
  rw [hΨ, ht]
  abel

end MCWDClassification
