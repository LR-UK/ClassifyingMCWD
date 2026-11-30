module
public import MCWDClassification.AnnularDeckJoiningArcs
public import MCWDClassification.SingularAnalyticFoliations

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- A joining arc between deck-related points projects to a nonconstant
locally injective closed path with compact image in the descended coordinate leaf. This is the descent part
of Theorem 4.7, original lines 915--918; simplicity is a later step. -/
theorem exists_projected_coordinate_leaf_loop
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (u : unitDisc → ℝ)
    (D : SingularAnalyticFoliation M)
    (hD : ∀ a, D.leaf (p.projection a) = p.projection '' levelComponent u a)
    (e : discDeckGroup p) (z : unitDisc)
    (β : C(Icc (0 : ℝ) 1, unitDisc)) (hi : Injective β)
    (h0 : β ⟨0, by simp⟩ = z) (h1 : β ⟨1, by simp⟩ = e.val.val z)
    (hlevel : ∀ t, u (β t) = u z) :
    ∃ cpath : C(Icc (0 : ℝ) 1, M),
      (∀ t, cpath t = p.projection (β t)) ∧
      cpath ⟨0, by simp⟩ = p.projection z ∧
      cpath ⟨1, by simp⟩ = p.projection z ∧
      range cpath ⊆ D.leaf (p.projection z) ∧
      IsLocallyInjective cpath ∧ IsCompact (range cpath) ∧
      (¬ ∃ c : M, ∀ t, cpath t = c) := by
  let cpath : C(Icc (0 : ℝ) 1, M) :=
    ⟨fun t => p.projection (β t), p.holomorphic.continuous.comp β.continuous⟩
  have hleaf : range β ⊆ levelComponent u z := by
    apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show z ∈ range β from ⟨⟨0, by simp⟩, h0⟩)
    rintro a ⟨t, rfl⟩
    exact hlevel t
  refine ⟨cpath, (fun _ => rfl), ?_, ?_, ?_, ?_, isCompact_range cpath.continuous, ?_⟩
  · change p.projection (β ⟨0, by simp⟩) = _
    rw [h0]
  · change p.projection (β ⟨1, by simp⟩) = _
    rw [h1]
    exact e.property z
  · rintro a ⟨t, rfl⟩
    rw [hD]
    exact ⟨β t, hleaf ⟨t, rfl⟩, rfl⟩
  · exact p.covering.isLocalHomeomorph.isLocallyInjective.comp_right β.continuous hi
  · rintro ⟨c, hc⟩
    have hcomp : p.projection ∘ β = p.projection ∘
        (fun _ : Icc (0 : ℝ) 1 => β ⟨0, by simp⟩) := by
      funext t
      exact (hc t).trans (hc ⟨0, by simp⟩).symm
    have heq := p.covering.eq_of_comp_eq β.continuous continuous_const
      hcomp (⟨0, by simp⟩ : Icc (0 : ℝ) 1) rfl
    have hbad := hi (congrFun heq (⟨1, by simp⟩ : Icc (0 : ℝ) 1))
    have hval := congrArg (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) hbad
    norm_num at hval

end MCWDClassification


