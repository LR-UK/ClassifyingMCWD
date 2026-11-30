module
public import MCWDClassification.SurfaceChartDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- A finite family of actual disjoint surface chart discs can be
replaced by their specified centres, through the literal inclusion.
The ambient subset may have an arbitrary additional boundary. -/
theorem finite_surface_chart_disc_puncture_retraction
    {N ι : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [T2Space N] [Fintype ι]
    (c : ι → N) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i, closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ (chartAt ℂ (c i)).target)
    (X : Set N)
    (hsub : ∀ i, (chartAt ℂ (c i)).symm ''
      closedBall (chartAt ℂ (c i) (c i)) (r i) ⊆ X)
    (hdis : Pairwise (Disjoint on fun i =>
      (chartAt ℂ (c i)).symm '' closedBall (chartAt ℂ (c i) (c i)) (r i))) :
    Injective c ∧
      isHomotopyEquivInclusion
        (X \ ⋃ i, (chartAt ℂ (c i)).symm '' ball (chartAt ℂ (c i) (c i)) (r i))
        (X \ range c) := by
  classical
  let D := fun i => (chartAt ℂ (c i)).symm ''
    ball (chartAt ℂ (c i) (c i)) (r i)
  let K := fun i => (chartAt ℂ (c i)).symm ''
    closedBall (chartAt ℂ (c i) (c i)) (r i)
  have hcD (i : ι) : c i ∈ D i :=
    (surface_chart_disc_closure_frontier (c i) (r i) (hr i) (ht i)).2.1
  have hDK (i : ι) : D i ⊆ K i := image_mono ball_subset_closedBall
  have hcK (i : ι) : c i ∈ K i := hDK i (hcD i)
  have hinj : Injective c := by
    intro i j heq
    by_contra hne
    exact disjoint_left.mp (hdis hne) (hcK i) (heq.symm ▸ hcK j)
  let B := fun s : Finset ι => (X \ range c) \ ⋃ i ∈ s, D i
  have hstage (s : Finset ι) : isHomotopyEquivInclusion (B s) (B ∅) := by
    induction s using Finset.induction_on with
    | empty => exact isHomotopyEquivInclusion_refl _
    | @insert i s his ih =>
      have hcontain : K i \ {c i} ⊆ B s := by
        rintro x ⟨hxK, hxc⟩
        refine ⟨⟨hsub i hxK, ?_⟩, ?_⟩
        · rintro ⟨j, rfl⟩
          by_cases hji : j = i
          · subst j
            exact hxc (mem_singleton _)
          · exact disjoint_left.mp (hdis (Ne.symm hji)) hxK (hcK j)
        · intro hx
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          have hij : i ≠ j := fun h => his (h ▸ hj)
          exact disjoint_left.mp (hdis hij) hxK (hDK j hxj)
      have hcnot : c i ∉ B s := fun h => h.1.2 ⟨i, rfl⟩
      have hremove := surface_chart_disc_supported_puncture_retraction
        (c i) (r i) (hr i) (ht i) (B s) hcontain hcnot
      have heq : B (insert i s) = B s \ D i := by
        ext x
        simp only [B, Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_sdiff, mem_union]
        tauto
      rw [← heq] at hremove
      exact homotopyEquivInclusion_trans hremove ih
  have hfin : B Finset.univ = X \ ⋃ i, D i := by
    ext x
    constructor
    · rintro ⟨⟨hx, _⟩, hxi⟩
      exact ⟨hx, by simpa using hxi⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rintro ⟨i, rfl⟩
        exact hxi (mem_iUnion.mpr ⟨i, hcD i⟩)
      · simpa using hxi
  have hempty : B ∅ = X \ range c := by simp only [B, Finset.notMem_empty, iUnion_false, iUnion_empty, sdiff_empty]
  exact ⟨hinj, by simpa only [hfin, hempty] using hstage Finset.univ⟩

#print axioms finite_surface_chart_disc_puncture_retraction
end MCWDClassification
