module
public import MCWDClassification.CompactRegularLeafCover
public import MCWDClassification.ProperRegularLeavesAllTimes
public import MCWDClassification.ProperRegularSystemCovering

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification

/-- A proper pullback of a compact connected target level leaf is a finite
union of whole source leaves if all points of the pullback are regular. -/
theorem proper_preimage_regular_leaf_finite_union
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [TopologicalSpace N]
    (f : M → N) (hp : IsProperMap f) (u : M → ℝ) (v : N → ℝ)
    (hrec : ∀ x, u x = v (f x)) (a : N) (ha : IsCompact (levelComponent v a))
    (hh : ∀ x ∈ f ⁻¹' levelComponent v a, RiemannDynamics.MHarmonicAt u x)
    (hr : ∀ x ∈ f ⁻¹' levelComponent v a,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ s : Finset ↥(f ⁻¹' levelComponent v a),
      f ⁻¹' levelComponent v a = ⋃ b ∈ s, levelComponent u b.val := by
  refine finite_regular_level_leaf_union u (f ⁻¹' levelComponent v a)
    (hp.isCompact_preimage ha) (v a) ?_ hh hr ?_
  · intro x hx
    exact (hrec x).trans (levelComponent_subset v a hx)
  · intro x hx y hy
    have hm := mapsTo_levelComponent u v f hp.continuous hrec x hy
    have he := levelComponent_eq_of_mem v hx
    rw [← he] at hm
    exact hm

/-- The finite pullback consists of Jordan leaves for the actual proper
thin system. Compactness and the Jordan property are derived from the
previous harmonic-leaf theorems. -/
theorem HyperbolicSystem.regular_leaf_preimage_finite_jordan_union
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hnon : ∀ n, ∃ x y, u n x ≠ u n y)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (n k : ℕ) (a : F.U (n + k))
    (hr : ∀ x ∈ (F.iterate n k) ⁻¹' levelComponent (u (n + k)) a,
      fderiv ℝ (u n ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0) :
    ∃ s : Finset ↥((F.iterate n k) ⁻¹' levelComponent (u (n + k)) a),
      (F.iterate n k) ⁻¹' levelComponent (u (n + k)) a =
        ⋃ b ∈ s, levelComponent (u n) b.val ∧
      ∀ b ∈ s, TauCeti.IsJordanCurve (levelComponent (u n) b.val) := by
  have hcoord := F.coordinate_eq_after_iterate (fun j => u j) hrec n k
  have hcompact := isCompact_harmonic_levelComponent_at_every_time F hF hthin hp
    (fun j => u j) hu (n + k) a
  obtain ⟨s, hs⟩ := proper_preimage_regular_leaf_finite_union (F.iterate n k)
    (F.iterate_isProperMap hp n k) (u n) (u (n + k)) hcoord a hcompact
    (fun x _ => hh n x (mem_univ x)) hr
  refine ⟨s, hs, ?_⟩
  intro b hb
  apply isJordanCurve_regular_harmonic_leaf_at_every_time F hF hthin hp
    (fun j => u j) hh hnon hu n b.val
  intro x hx
  apply hr x
  rw [hs]
  exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hb, hx⟩⟩

/-- Openness identifies the entire pulled-back frontier with the preimages
of the two boundary leaves; properness makes the pulled-back region compact. -/
theorem proper_pullback_two_leaf_frontier
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (hp : IsProperMap f) (ho : IsOpenMap f)
    (A L R : Set N) (hA : IsCompact A) (hfront : frontier A = L ∪ R) :
    IsCompact (f ⁻¹' A) ∧ frontier (f ⁻¹' A) = f ⁻¹' L ∪ f ⁻¹' R := by
  refine ⟨hp.isCompact_preimage hA, ?_⟩
  rw [← ho.preimage_frontier_eq_frontier_preimage hp.continuous A, hfront]
  exact preimage_union

end MCWDClassification
