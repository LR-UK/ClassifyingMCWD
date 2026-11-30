module
public import MCWDClassification.ProperSurfaceComponentOriginalCoreEuler
public import MCWDClassification.ProperSurfaceComponentClosureMap
public import MCWDClassification.SurfaceSubspaceFibreAccounting
public import MCWDClassification.OpenMapFiniteFibreLowerBound
public import MCWDClassification.SurfaceBranchFibreDegreeBound
public import MCWDClassification.HomotopyCoreFibreTransport

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric CategoryTheory
open scoped Topology Manifold ContinuousMap
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology DifferentialGeometry.Topology

/-- The actual connected component closure satisfies the original-core
Euler formula with a positive common regular degree and a nonnegative
finite branch-fibre defect. All fibres in this statement stay within
that chosen source component, rather than the whole proper preimage.
No numerical genus identification is assumed or concluded. -/
theorem exists_proper_surface_component_original_core_euler_defect
    (k : Type) [Field k]
    {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space M] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (Ω : Set N) (hΩ : IsOpen Ω) (hΩconn : IsConnected Ω)
    (hcompact : IsCompact (closure Ω))
    (hboundary : ∀ p ∈ frontier Ω,
      ∃ e : OpenPartialHomeomorph N ℂ, p ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ Ω ↔ 0 < (e z).re)
    (hfrontreg : ∀ x, f x ∈ frontier Ω →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (a : N) (ha : a ∈ Ω)
    (hareg : ∀ x, f x = a →
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0)
    (x0 : M) (hx0 : f x0 ∈ Ω) :
    let C := connectedComponentIn (f ⁻¹' Ω) x0
    ∃ (F : Set N) (d R : ℕ),
      IsOpen F ∧ a ∈ F ∧ closure F ⊆ closure Ω ∧
      IsCompact (closure F) ∧ IsConnected (closure F) ∧ 0 < d ∧
      (∀ y ∈ closure Ω \ (closure Ω ∩
          f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}),
        Nat.card {x : ↥(closure C) // f x.val = y} = d) ∧
      finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
      finiteHomologyType k (TopCat.of ↥(closure C)) ∧
      eulerChar k (TopCat.of ↥(closure C)) =
        (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) - (R : ℤ) := by
  classical
  let B := closure Ω ∩ f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}
  have hB : B.Finite := finite_surface_critical_values_over_compact_of_proper f hf ho hp
    (closure Ω) hcompact
  have hBΩ : B ⊆ Ω := by
    intro y hy
    by_contra hyΩ
    obtain ⟨x, hcrit, rfl⟩ := hy.2
    have hfx : f x ∈ frontier Ω := ⟨hy.1, by simpa only [hΩ.interior_eq] using hyΩ⟩
    exact hfrontreg x hfx hcrit
  have haB : a ∉ B := by
    rintro ⟨_, x, hcrit, hxa⟩
    exact hareg x hxa hcrit
  have hBpunctured : B ⊆ Ω \ {a} := fun y hy =>
    ⟨hBΩ hy, fun he => haB (he ▸ hy)⟩
  obtain ⟨r, hparams, hdis⟩ := exists_disjoint_regular_surface_chart_discs
    f hf ho hp B (Ω \ {a}) hB (hΩ.sdiff isClosed_singleton) hBpunctured
  let c := fun b : B => b.val
  let D := fun b : B => (chartAt ℂ b.val).symm ''
    ball (chartAt ℂ b.val b.val) (r b)
  let K := fun b : B => (chartAt ℂ b.val).symm ''
    closedBall (chartAt ℂ b.val b.val) (r b)
  let F := Ω \ ⋃ b : B, K b
  let : Fintype B := hB.fintype
  have hinside : ∀ b : B, K b ⊆ Ω := fun b => (hparams b).2.2.1.trans sdiff_subset
  have haK : ∀ b : B, a ∉ K b := fun b hb =>
    ((hparams b).2.2.1 hb).2 rfl
  obtain ⟨hFo, haF, hFc, hFconn, hFchart⟩ :=
    surface_disc_excision_compact_connected_bordered Ω hΩ hΩconn hcompact hboundary c r
      (fun b => (hparams b).1) (fun b => (hparams b).2.1) hinside hdis a ha haK
  have hcl : closure F = closure Ω \ ⋃ b : B, D b :=
    surface_disc_excision_closure Ω hΩ c r (fun b => (hparams b).1)
      (fun b => (hparams b).2.1) hinside hdis

  have hclΩ : closure F ⊆ closure Ω := closure_mono sdiff_subset
  have hregular (x : M) (hx : f x ∈ closure F) :
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
    intro hcrit
    have hxb : f x ∈ B := ⟨hclΩ hx, x, hcrit, rfl⟩
    let b : B := ⟨f x, hxb⟩
    have hcenter : f x ∈ D b :=
      (surface_chart_disc_closure_frontier b.val (r b) (hparams b).1
        (hparams b).2.1).2.1
    rw [hcl] at hx
    exact hx.2 (mem_iUnion.mpr ⟨b, hcenter⟩)

  let C := connectedComponentIn (f ⁻¹' Ω) x0
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  obtain ⟨hCo, _hCconn, _hCcompact, hCfront⟩ :=
    proper_preimage_component_closure_properties f hp Ω hΩ hcompact hx0
  have hPC : closure C ⊆ f ⁻¹' closure Ω := by
    apply closure_minimal
      ((connectedComponentIn_subset (f ⁻¹' Ω) x0).trans (preimage_mono subset_closure))
    exact (hp.isCompact_preimage hcompact).isClosed
  have hmap : MapsTo f (closure C) (closure Ω) := hPC
  obtain ⟨charts⟩ := hFchart
  let := charts
  let : CompactSpace ↥(closure F) := isCompact_iff_compactSpace.mp hFc
  let : ConnectedSpace ↥(closure F) := isConnected_iff_connectedSpace.mp hFconn
  obtain ⟨d, hdegree, hY, hX, hEuler⟩ :=
    proper_surface_component_regular_core_euler k f hf ho hp Ω hΩ hboundary hfrontreg
      x0 hx0 (closure F) hclΩ hregular
  have hYcore : finiteHomologyType k (TopCat.of ↥(closure Ω \ ⋃ b : B, D b)) := by
    rw [← hcl]
    exact hY
  have hXcore : finiteHomologyType k
      (TopCat.of ↥(closure C ∩ f ⁻¹' (closure Ω \ ⋃ b : B, D b))) := by
    rw [← hcl]
    exact hX
  have hsub : ∀ b : B, K b ⊆ closure Ω :=
    fun b => (hinside b).trans subset_closure
  have hreg (x : M) (hx : f x ∈ closure Ω \ range c) :
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
    intro hcrit
    exact hx.2 ⟨⟨f x, hx.1, x, hcrit, rfl⟩, rfl⟩
  have hcover := (proper_surface_component_regular_core_covering f hf ho hp
    Ω hΩ hboundary hfrontreg x0 hx0 (closure Ω \ range c) sdiff_subset hreg).2
  have hinterior (x : M) (hx : x ∈ closure C) (hxb : f x ∈ range c) :
      x ∈ interior (closure C) := by
    by_cases hxC : x ∈ C
    · exact interior_mono subset_closure (hCo.interior_eq.symm ▸ hxC)
    · obtain ⟨b, hb⟩ := hxb
      have hxB : f x ∈ B := hb ▸ b.property
      have hxfr : x ∈ frontier C := ⟨hx, fun hi => hxC (interior_subset hi)⟩
      exact False.elim ((hCfront hxfr).2 (hΩ.interior_eq.symm ▸ hBΩ hxB))
  obtain ⟨hΩfin, hχY⟩ := finite_surface_chart_disc_euler_restoration k
    (closure Ω) c r (fun b => (hparams b).1) (fun b => (hparams b).2.1)
    hsub hdis hYcore
  obtain ⟨hCfin, hχX⟩ := surface_subspace_chart_disc_preimage_euler_restoration k
    f (closure C) (closure Ω) hmap c r (fun b => (hparams b).1)
    (fun b => (hparams b).2.1) hsub hdis
    (fun b => finite_fibre_of_proper_open_holomorphic hp ho hf (c b))
    hinterior hcover hXcore
  have hχY' : eulerChar k (TopCat.of ↥(closure Ω)) =
      eulerChar k (TopCat.of ↥(closure F)) + (Nat.card B : ℤ) := by
    change eulerChar k (TopCat.of ↥(closure Ω)) =
      eulerChar k (TopCat.of ↥(closure Ω \ ⋃ b : B, D b)) + (Fintype.card B : ℤ) at hχY
    rw [← hcl] at hχY
    simpa only [Nat.card_eq_fintype_card] using hχY
  have hχX' : eulerChar k (TopCat.of ↥(closure C)) =
      eulerChar k (TopCat.of ↥(closure C ∩ f ⁻¹' closure F)) +
        (Nat.card {x : ↥(closure C) | f x.val ∈ B} : ℤ) := by
    change eulerChar k (TopCat.of ↥(closure C)) =
      eulerChar k (TopCat.of ↥(closure C ∩ f ⁻¹' (closure Ω \ ⋃ b : B, D b))) +
        (Nat.card {x : ↥(closure C) | f x.val ∈ range c} : ℤ) at hχX
    rw [← hcl] at hχX
    simpa only [c, Subtype.range_coe] using hχX

  have hret := (finite_surface_chart_disc_puncture_retraction
    c r (fun b => (hparams b).1) (fun b => (hparams b).2.1)
      (closure Ω) hsub hdis).2
  obtain ⟨eRet, _⟩ := hret
  change ↥(closure Ω \ ⋃ b : B, D b) ≃ₕ ↥(closure Ω \ range c) at eRet
  rw [← hcl] at eRet
  have hcRange : range c = B := Subtype.range_coe
  rw [hcRange] at eRet hcover
  let : LocallyPathConnectedSpace ↥(closure F) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) ↥(closure F)
  let : PathConnectedSpace ↥(closure F) := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace ↥(closure Ω \ B) :=
    pathConnectedSpace_of_core_homotopyEquiv eRet
  obtain ⟨_hm, _hrproper, hropen, hrsurj, hrfinite⟩ :=
    exists_surface_component_closure_proper_open_map f hf ho hp Ω hΩ hΩconn hcompact
      hboundary hfrontreg x0 hx0
  let rc : closure C → closure Ω := fun x => ⟨f x.val, hmap x.property⟩
  have hrcopen : IsOpenMap rc := hropen
  have hrcsurj : Surjective rc := hrsurj
  have hrcfinite (y : closure Ω) : (rc ⁻¹' {y}).Finite := hrfinite y
  have haClosureF : a ∈ closure F := subset_closure haF
  have haClosureΩ : a ∈ closure Ω := subset_closure ha
  have haCover : a ∈ closure Ω \ B := ⟨haClosureΩ, haB⟩
  have hcardA : Nat.card ↥(rc ⁻¹' {⟨a, haClosureΩ⟩}) = d :=
    (subspace_restrictPreimage_nat_card_fibre f (closure C) (closure Ω)
      (closure F) hmap hclΩ ⟨a, haClosureF⟩).trans (hdegree ⟨a, haClosureF⟩)
  let pK : ↥(closure C ∩ f ⁻¹' (closure Ω \ B)) → ↥(closure Ω \ B) :=
    fun x => ⟨f x.val, x.property.2⟩
  have hcommon (y : ↥(closure Ω \ B)) :
      Nat.card ↥(rc ⁻¹' {⟨y.val, y.property.1⟩}) = d := by
    calc
      _ = Nat.card {x : ↥(closure C ∩ f ⁻¹' (closure Ω \ B)) // pK x = y} :=
        subspace_restrictPreimage_nat_card_fibre f (closure C) (closure Ω)
          (closure Ω \ B) hmap sdiff_subset y
      _ = Nat.card {x : ↥(closure C ∩ f ⁻¹' (closure Ω \ B)) //
          pK x = ⟨a, haCover⟩} :=
        covering_nat_card_fibres_eq pK hcover y ⟨a, haCover⟩
      _ = Nat.card ↥(rc ⁻¹' {⟨a, haClosureΩ⟩}) :=
        (subspace_restrictPreimage_nat_card_fibre f (closure C) (closure Ω)
          (closure Ω \ B) hmap sdiff_subset ⟨a, haCover⟩).symm
      _ = d := hcardA
  have hscalar (y : N) (hy : y ∈ closure Ω \ B) :
      Nat.card {x : closure C // f x.val = y} = d :=
    (subspace_codRestrict_nat_card_fibre f (closure C) (closure Ω)
      hmap y hy.1).trans (hcommon ⟨y, hy⟩)
  have hdpos : 0 < d := by
    obtain ⟨x, hx⟩ := hrcsurj ⟨a, haClosureΩ⟩
    let : Finite ↥(rc ⁻¹' {⟨a, haClosureΩ⟩}) := (hrcfinite ⟨a, haClosureΩ⟩).to_subtype
    let : Nonempty ↥(rc ⁻¹' {⟨a, haClosureΩ⟩}) := ⟨⟨x, hx⟩⟩
    rw [← hcardA]
    exact Nat.card_pos
  have hbranch (b : N) (hb : b ∈ B) :
      Nat.card {x : closure C // f x.val = b} ≤ d := by
    let Ωo : TopologicalSpace.Opens N := ⟨Ω, hΩ⟩
    let j : Ωo → closure Ω := fun x => ⟨x.val, subset_closure x.property⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hlo := (hj.tendsto ⟨b, hBΩ hb⟩).eventually
      (open_map_finite_fibre_eventually_nat_card_ge rc hrcopen hrcfinite
        ⟨b, subset_closure (hBΩ hb)⟩)
    obtain ⟨V, hV, hVo, hbV⟩ := _root_.mem_nhds_iff.mp hlo
    have hbad : ((Subtype.val : Ωo → N) ⁻¹' B).Finite :=
      hB.preimage Subtype.val_injective.injOn
    obtain ⟨z, hzB, hzV⟩ :=
      (dense_compl_finite_complex_charted_surface _ hbad).exists_mem_open hVo
        ⟨⟨b, hBΩ hb⟩, hbV⟩
    rw [subspace_codRestrict_nat_card_fibre f (closure C) (closure Ω)
      hmap b (subset_closure (hBΩ hb))]
    exact (hV hzV).trans_eq (hcommon ⟨z.val, subset_closure z.property, hzB⟩)
  have hbound := finite_subspace_target_fibre_card_le_degree_mul f (closure C) B hB
    (fun b _ => finite_fibre_of_proper_open_holomorphic hp ho hf b) d hbranch
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le hbound
  have hRZ :
      (Nat.card ↥({x : closure C | f x.val ∈ B} : Set (closure C)) : ℤ) + (R : ℤ) =
        (d : ℤ) * (Nat.card B : ℤ) := by exact_mod_cast hR.symm
  refine ⟨F, d, R, hFo, haF, hclΩ, hFc, hFconn, hdpos,
    hscalar, hΩfin, hCfin, ?_⟩
  rw [hχX', hχY', hEuler]
  nlinarith only [hRZ]

#print axioms exists_proper_surface_component_original_core_euler_defect
end MCWDClassification
