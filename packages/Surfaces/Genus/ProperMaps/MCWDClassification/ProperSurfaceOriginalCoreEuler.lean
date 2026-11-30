module
public import MCWDClassification.ProperSurfaceRegularExcision
public import MCWDClassification.CompactSurfaceCoverDegree
public import MCWDClassification.SurfaceDiscEulerRestoration
public import MCWDClassification.SurfaceRegularExcisionPreimageEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric CategoryTheory
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The original compact bordered target core and its actual full proper
preimage have finite homology and the branched Euler identity. The common
degree is computed on the constructed compact regular excision core.
The finite branch-fibre defect has not yet been identified as nonnegative
or converted into a numerical genus statement. -/
theorem exists_proper_surface_original_core_euler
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
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0) :
    ∃ (F : Set N) (d : ℕ),
      IsOpen F ∧ a ∈ F ∧ closure F ⊆ closure Ω ∧
      IsCompact (closure F) ∧ IsConnected (closure F) ∧
      (∀ y : closure F,
        Nat.card {x : ↥(f ⁻¹' closure F) // (closure F).restrictPreimage f x = y} = d) ∧
      finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
      finiteHomologyType k (TopCat.of ↥(f ⁻¹' closure Ω)) ∧
      eulerChar k (TopCat.of ↥(f ⁻¹' closure Ω)) +
        (d : ℤ) * (Nat.card ↥(closure Ω ∩
          f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}) : ℤ) =
        (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) +
          (Nat.card {x : ↥(f ⁻¹' closure Ω) | f x.val ∈ closure Ω ∩
            f '' {x | deriv (surfaceMapInCharts f x) (chartAt ℂ x x) = 0}} : ℤ) := by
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
  obtain ⟨charts⟩ := hFchart
  let := charts
  let : CompactSpace ↥(closure F) := isCompact_iff_compactSpace.mp hFc
  let : ConnectedSpace ↥(closure F) := isConnected_iff_connectedSpace.mp hFconn
  let p := (closure F).restrictPreimage f
  have hcov : IsCoveringMap p :=
    isCoveringMap_restrictPreimage_surface_regular_set f hf ho hp (closure F) hregular
  have hfin (y : closure F) : (p ⁻¹' {y}).Finite := by
    have hfinite := finite_fibre_of_proper_open_holomorphic hp ho hf y.val
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro x hx
    exact congrArg Subtype.val hx
  obtain ⟨d, hdegree, hY, hX, hEuler⟩ :=
    finite_covering_euler_compact_bordered_surface_exists_degree k p hcov hfin
  have hYcore : finiteHomologyType k (TopCat.of ↥(closure Ω \ ⋃ b : B, D b)) := by
    rw [← hcl]
    exact hY
  have hXcore : finiteHomologyType k (TopCat.of ↥(f ⁻¹' (closure Ω \ ⋃ b : B, D b))) := by
    rw [← hcl]
    exact hX
  have hsub : ∀ b : B, K b ⊆ closure Ω :=
    fun b => (hinside b).trans subset_closure
  have hreg (x : M) (hx : f x ∈ closure Ω \ range c) :
      deriv (surfaceMapInCharts f x) (chartAt ℂ x x) ≠ 0 := by
    intro hcrit
    exact hx.2 ⟨⟨f x, hx.1, x, hcrit, rfl⟩, rfl⟩
  obtain ⟨hΩfin, hχY⟩ := finite_surface_chart_disc_euler_restoration k
    (closure Ω) c r (fun b => (hparams b).1) (fun b => (hparams b).2.1)
    hsub hdis hYcore
  obtain ⟨hpreΩfin, hχX⟩ := surface_regular_chart_disc_preimage_euler_restoration k
    f hf ho hp (closure Ω) c r (fun b => (hparams b).1)
    (fun b => (hparams b).2.1) hsub hdis hreg hXcore
  have hχY' : eulerChar k (TopCat.of ↥(closure Ω)) =
      eulerChar k (TopCat.of ↥(closure F)) + (Nat.card B : ℤ) := by
    change eulerChar k (TopCat.of ↥(closure Ω)) =
      eulerChar k (TopCat.of ↥(closure Ω \ ⋃ b : B, D b)) + (Fintype.card B : ℤ) at hχY
    rw [← hcl] at hχY
    simpa only [Nat.card_eq_fintype_card] using hχY
  have hχX' : eulerChar k (TopCat.of ↥(f ⁻¹' closure Ω)) =
      eulerChar k (TopCat.of ↥(f ⁻¹' closure F)) +
        (Nat.card {x : ↥(f ⁻¹' closure Ω) | f x.val ∈ B} : ℤ) := by
    change eulerChar k (TopCat.of ↥(f ⁻¹' closure Ω)) =
      eulerChar k (TopCat.of ↥(f ⁻¹' (closure Ω \ ⋃ b : B, D b))) +
        (Nat.card {x : ↥(f ⁻¹' closure Ω) | f x.val ∈ range c} : ℤ) at hχX
    rw [← hcl] at hχX
    simpa only [c, Subtype.range_coe] using hχX
  refine ⟨F, d, hFo, haF, hclΩ, hFc, hFconn, hdegree, hΩfin, hpreΩfin, ?_⟩
  change eulerChar k (TopCat.of ↥(f ⁻¹' closure Ω)) + (d : ℤ) * (Nat.card B : ℤ) =
    (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) +
      (Nat.card {x : ↥(f ⁻¹' closure Ω) | f x.val ∈ B} : ℤ)
  rw [hχX', hχY', hEuler]
  ring

#print axioms exists_proper_surface_original_core_euler
end MCWDClassification
