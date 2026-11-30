module
/- The existing CompactConnectedPlaneSeeds finite-ball/finite-loop
proof, expressed in actual target charts. The local chart discs come
from the already checked proper-map chart selection. -/
public import MCWDClassification.ProperSurfaceRegularChartDiscs
public import EremenkosConjecture.FinitePath
public import Mathlib.Topology.Connected.LocallyPathConnected
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Function Filter Metric
open scoped Topology Manifold
namespace MCWDClassification

/-- A compact subset of a connected open target patch has a compact
connected enlargement in that same patch. This uses finite chart discs
and the existing loop through finitely many centres. -/
theorem exists_compact_connected_surface_seed
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N] [T2Space N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    {K G : Set N} (hK : IsCompact K) (hG : IsOpen G)
    (hGc : IsConnected G) (hKG : K ⊆ G) :
    ∃ L : Set N, IsCompact L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ G := by
  classical
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace ℂ N
  have hlocal (x : K) : ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt ℂ x.val x.val) r ⊆ (chartAt ℂ x.val).target ∧
      (chartAt ℂ x.val).symm '' closedBall (chartAt ℂ x.val x.val) r ⊆ G := by
    obtain ⟨r, hr, ht, hsub, _⟩ :=
      exists_small_regular_surface_chart_disc f hf ho hp x.val G hG (hKG x.property)
    exact ⟨r, hr, ht, hsub⟩
  choose r hr ht hsub using hlocal
  let B (x : K) := (chartAt ℂ x.val).symm '' ball (chartAt ℂ x.val x.val) (r x)
  let C (x : K) := (chartAt ℂ x.val).symm '' closedBall (chartAt ℂ x.val x.val) (r x)
  have hBo (x : K) : IsOpen (B x) :=
    (surface_chart_disc_closure_frontier x.val (r x) (hr x) (ht x)).1
  have hxB (x : K) : x.val ∈ B x :=
    (surface_chart_disc_closure_frontier x.val (r x) (hr x) (ht x)).2.1
  have hxC (x : K) : x.val ∈ C x := image_mono ball_subset_closedBall (hxB x)
  have hCk (x : K) : IsCompact (C x) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ x.val).continuousOn_symm.mono (ht x))
  have hCc (x : K) : IsConnected (C x) :=
    ((convex_closedBall (chartAt ℂ x.val x.val) (r x)).isConnected
      ⟨_, mem_closedBall_self (hr x).le⟩).image _
      ((chartAt ℂ x.val).continuousOn_symm.mono (ht x))
  have hcover : K ⊆ ⋃ x : K, B x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover B hBo hcover
  obtain ⟨a, ha⟩ := hGc.nonempty
  obtain ⟨γ, hγG, hcentres⟩ := EremenkosConjecture.exists_loop_through_finset
    (hG.isConnected_iff_isPathConnected.mp hGc) ha (s.image Subtype.val) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hKG y.property)
  have hγk : IsCompact (range γ) := isCompact_range γ.continuous
  have hγc : IsConnected (range γ) := isConnected_range γ.continuous
  have hcentre (x : K) (hx : x ∈ s) : x.val ∈ range γ :=
    hcentres (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hconn : ∀ t : Finset K, t ⊆ s →
      IsConnected (range γ ∪ ⋃ x ∈ t, C x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hγc
    | @insert x t _ ih =>
      intro ht
      rw [Finset.set_biUnion_insert, ← union_assoc, union_right_comm]
      have hprev := ih (fun y hy => ht (Finset.mem_insert_of_mem hy))
      exact IsConnected.union ⟨x.val,
        Or.inl (hcentre x (ht (Finset.mem_insert_self _ _))), hxC x⟩ hprev (hCc x)
  let L := range γ ∪ ⋃ x ∈ s, C x
  refine ⟨L, hγk.union (s.isCompact_biUnion (fun x _ => hCk x)),
    hconn s (Subset.rfl), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, image_mono ball_subset_closedBall hxy⟩)
  · rintro x (hx | hx)
    · exact hγG hx
    · obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
      exact hsub y hxy

end MCWDClassification
#print axioms MCWDClassification.exists_compact_connected_surface_seed
