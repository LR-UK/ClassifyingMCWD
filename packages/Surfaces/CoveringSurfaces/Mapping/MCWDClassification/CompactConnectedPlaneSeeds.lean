module
public import MCWDClassification.RegularJordanNeighborhoodExistence
public import EremenkosConjecture.FinitePath
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section
noncomputable section
open Set Metric
namespace MCWDClassification

/-- A compact subset of a connected open plane domain admits a compact
connected enlargement inside the SAME domain. Finite closed balls cover
the compact set; an existing finite-point loop joins their centres. -/
theorem exists_compact_connected_plane_seed
    {K G : Set ℂ} (hK : IsCompact K) (hG : IsOpen G) (hGc : IsConnected G)
    (hKG : K ⊆ G) :
    ∃ L : Set ℂ, IsCompact L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ G := by
  classical
  have hlocal (x : K) : ∃ r : ℝ, 0 < r ∧ closedBall (x : ℂ) r ⊆ G := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x (hKG x.property)
    exact ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose r hr hsub using hlocal
  have hcover : K ⊆ ⋃ x : K, ball (x : ℂ) (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball (x : ℂ) (r x))
    (fun _ => isOpen_ball) hcover
  obtain ⟨a, ha⟩ := hGc.nonempty
  obtain ⟨γ, hγG, hcentres⟩ := EremenkosConjecture.exists_loop_through_finset
    (hG.isConnected_iff_isPathConnected.mp hGc) ha (s.image Subtype.val) (by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact hKG y.property)
  have hγk : IsCompact (range γ) := isCompact_range γ.continuous
  have hγc : IsConnected (range γ) := isConnected_range γ.continuous
  have hcentre (x : K) (hx : x ∈ s) : (x : ℂ) ∈ range γ :=
    hcentres (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hconn : ∀ t : Finset K, t ⊆ s →
      IsConnected (range γ ∪ ⋃ x ∈ t, closedBall (x : ℂ) (r x)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hγc
    | @insert x t _ ih =>
      intro ht
      rw [Finset.set_biUnion_insert, ← union_assoc, union_right_comm]
      have hprev := ih (fun y hy => ht (Finset.mem_insert_of_mem hy))
      exact IsConnected.union ⟨x, Or.inl (hcentre x (ht (Finset.mem_insert_self _ _))),
        mem_closedBall_self (hr x).le⟩ hprev
        ((convex_closedBall (x : ℂ) (r x)).isConnected ⟨x, mem_closedBall_self (hr x).le⟩)
  let L := range γ ∪ ⋃ x ∈ s, closedBall (x : ℂ) (r x)
  refine ⟨L, hγk.union (s.isCompact_biUnion (fun x _ => isCompact_closedBall _ _)),
    hconn s (Subset.rfl), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, ball_subset_closedBall hxy⟩)
  · rintro x (hx | hx)
    · exact hγG hx
    · obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
      exact hsub y hxy

/-- The regular Jordan neighbourhood can therefore contain ANY compact
set in a connected plane domain, including a compact exhaustion stage
and the image of an entire finite fibre seed. -/
theorem exists_regular_jordan_neighbourhood_of_compact
    {K G N : Set ℂ} (hK : IsCompact K) (hG : IsOpen G) (hGc : IsConnected G)
    (hKG : K ⊆ G) (hN : N.Countable) :
    ∃ U : Set ℂ, ∃ s : Finset (Set ℂ), IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ K ⊆ U ∧ closure U ⊆ G ∧
      (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧
      frontier U = ⋃ C ∈ s, C ∧ Disjoint (frontier U) N ∧
      (∀ x ∈ sphereComplement U, ∃ y ∈ sphereComplement G,
        y ∈ connectedComponentIn (sphereComplement U) x) := by
  obtain ⟨L, hLk, hLc, hKL, hLG⟩ := exists_compact_connected_plane_seed hK hG hGc hKG
  obtain ⟨U, s, hUo, hUc, hUk, hLU, hUG, hJs, hds, hFs, havoid, hreg⟩ :=
    exists_regular_jordan_neighbourhood_avoiding_countable hLk hLc hG hLG hN
  exact ⟨U, s, hUo, hUc, hUk, hKL.trans hLU, hUG, hJs, hds, hFs, havoid, hreg⟩

end MCWDClassification
