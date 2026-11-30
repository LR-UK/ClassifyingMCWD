module
public import MCWDClassification.FiniteRegularCurveSeparator
public import MCWDClassification.RegularHarmonicCurveSeparation
public import MCWDClassification.Section5RegularBoundaryNeighborhoods
public import MCWDClassification.CompactFrontierSeparation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Select a whole regular harmonic leaf from the actual finite boundary
families on a genus-zero surface. The local plaques are proved from harmonic
regularity, and finite-family separation is a theorem rather than an input. -/
theorem SurfaceEnd.exists_level_separator_of_regular_finite_boundary
    {X I J : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [LocallyConnectedSpace X] [PreconnectedSpace X]
    (hgenus : SurfaceGenusZero X) (e : SurfaceEnd X) (u : X → ℝ)
    (hh : RiemannDynamics.MHarmonicOn u univ)
    (Q K : Set X) (hQ : IsCompact Q) (hK : IsConnected K)
    (hKQ : K ⊆ interior Q)
    (hr : ∀ x ∈ frontier Q,
      fderiv ℝ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0)
    (a : I → X) (b : J → X) (s : Finset I) (t : Finset J)
    (hfront : frontier Q = (⋃ i ∈ s, levelComponent u (a i)) ∪
      (⋃ j ∈ t, levelComponent u (b j)))
    (hs : ∀ i ∈ s, TauCeti.IsJordanCurve (levelComponent u (a i)))
    (ht : ∀ j ∈ t, TauCeti.IsJordanCurve (levelComponent u (b j))) :
    ∃ x, ∃ hj : TauCeti.IsJordanCurve (levelComponent u x),
      Disjoint K (levelComponent u x) ∧
      Disjoint K (e.region (levelComponent u x) hj.isCompact) := by
  classical
  let v := s.image (fun i => levelComponent u (a i)) ∪
    t.image (fun j => levelComponent u (b j))
  have hv : ∀ C ∈ v, ∃ x, C = levelComponent u x ∧ TauCeti.IsJordanCurve C := by
    intro C hCv
    rcases Finset.mem_union.mp hCv with hc | hc
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨a i, rfl, hs i hi⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
      exact ⟨b j, rfl, ht j hj⟩
  have hj : ∀ C ∈ v, TauCeti.IsJordanCurve C := fun C hC => (hv C hC).choose_spec.2
  have hd : ∀ C ∈ v, ∀ D ∈ v, C ≠ D → Disjoint C D := by
    intro C hC D hD hne
    obtain ⟨x, rfl, _⟩ := hv C hC
    obtain ⟨y, rfl, _⟩ := hv D hD
    exact disjoint_levelComponents_of_ne u x y hne
  have hfv : frontier Q = ⋃ C ∈ v, C := by
    simpa only [v, Finset.set_biUnion_union, Finset.set_biUnion_finset_image] using hfront
  have hCF (C : Set X) (hC : C ∈ v) : C ⊆ frontier Q := by
    rw [hfv]
    exact fun y hy => mem_iUnion₂.mpr ⟨C, hC, hy⟩
  have hplaques : ∀ C ∈ v, ∀ a ∈ C, ∀ V : Set X, IsOpen V → a ∈ V →
      ∃ P : TwoSidedCurvePlaque C a, P.neighborhood ⊆ V := by
    intro C hC a ha V hV haV
    obtain ⟨x, rfl, _⟩ := hv C hC
    have heq := levelComponent_eq_of_mem u ha
    rw [heq]
    exact exists_twoSidedCurvePlaque_regular_surface_harmonic_within
      u a (hh a (mem_univ a)) (hr a (hCF _ hC ha)) V hV haV
  obtain ⟨p, hp⟩ := hK.nonempty
  obtain ⟨q, hq⟩ := e.region_nonempty Q hQ
  have hpC : ∀ C ∈ v, p ∉ C := by
    intro C hC hpC
    exact (hCF C hC hpC).2 (hKQ hp)
  have hqC : ∀ C ∈ v, q ∉ C := by
    intro C hC hqC
    exact (e.region_subset_compl Q hQ hq) (hQ.isClosed.frontier_subset (hCF C hC hqC))
  have hsep : q ∉ connectedComponentIn (⋃ C ∈ v, C)ᶜ p := by
    rw [← hfv]
    intro h
    exact (e.region_subset_compl Q hQ hq)
      (interior_subset (connectedComponentIn_compl_frontier_subset_interior Q (hKQ hp) h))
  obtain ⟨C, hC, hsepC⟩ := exists_regular_curve_separator_of_finite_family
    hgenus v hj hd hplaques p q hpC hqC hsep
  have hKC : Disjoint K C := by
    apply disjoint_left.mpr
    intro y hy hyC
    exact (hCF C hC hyC).2 (hKQ hy)
  have hCQ : C ⊆ Q := (hCF C hC).trans hQ.isClosed.frontier_subset
  have hqE := e.nested C Q (hj C hC).isCompact hQ hCQ hq
  have hdisjoint := e.disjoint_connected_set_of_component_separator
    C K (hj C hC).isCompact hK hKC hp hqE hsepC
  obtain ⟨x, rfl, hx⟩ := hv C hC
  exact ⟨x, hx, hKC, hdisjoint⟩

/-- The separating-leaf conclusion used in Proposition5.3 for an actual
proper thin system whose initial surface has genus zero. -/
theorem PreferredDiscLift.exists_coordinates_with_genusZero_end_separating_leaves
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) (hgenus : SurfaceGenusZero (F.U 0)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K →
        ∀ e : SurfaceEnd (F.U 0),
          ∃ x, ∃ hj : TauCeti.IsJordanCurve (levelComponent (u 0) x),
            Disjoint K (levelComponent (u 0) x) ∧
            Disjoint K (e.region (levelComponent (u 0) x) hj.isCompact) := by
  let : LocallyConnectedSpace (F.U 0) := ChartedSpace.locallyConnectedSpace ℂ (F.U 0)
  obtain ⟨u, hh, hrec, hdist, hneigh⟩ :=
    P.exists_compact_regular_jordan_leaf_neighborhoods hF hthin hp
  refine ⟨u, hh, hrec, hdist, ?_⟩
  intro K hK hcK e
  obtain ⟨Q, c, d, hQ, hKQ, hregular, s, t, hfront, hs, ht⟩ :=
    hneigh K hK hcK.nonempty
  exact e.exists_level_separator_of_regular_finite_boundary hgenus (u 0) (hh 0)
    Q K hQ hcK hKQ hregular Subtype.val Subtype.val s t hfront hs ht

end MCWDClassification

