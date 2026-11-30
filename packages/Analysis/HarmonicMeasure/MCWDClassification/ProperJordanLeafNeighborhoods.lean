module
public import MCWDClassification.ThinSystemEnclosingBands
public import MCWDClassification.SelectedJordanBandPullback
public import MCWDClassification.JordanLeafBoundaryComponents

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- The compact neighbourhood with finite Jordan-leaf boundary used in
Proposition 5.3, constructed from the actual proper thin system. -/
theorem exists_compact_jordan_leaf_neighborhoods
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty →
        ∃ (Q : Set (F.U 0)) (c d : ℝ), IsCompact Q ∧ K ⊆ interior Q ∧
          ∃ (s : Finset ↥(frontier Q ∩ {x | u 0 x = c}))
            (t : Finset ↥(frontier Q ∩ {x | u 0 x = d})),
            frontier Q = (⋃ x ∈ s, levelComponent (u 0) x.val) ∪
              (⋃ x ∈ t, levelComponent (u 0) x.val) ∧
            (∀ x ∈ s, TauCeti.IsJordanCurve (levelComponent (u 0) x.val)) ∧
            (∀ x ∈ t, TauCeti.IsJordanCurve (levelComponent (u 0) x.val)) := by
  obtain ⟨u, hh, hopen, hrec, hn, hdist, hbands⟩ :=
    P.exists_regular_enclosing_orbit_bands hF hthin
  have hhol : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun x => F.orbit x n) := by
    intro n
    induction n with
    | zero => exact mdifferentiable_id
    | succ n ih => exact (F.holomorphic n).comp ih
  have hproper : ∀ n, IsProperMap (fun x => F.orbit x n) := by
    intro n
    induction n with
    | zero => exact isProperMap_id
    | succ n ih => exact (hp n).comp ih
  have hcoord : ∀ n x, u 0 x = u n (F.orbit x n) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; exact (ih x).trans (hrec n (F.orbit x n))
  refine ⟨u, hh, hrec, hdist, ?_⟩
  intro K hK hne
  obtain ⟨n, A, W, l, a, b, r, hA, hW, hla, hab, hbr, hband, hKA, hbounds, hsat, hr⟩ :=
    (hbands K hK hne).exists
  let f : F.U 0 → F.U n := fun x => F.orbit x n
  obtain ⟨B, c, d, _, hcompact, hinside, hregular, s, t, hfront⟩ :=
    exists_selected_regular_band_pullback f (hhol n) (P.orbit_isOpenMap n) (hproper n)
      (u 0) (u n) (u n).continuous (hopen n) (hcoord n)
      A W (f '' K) hA hW l a b r hla hab hbr hband hKA
      (by rintro y ⟨x, hx, rfl⟩; exact hbounds x hx) hsat
      (fun x _ => hh 0 x (mem_univ x)) (fun y _ => hh n y (mem_univ y)) hr
  refine ⟨f ⁻¹' B, c, d, hcompact, ?_, s, t, hfront, ?_, ?_⟩
  · intro x hx
    exact hinside (mem_image_of_mem f hx)
  · intro x hx
    apply isJordanCurve_regular_harmonic_leaf_at_every_time F hF hthin hp
      (fun j => u j) hh hn hdist 0 x.val
    intro y hy
    apply hregular y
    rw [hfront]
    exact Or.inl (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hy⟩⟩)
  · intro x hx
    apply isJordanCurve_regular_harmonic_leaf_at_every_time F hF hthin hp
      (fun j => u j) hh hn hdist 0 x.val
    intro y hy
    apply hregular y
    rw [hfront]
    exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hy⟩⟩)


/-- The boundary components of the constructed compact neighbourhood are
whole Jordan harmonic leaves, not merely subsets of such curves. -/
theorem exists_compact_neighborhoods_with_jordan_boundary_components
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n)) :
    ∃ u : ∀ n, C(F.U n, ℝ),
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ∀ K : Set (F.U 0), IsCompact K → K.Nonempty →
        ∃ Q : Set (F.U 0), IsCompact Q ∧ K ⊆ interior Q ∧
          ∀ x ∈ frontier Q,
            connectedComponentIn (frontier Q) x = levelComponent (u 0) x ∧
            TauCeti.IsJordanCurve (connectedComponentIn (frontier Q) x) := by
  obtain ⟨u, hh, hrec, hdist, hneigh⟩ := P.exists_compact_jordan_leaf_neighborhoods hF hthin hp
  refine ⟨u, hh, hrec, hdist, ?_⟩
  intro K hK hne
  obtain ⟨Q, c, d, hQ, hKQ, s, t, hfront, hs, ht⟩ := hneigh K hK hne
  refine ⟨Q, hQ, hKQ, ?_⟩
  intro x hx
  exact jordan_components_of_finite_leaf_boundary (u 0) (u 0).continuous
    (frontier Q) s t (fun a => a.val) (fun b => b.val) hfront hs ht x hx

end MCWDClassification.PreferredDiscLift
