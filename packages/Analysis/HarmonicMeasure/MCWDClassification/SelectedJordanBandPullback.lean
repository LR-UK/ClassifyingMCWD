module
public import MCWDClassification.SelectedRegularBandPullback
public import MCWDClassification.ProperLeafFiniteUnion
public import MCWDClassification.SystemOpenMaps

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.PreferredDiscLift

/-- Openness of every finite iterate, including iterates starting at later times. -/
theorem iterate_isOpenMap {F : HyperbolicSystem} {z : F.U 0}
    (P : PreferredDiscLift F z) (n k : ℕ) : IsOpenMap (F.iterate n k) := by
  induction k with
  | zero =>
      intro U hU
      simpa using hU
  | succ k ih => exact (P.system_map_isOpenMap (n + k)).comp ih

/-- The selected band construction for the actual proper thin system has
Jordan leaves as boundary components. The enclosing late harmonic band is
supplied separately; this is the pullback step in Proposition 5.3. -/
theorem exists_selected_jordan_band_pullback
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (hp : ∀ n, IsProperMap (F.map n))
    (u : ∀ n, C(F.U n, ℝ))
    (hrec : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hnon : ∀ n, ∃ x y, u n x ≠ u n y)
    (hu : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (n k : ℕ) (K : Set (F.U n)) (A W : Set (F.U (n + k)))
    (hA : IsCompact A) (hW : IsOpen W) (hopen : IsOpenMap (u (n + k)))
    (l a b r : ℝ) (hla : l < a) (hab : a ≤ b) (hbr : b < r)
    (hband : A = W ∩ (u (n + k)) ⁻¹' Icc l r)
    (hKA : (F.iterate n k) '' K ⊆ A)
    (hK : ∀ x ∈ K, a ≤ u (n + k) (F.iterate n k x) ∧
      u (n + k) (F.iterate n k x) ≤ b)
    (hsat : ∀ y ∈ A, levelComponent (u (n + k)) y ⊆ A)
    (hr : ∀ y ∈ A,
      fderiv ℝ (u (n + k) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0) :
    ∃ (Q : Set (F.U n)) (c d : ℝ), IsCompact Q ∧ K ⊆ interior Q ∧
      ∃ (s : Finset ↥(frontier Q ∩ {x | u n x = c}))
        (t : Finset ↥(frontier Q ∩ {x | u n x = d})),
        frontier Q = (⋃ x ∈ s, levelComponent (u n) x.val) ∪
          (⋃ x ∈ t, levelComponent (u n) x.val) ∧
        (∀ x ∈ s, TauCeti.IsJordanCurve (levelComponent (u n) x.val)) ∧
        (∀ x ∈ t, TauCeti.IsJordanCurve (levelComponent (u n) x.val)) := by
  obtain ⟨B, c, d, _, hcompact, hinside, hregular, s, t, hfront⟩ :=
    exists_selected_regular_band_pullback (F.iterate n k) (F.iterate_mdifferentiable n k)
      (P.iterate_isOpenMap n k) (F.iterate_isProperMap hp n k)
      (u n) (u (n + k)) (u (n + k)).continuous hopen
      (F.coordinate_eq_after_iterate (fun j => u j) hrec n k)
      A W ((F.iterate n k) '' K) hA hW l a b r hla hab hbr hband hKA
      (by rintro y ⟨x, hx, rfl⟩; exact hK x hx) hsat
      (fun x _ => hh n x (mem_univ x))
      (fun y _ => hh (n + k) y (mem_univ y)) hr
  refine ⟨(F.iterate n k) ⁻¹' B, c, d, hcompact, ?_, s, t, hfront, ?_, ?_⟩
  · intro x hx
    exact hinside (mem_image_of_mem (F.iterate n k) hx)
  · intro x hx
    apply isJordanCurve_regular_harmonic_leaf_at_every_time F hF hthin hp
      (fun j => u j) hh hnon hu n x.val
    intro y hy
    apply hregular y
    rw [hfront]
    exact Or.inl (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hy⟩⟩)
  · intro x hx
    apply isJordanCurve_regular_harmonic_leaf_at_every_time F hF hthin hp
      (fun j => u j) hh hnon hu n x.val
    intro y hy
    apply hregular y
    rw [hfront]
    exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, hy⟩⟩)

end MCWDClassification.PreferredDiscLift
