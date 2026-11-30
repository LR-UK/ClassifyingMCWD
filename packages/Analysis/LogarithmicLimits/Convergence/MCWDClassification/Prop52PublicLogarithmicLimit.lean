module
public import MCWDClassification.Prop52ActualInnerRadiusLogLimit
public import MCWDClassification.Prop52PublicFoliationRetainedData

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Proposition5.2 (current source1251–1253), with the normalization in
1226–1249: the EXACT minimum round inner radii are eventually in(0,1), tend0,
and normalize the logarithms of the actual surface orbits to u0/u0(z)-1
locally uniformly. The SAME arbitrary normalized harmonic family and level
foliation from Theorem5.1 are retained. All preferred lifts, limit groups,
coordinates, periods, annuli and modulus estimates are constructed inside
the proof; none is an extra hypothesis or a replacement for the minimum. -/
theorem theorem_5_2
    (F : HyperbolicSystem) (z : F.U 0)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (u : ∀ n, C(F.U n, ℝ))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (hrange : (⋃ n, range (u n)) = Ioo (0 : ℝ) 1 ∨ (⋃ n, range (u n)) = Ioi (0 : ℝ))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n x, (D n).leaf x = levelComponent (u n : F.U n → ℝ) x)
    (N : Prop52NormalizedPlaneData F z u D) :
    let r : ℕ → ℝ := fun n => prop52InnerRadius (N.planeDomain n)
    (∀ᶠ n in atTop, 0 < r n ∧ r n < 1) ∧
    Tendsto r atTop (𝓝 0) ∧
    TendstoLocallyUniformly
      (fun n (x : F.U 0) => Real.log ‖N.embedding n (F.orbit x n)‖ / |Real.log (r n)|)
      (fun x => u 0 x/u 0 z-1) atTop := by
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨G,H,c,v,A,hc,hdesc,hgeom,hDv,α,β,hα,hαβ⟩ :=
    P.exists_retained_data_for_public_normalized_foliation hF hthin u hh hn hrec hdist D hD
  obtain ⟨c',v',A',κ,hκ,hc',_,hdesc',hmatch,hD'⟩ :=
    A.exists_positive_match_to_normalized_family hc u v hdesc D hDv α β hα hαβ hrange
  let N' := N.positiveScaleTransfer κ hκ hmatch
  have hrec' : ∀ n x, v' n x = v' (n+1) (F.map n x) := by
    intro n x
    rw [hmatch,hmatch,hrec]
  have hnon' : ¬ ∃ q : ℝ, ∀ x : F.U 0, v' 0 x = q := by
    rintro ⟨q,hq⟩
    obtain ⟨x,y,hxy⟩ := hn 0
    have heq := (hq x).trans (hq y).symm
    rw [hmatch,hmatch] at heq
    exact hxy (mul_left_cancel₀ hκ.ne' heq)
  obtain ⟨C⟩ := A'.exists_prop52FullCoordinateData hc' hgeom
  obtain ⟨B⟩ := C.exists_actual_primitive_cover_family hc' v' hdesc' D hD' N'
  have hfull := B.actual_exact_radius_orbit_log_limit hc' hdesc' hrec' hnon' hD'
  refine ⟨hfull.1,hfull.2.1,hfull.2.2.congr_right ?_⟩
  intro x
  rw [hmatch,hmatch]
  congr 1
  exact mul_div_mul_left (u 0 x) (u 0 z) hκ.ne'
end MCWDClassification
