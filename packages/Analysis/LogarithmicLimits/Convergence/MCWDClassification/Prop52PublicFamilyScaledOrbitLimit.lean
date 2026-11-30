module
public import MCWDClassification.Prop52PublicFoliationRetainedData
public import MCWDClassification.Prop52ActualScaledOrbitLogLimit

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Genuine Proposition5.2 numerator limit for the SAME arbitrary normalized
family and foliation from Theorem5.1, under exactly the paper's planar
normalization. ALL retained coordinates, covers, periods, kernel and family
matching are constructed internally. The final exact-inner-radius comparison
remains separate: this theorem deliberately uses the constructed period. -/
theorem prop52_exists_actual_scaled_orbit_limit_for_public_family
    (F : HyperbolicSystem) (z : F.U 0) (P : PreferredDiscLift F z)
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
    ∃ (M : ℕ) (t : ℕ → ℝ), Tendsto t atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < t n) ∧
      TendstoLocallyUniformly
        (fun n (x : F.U 0) => t n * Real.log ‖N.embedding (n+M) (F.orbit x (n+M))‖/(2*Real.pi))
        (fun x => u 0 x/u 0 z-1) atTop := by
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
  have hlim := B.actual_scaled_orbit_log_tendsto_harmonic_ratio hc' hdesc' hrec' hnon' hD'
  refine ⟨A'.cutoff,C.period,C.period_limit,C.translation.mono (fun _ hn => hn.1),hlim.congr_right ?_⟩
  intro x
  rw [hmatch,hmatch]
  congr 1
  exact mul_div_mul_left (u 0 x) (u 0 z) hκ.ne'
end MCWDClassification
