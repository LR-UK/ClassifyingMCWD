module
public import MCWDClassification.ThinSystemAbsorbingAnnuli
public import MCWDClassification.AnnularTopology
public import MCWDClassification.AnnulusInteriorCovering

/-! # The existing absorbing diagonal construction, expressed with open annuli -/
@[expose] public section
noncomputable section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
namespace MCWDClassification

/-- A conformal annulus coordinate supplies the underlying topological annulus. -/
theorem HasConformalRoundAnnulusModel.isDoublyConnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {r : ℝ} (h : HasConformalRoundAnnulusModel M r) (hr : 0 ≤ r) (hr1 : r < 1) :
    IsDoublyConnected M := by
  obtain ⟨e,hes,het,_,_⟩ := h
  exact ⟨r,hr,hr1,⟨(Homeomorph.Set.univ M).symm.trans
    ((Homeomorph.setCongr hes).symm.trans
      (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr het)))⟩⟩


/-- The diagonal choice from AbsorbingAnnulusDiagonal, applied to its annular interiors. -/
theorem diagonal_absorbing_open_annuli
    (F : HyperbolicSystem)
    (K : ℕ → Set (F.U 0))
    (hex : ∀ Q : Set (F.U 0), IsCompact Q → ∃ k, Q ⊆ interior (K k))
    (B : (k n : ℕ) → TopologicalSpace.Opens (F.U n))
    (hBm : ∀ n, Monotone (fun k => (B k n : Set (F.U n))))
    (hbands : ∀ k, ∀ᶠ n in atTop,
      ContainsEssentialLoop (B k n : Set (F.U n)) ∧
      IsDoublyConnected (B k n) ∧
      MapsTo (F.map n) (B k n) (B k (n+1)) ∧
      IsCoveringMap (Set.rangeFactorization (fun x : B k n => F.map n x)) ∧
      ∀ x ∈ B k n,
        deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0)
    (hmod : ∀ k, Tendsto (fun n => conformalAnnulusModulus (B k n)) atTop (𝓝 ⊤))
    (hcover : ∀ k n, MapsTo (fun x => F.orbit x n) (interior (K k)) (B k n)) :
    ∃ (A : (n : ℕ) → TopologicalSpace.Opens (F.U n)) (n₀ : ℕ),
      (∀ n ≥ n₀,
        ContainsEssentialLoop (A n : Set (F.U n)) ∧
        IsDoublyConnected (A n) ∧
        MapsTo (F.map n) (A n) (A (n+1)) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => F.map n x)) ∧
        ∀ x ∈ A n,
          deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (A n)) atTop (𝓝 ⊤) ∧
      ∀ Q : Set (F.U 0), IsCompact Q →
        ∀ᶠ n in atTop, MapsTo (fun x => F.orbit x n) Q (A n) := by
  classical
  have ht : ∀ k, ∃ t, ∀ n ≥ t,
      (ContainsEssentialLoop (B k n : Set (F.U n)) ∧
      IsDoublyConnected (B k n) ∧
      MapsTo (F.map n) (B k n) (B k (n+1)) ∧
      IsCoveringMap (Set.rangeFactorization (fun x : B k n => F.map n x)) ∧
      ∀ x ∈ B k n,
        deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0) ∧
      (k : ℝ≥0∞) < conformalAnnulusModulus (B k n) := by
    intro k
    exact eventually_atTop.mp ((hbands k).and
      ((ENNReal.tendsto_nhds_top_iff_nat.mp (hmod k)) k))
  choose t ht using ht
  obtain ⟨j,hjm,hjlim,hjvalid⟩ := exists_monotone_admissible_stage t
  let A : (n : ℕ) → TopologicalSpace.Opens (F.U n) := fun n => B (j n) n
  have hadmiss : ∀ᶠ n in atTop, t (j n) ≤ n := by
    filter_upwards [eventually_ge_atTop (t 0)] with n hn
    exact hjvalid n hn
  have hgeom : ∀ᶠ n in atTop,
      ContainsEssentialLoop (A n : Set (F.U n)) ∧
      IsDoublyConnected (A n) ∧
      MapsTo (F.map n) (A n) (A (n+1)) ∧
        IsCoveringMap (Set.rangeFactorization (fun x : A n => F.map n x)) ∧
      ∀ x ∈ A n,
        deriv (surfaceMapInCharts (F.map n) x) (chartAt ℂ x x) ≠ 0 := by
    filter_upwards [hadmiss] with n hn
    obtain ⟨hess,hd,hmap,hcov,hreg⟩ := (ht (j n) n hn).1
    exact ⟨hess,hd,fun x hx => hBm (n+1) (hjm (Nat.le_succ n)) (hmap hx),hcov,hreg⟩
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hgeom
  refine ⟨A,n₀,hn₀,?_,?_⟩
  · apply ENNReal.tendsto_nhds_top_iff_nat.mpr
    intro k
    filter_upwards [hadmiss,hjlim.eventually (eventually_ge_atTop k)] with n hn hkn
    exact (show (k : ℝ≥0∞) ≤ (j n : ℝ≥0∞) by exact_mod_cast hkn).trans_lt
      (ht (j n) n hn).2
  · intro Q hQ
    obtain ⟨k,hk⟩ := hex Q hQ
    filter_upwards [hjlim.eventually (eventually_ge_atTop k)] with n hn
    intro x hx
    exact hBm n hn (hcover k n (hk hx))

end MCWDClassification
