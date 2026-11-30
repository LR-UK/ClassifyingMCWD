module
public import MCWDClassification.Prop52ActualTrimmedTranslationFibres
public import MCWDClassification.Prop52ActualCoordinateUniversalCover

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The already proved trimmed DISC-fibre criterion expressed at actual
complex full-coordinate points, including points on closed-band boundaries.
Only the same positive safety radius is retained. -/
theorem projectedCoordinate_fibre_iff_of_trimmed_disc_fibres
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D)
    (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (hfibre : ∀ a b : unitDisc,
      ball (C.coordinate n a) ρ ⊆ (C.planeChart n).target →
      ball (C.coordinate n b) ρ ⊆ (C.planeChart n).target →
      ((P.cover (n+A.cutoff)).projection a = (P.cover (n+A.cutoff)).projection b ↔
        ∃ k : ℤ, C.coordinate n b = C.coordinate n a+((k • C.period n : ℝ) : ℂ)))
    (ζ ω : ℂ) (hζ : ball ζ ρ ⊆ (C.planeChart n).target)
    (hω : ball ω ρ ⊆ (C.planeChart n).target) :
    C.projectedCoordinate N n ζ = C.projectedCoordinate N n ω ↔
      ∃ k : ℤ, ω = ζ+((k • C.period n : ℝ) : ℂ) := by
  have hζU := hζ (mem_ball_self hρ)
  have hωU := hω (mem_ball_self hρ)
  let aa := (C.fullCoordinateHomeomorph n).symm ⟨ζ,hζU⟩
  let bb := (C.fullCoordinateHomeomorph n).symm ⟨ω,hωU⟩
  have ha : C.coordinate n aa = ζ := by
    have hh := congrArg (fun x : C.fullCoordinateDomain n => (x : ℂ))
      ((C.fullCoordinateHomeomorph n).apply_symm_apply ⟨ζ,hζU⟩)
    simpa only [fullCoordinateHomeomorph_coe] using hh
  have hb : C.coordinate n bb = ω := by
    have hh := congrArg (fun x : C.fullCoordinateDomain n => (x : ℂ))
      ((C.fullCoordinateHomeomorph n).apply_symm_apply ⟨ω,hωU⟩)
    simpa only [fullCoordinateHomeomorph_coe] using hh
  have hh := hfibre aa bb (by rw [ha];exact hζ) (by rw [hb];exact hω)
  rw [ha,hb] at hh
  rw [←ha,←hb,C.projectedCoordinate_at_disc N n aa,C.projectedCoordinate_at_disc N n bb,
    (N.open_embedding (n+A.cutoff)).injective.eq_iff,ha,hb]
  exact hh
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
