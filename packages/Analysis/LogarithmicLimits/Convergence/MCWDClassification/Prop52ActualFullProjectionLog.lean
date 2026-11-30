module
public import MCWDClassification.Prop52ActualMaximalPreimageImage
public import TauCeti.Analysis.Complex.BranchLogRoot
public import MCWDClassification.Prop52ExponentialNormalization

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- Reuse the existing holomorphic logarithm theorem on the actual full
strip/half-plane. The branch is fixed by the ACTUAL normalization P(0)=1. -/
theorem exists_actual_full_projection_normalized_log
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (C.planeChart n).target ∧ L 0 = 0 ∧
      ∀ ζ ∈ (C.planeChart n).target, Complex.exp (L ζ) = C.projectedCoordinate N n ζ := by
  have hsc : IsSimplyConnected (C.planeChart n).target :=
    (C.fullCoordinateProjection_universal N n).2.2
  have hp : DifferentiableOn ℂ (C.projectedCoordinate N n) (C.planeChart n).target := by
    intro ζ hζ
    exact ((C.projectedCoordinate_mdifferentiableOn N n ζ hζ).mdifferentiableAt
      ((C.planeChart n).open_target.mem_nhds hζ)).differentiableAt.differentiableWithinAt
  have hne : (0 : ℂ) ∉ (C.projectedCoordinate N n) '' (C.planeChart n).target := by
    rintro ⟨ζ, _, heq⟩; exact C.projectedCoordinate_ne_zero N n ζ heq
  obtain ⟨L, hL, hEq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
    hsc (C.planeChart n).open_target hp hne
  have h0 : (0 : ℂ) ∈ (C.planeChart n).target := by
    simpa only [Complex.ofReal_zero] using C.real_axis_mem_domain n 0
  have hL0 : Complex.exp (L 0) = 1 := (hEq h0).trans (C.projectedCoordinate_zero N n)
  refine ⟨fun ζ => L ζ-L 0, hL.sub_const _, sub_self _, ?_⟩
  intro ζ hζ
  have heq : Complex.exp (L ζ) = C.projectedCoordinate N n ζ := hEq hζ
  rw [Complex.exp_sub, heq, hL0, div_one]

/-- The actual full projection has a holomorphic lift through the AUTHOR'S
negative exponential with any selected positive period. This is a proved
branch on the whole full-coordinate domain, not an assumed annulus lift. -/
theorem exists_actual_full_negative_exponential_lift
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (C.planeChart n).target ∧ Φ 0 = 0 ∧
      ∀ ζ ∈ (C.planeChart n).target,
        translationExp t (-Φ ζ) = C.projectedCoordinate N n ζ := by
  obtain ⟨L, hL, h0, hEq⟩ := C.exists_actual_full_projection_normalized_log N n
  let k : ℂ := ((2*Real.pi/t : ℝ) : ℂ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero Real.two_pi_pos.ne' ht.ne')
  let Φ : ℂ → ℂ := fun ζ => Complex.I * L ζ / k
  refine ⟨Φ, ((differentiable_const Complex.I).differentiableOn.mul hL).div_const _, ?_, ?_⟩
  · simp only [Φ, h0, mul_zero, zero_div]
  · intro ζ hζ
    rw [prop52_negative_exponential_eq]
    have halg : -Complex.I * Φ ζ * k = L ζ := by
      dsimp only [Φ]
      field_simp
      simp [Complex.I_sq]
    change Complex.exp (-Complex.I * Φ ζ * k) = _
    rw [halg, hEq ζ hζ]
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

