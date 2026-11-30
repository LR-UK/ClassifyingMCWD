module
public import MCWDClassification.AhlforsUniformCapsRelativeArcs
public import MCWDClassification.AhlforsUniformSphericalLoopCaps

@[expose] public section
noncomputable section
open Set MeasureTheory Bornology
open scoped ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- Ordinary actual relative separator curves. The loop constructor retains
a closed path and its actual Jordan range inside U. The crosscut constructor
retains the original injective path, frontier endpoints and interior in U.
Neither constructor contains a cap, area bound or separator conclusion. -/
inductive ActualRelativeCurve (U : Set ℂ) where
  | loop {p : ℂ} (γ : Path p p) (hJordan : TauCeti.IsJordanCurve (range γ))
      (hinside : range γ ⊆ U) : ActualRelativeCurve U
  | crosscut {p q : ℂ} (γ : Path p q) (hp : p ∈ frontier U) (hq : q ∈ frontier U)
      (hinj : Function.Injective γ)
      (hinside : ∀ t : unitInterval,t ≠ 0 → t ≠ 1 → γ t ∈ U) : ActualRelativeCurve U

/-- The unchanged actual path, including endpoints and every traversal. -/
def ActualRelativeCurve.trace {U : Set ℂ} : ActualRelativeCurve U → unitInterval → ℂ
  | .loop γ _ _ => γ
  | .crosscut γ _ _ _ _ => γ

/-- The actual physical curve inside the target: all of an interior loop,
or the open arc of a boundary-to-boundary crosscut. -/
def ActualRelativeCurve.relativeCarrier {U : Set ℂ} : ActualRelativeCurve U → Set ℂ
  | .loop γ _ _ => range γ
  | .crosscut γ _ _ _ _ => γ '' Ioo (0:unitInterval) 1

/-- Retain which actual closing boundary was constructed. Interior loops
use their original range; crosscuts use the actual inverse-chart chord. -/
def ActualRelativeCurve.IsActualCapBoundary {U : Set ℂ} : ActualRelativeCurve U → Set ℂ → Prop
  | .loop γ _ _, C => C = range γ
  | .crosscut γ _ _ _ _, C => ∃ e : ℂ ≃ₜ ℂ,C = chartCrosscutBoundary e γ

theorem ActualRelativeCurve.relativeCarrier_isConnected {U : Set ℂ}
    (c : ActualRelativeCurve U) : IsConnected c.relativeCarrier := by
  cases c with
  | loop γ hJ _ => exact hJ.isConnected
  | crosscut γ _ _ _ _ =>
    exact (isConnected_Ioo (show (0:unitInterval) < 1 from zero_lt_one)).image γ
      γ.continuous.continuousOn

/-- One target-only threshold and constant for BOTH actual short loops and
actual short crosscuts. Every cap, its location and its spherical-area bound
are DERIVED from the frozen factories. Actual relative carriers are retained. -/
theorem finite_jordan_polygon_uniform_mixed_relative_caps
    {U : Set ℂ} (hU : IsOpen U) (hcU : IsConnected U) (hbU : IsBounded U)
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s,C)
    (hpoly : ∀ C ∈ s,∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) :
    ∃ ε : ℝ,0 < ε ∧ ∃ a : ℝ,0 < a ∧
      ∀ c : ActualRelativeCurve U,∀ L : ℝ,0 ≤ L → L < ε →
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (c.trace t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal L →
      ∃ C : Set ℂ,c.IsActualCapBoundary C ∧ TauCeti.IsJordanCurve C ∧
        U ∩ C = c.relativeCarrier ∧ ComplexApproximation.fill C \ C ⊆ U ∧
        (∫⁻ z in ComplexApproximation.fill C,ENNReal.ofReal (4/(1+‖z‖^2)^2)) ≤
          4 * (ENNReal.ofReal (a*L) * NNReal.pi) := by
  obtain ⟨εl,hεl,al,hal,hloops⟩ := finite_jordan_polygon_uniform_spherical_loop_fills
    hU hcU hbU s hJ hdis hfront hpoly
  obtain ⟨εc,hεc,ac,hac,hcuts⟩ := finite_jordan_polygon_uniform_spherical_caps_with_relative_arc
    hU hcU hbU s hJ hdis hfront hpoly
  refine ⟨min εl εc,lt_min hεl hεc,al+ac,add_pos hal hac,?_⟩
  intro c L hL hshort hvar
  cases c with
  | loop γ hJordan hinside =>
    obtain ⟨hfill,harea⟩ := hloops unitInterval γ univ 0 L (mem_univ _)
      (by simpa only [image_univ] using hinside) hL
      (hshort.trans_le (min_le_left _ _)) hvar
    simp only [image_univ] at hfill harea
    refine ⟨range γ,rfl,hJordan,inter_eq_right.mpr hinside,
      (fun _ hz => hfill hz.1),?_⟩
    exact harea.trans (mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hac.le) hL)) le_rfl))
  | crosscut γ hp hq hinj hinside =>
    obtain ⟨e,hJordan,hfill,harc,harea⟩ := hcuts _ _ hp hq γ hinj hinside L hL
      (hshort.trans_le (min_le_right _ _)) hvar
    refine ⟨chartCrosscutBoundary e γ,⟨e,rfl⟩,hJordan,harc,hfill,?_⟩
    exact harea.trans (mul_le_mul' le_rfl (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hal.le) hL)) le_rfl))

end MCWDClassification
