module
public import MCWDClassification.MeromorphicFiniteTargetCornerRadii
public import MCWDClassification.ActualRelativeBoundaryFibre
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
@[expose] public section
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Topology ENNReal
namespace WanderingDynamics.PlaneMeromorphicMap

/-- Finite PHYSICAL target exceptions, including the one seam image, have
FINITE preimage on the ORIGINAL relative angular circle support. Actual
compact regular closure and the existing isolated-zero finite-fibre theorem
derive this fact. Their deletion changes no nonnegative source integral;
no null-preimage or exceptional-point hypothesis is supplied. -/
theorem forwardComponent_relative_circle_finite_target_exceptions
    (f : PlaneMeromorphicMap) (hn : ¬ ∃ c,∀ w,f.representative w = c)
    {z : ℂ} (hz : z ∈ f.fatouSet) (n : ℕ)
    {Ω : Set ℂ} (hΩk : IsCompact (closure Ω))
    (hΩV : closure Ω ⊆ f.forwardComponent z (n+1))
    (a : ℂ) {R : ℝ} (hR : 0 < R) (E : Set ℂ) (hE : E.Finite) :
    let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
    let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
    let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
    {θ ∈ Θ | f.representative (circleMap 0 R θ) ∈ E}.Finite ∧
      ∀ φ : ℝ → ℝ≥0∞,(∫⁻ θ in Θ,φ θ) =
        ∫⁻ θ in Θ \ (f.representative ∘ circleMap 0 R) ⁻¹' E,φ θ := by
  let W := (f.forwardComponent z n : Set ℂ) ∩ f.representative ⁻¹' Ω
  let C := connectedComponentIn (W ∩ ball (0 : ℂ) R) a
  let Θ := circleMap (0 : ℂ) R ⁻¹' (frontier C ∩ W) ∩ Ioo (-Real.pi) Real.pi
  let A := {θ ∈ Θ | f.representative (circleMap 0 R θ) ∈ E}
  obtain ⟨hK,hreg,_⟩ := f.forwardComponent_compact_target_radial_cut_area hn hz n Ω hΩk hΩV a R
  have hpre : (closure C ∩ f.representative ⁻¹' E).Finite :=
    f.finite_preimage_compact_regular hn hK hreg hE
  have him : (circleMap 0 R '' A).Finite := hpre.subset (by
    rintro p ⟨θ,hθ,rfl⟩
    exact ⟨frontier_subset_closure hθ.1.1.1,hθ.2⟩)
  have hγinj : InjOn (circleMap (0 : ℂ) R) (Ico (-Real.pi) Real.pi) :=
    injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)
  have hi : InjOn (circleMap 0 R) A :=
    hγinj.mono (by
      intro θ hθ
      exact Ioo_subset_Ico_self hθ.1.2)
  have hA : A.Finite := him.of_finite_image hi
  refine ⟨hA,?_⟩
  intro φ
  apply setLIntegral_congr
  filter_upwards [hA.countable.ae_notMem (volume : Measure ℝ)] with θ hθ
  apply propext
  constructor
  · intro hΘ
    exact ⟨hΘ,fun hhit => hθ ⟨hΘ,hhit⟩⟩
  · exact fun h => h.1

end WanderingDynamics.PlaneMeromorphicMap
