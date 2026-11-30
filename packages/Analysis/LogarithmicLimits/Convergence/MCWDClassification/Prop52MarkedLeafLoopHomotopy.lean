module
public import MCWDClassification.Prop52MarkedLeafGeneratorArcs
public import MCWDClassification.Prop52ActualFundamentalJordanCurves

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- Paths joining the same two points in the universal disc project to
homotopic based loops when those endpoints share a covering fibre. -/
theorem prop52_projectedLoops_homotopic
    {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) {a b : unitDisc}
    (Γ₁ Γ₂ : Path a b) (hb : p.projection b = p.projection a) :
    (projectedLoop p Γ₁ hb).Homotopic (projectedLoop p Γ₂ hb) := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  exact (SimplyConnectedSpace.paths_homotopic Γ₁ Γ₂).map
    (⟨p.projection, p.continuous⟩ : C(unitDisc, M))

namespace PreferredDiscLift.Prop52FullCoordinateData

/-- The ACTUAL real fundamental loop is homotopic in the SAME surface to
a loop in the preferred marked contracting leaf, using arcs with the SAME
minimizing deck endpoint. This connects the source separation hypotheses to
the real-axis curve without replacing the retained harmonic/foliation data. -/
theorem real_fundamental_loop_homotopic_to_marked_leaf
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop,
      ∃ Γ₁ Γ₂ : Path discZero ((C.generator n).val.val discZero),
        (∀ s : unitInterval, Γ₁ s = C.realLift n (C.period n * (s : ℝ))) ∧
        (P.cover (n + A.cutoff)).projection '' range Γ₂ ⊆
          (D (n + A.cutoff)).leaf (F.orbit z (n + A.cutoff)) ∧
        (projectedLoop (P.cover (n + A.cutoff)) Γ₁ ((C.generator n).property discZero)).Homotopic
          (projectedLoop (P.cover (n + A.cutoff)) Γ₂ ((C.generator n).property discZero)) := by
  filter_upwards [C.minimizing_generator_marked_leaf_arc D hD, C.realLift_translation] with n hleaf hn
  obtain ⟨β, _, h0, h1, hβleaf⟩ := hleaf
  let βR : C(unitInterval, unitDisc) :=
    ⟨fun s => C.realLift n (C.period n * (s : ℝ)),
      (C.realLift n).continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hR0 : βR 0 = discZero := by
    change C.realLift n (C.period n * 0) = discZero
    rw [mul_zero, realLift_zero]
  have hR1 : βR 1 = (C.generator n).val.val discZero := by
    change C.realLift n (C.period n * 1) = (C.generator n).val.val discZero
    rw [mul_one]
    simpa only [zero_add, realLift_zero] using hn.2 0
  let Γ₁ : Path discZero ((C.generator n).val.val discZero) := ⟨βR, hR0, hR1⟩
  let Γ₂ : Path discZero ((C.generator n).val.val discZero) := ⟨β, h0, h1⟩
  exact ⟨Γ₁, Γ₂, (fun _ => rfl), hβleaf,
    prop52_projectedLoops_homotopic (P.cover (n + A.cutoff)) Γ₁ Γ₂ ((C.generator n).property discZero)⟩

end PreferredDiscLift.Prop52FullCoordinateData
end MCWDClassification
