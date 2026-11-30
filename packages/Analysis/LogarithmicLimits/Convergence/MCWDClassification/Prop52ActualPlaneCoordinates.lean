module
public import MCWDClassification.Prop52ConstructedCoordinateData
public import MCWDClassification.Prop52NormalizedPlaneData
public import MCWDClassification.SurfaceHarmonicPullback

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The constructed full coordinate as an open conformal chart. -/
def planeChart (C : Prop52FullCoordinateData A) (n : ℕ) :
    OpenPartialHomeomorph ℂ ℂ :=
  (C.analytic n).differentiableOn.toOpenPartialHomeomorph isOpen_ball (C.injective n)

@[simp] theorem planeChart_source (C : Prop52FullCoordinateData A) (n : ℕ) :
    (C.planeChart n).source = ball (0 : ℂ) 1 := by
  simp only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_source]

@[simp] theorem planeChart_target (C : Prop52FullCoordinateData A) (n : ℕ) :
    (C.planeChart n).target = C.coordinate n '' ball (0 : ℂ) 1 := by
  simp only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_target]

@[simp] theorem planeChart_apply (C : Prop52FullCoordinateData A) (n : ℕ) (ζ : ℂ) :
    C.planeChart n ζ = C.coordinate n ζ := by
  simp only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_apply]
/-- The actual plane-valued universal-cover map in the constructed strip
coordinate. Outside its open strip/half-plane domain the extension is immaterial. -/
def projectedCoordinate (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (ζ : ℂ) : ℂ :=
  N.embedding (n + A.cutoff)
    (discMapExtension (P.cover (n + A.cutoff)).projection ((C.planeChart n).symm ζ))

/-- The projected coordinate is the SAME actual embedded universal cover. -/
theorem projectedCoordinate_at_disc (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (a : unitDisc) :
    C.projectedCoordinate N n (C.coordinate n a) =
      N.embedding (n + A.cutoff) ((P.cover (n + A.cutoff)).projection a) := by
  unfold projectedCoordinate
  have hleft := (C.planeChart n).left_inv (show (a : ℂ) ∈ (C.planeChart n).source by simpa only [planeChart_source, unitDisc, TopologicalSpace.Opens.mem_mk] using a.property)
  rw [planeChart_apply] at hleft
  rw [hleft]
  rw [discMapExtension_coe]

/-- The actual plane map fixes the normalized base point1. -/
theorem projectedCoordinate_zero (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    C.projectedCoordinate N n 0 = 1 := by
  have h := C.projectedCoordinate_at_disc N n discZero
  have hz : (discZero : ℂ) = 0 := rfl
  rw [hz, C.zero n, P.cover_zero, N.base_one] at h
  exact h

/-- The projected coordinate omits the puncture0. -/
theorem projectedCoordinate_ne_zero (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (ζ : ℂ) :
    C.projectedCoordinate N n ζ ≠ 0 := N.avoids_zero _ _

/-- Holomorphicity is inherited from the actual universal cover and plane
embedding, composed with the inverse of the full conformal coordinate. -/
theorem projectedCoordinate_mdifferentiableOn (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (C.projectedCoordinate N n) (C.planeChart n).target := by
  have hi : DifferentiableOn ℂ (C.planeChart n).symm (C.planeChart n).target :=
    by simpa only [planeChart, DifferentiableOn.toOpenPartialHomeomorph_target] using
      (C.analytic n).differentiableOn.differentiableOn_toOpenPartialHomeomorph_symm
        isOpen_ball (C.injective n)
  have hp := discMapExtension_mdifferentiableOn (P.cover (n + A.cutoff)).projection
    (P.cover (n + A.cutoff)).holomorphic
  have hm : MapsTo (C.planeChart n).symm (C.planeChart n).target (ball (0 : ℂ) 1) := by
    simpa only [planeChart_source] using (C.planeChart n).mapsTo_symm
  have hcomp := hp.comp hi.mdifferentiableOn hm
  exact (N.holomorphic (n + A.cutoff)).comp_mdifferentiableOn hcomp

/-- The full strip/half-plane map covers the entire actual embedded domain. -/
theorem projectedCoordinate_image (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) :
    C.projectedCoordinate N n '' (C.planeChart n).target =
      range (N.embedding (n + A.cutoff)) := by
  apply Subset.antisymm
  · rintro w ⟨ζ, _, rfl⟩
    exact ⟨_, rfl⟩
  · rintro w ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := (P.cover (n + A.cutoff)).surjective x
    refine ⟨C.coordinate n a, ?_, C.projectedCoordinate_at_disc N n a⟩
    simpa only [planeChart_apply] using (C.planeChart n).map_source (show (a : ℂ) ∈ (C.planeChart n).source by simpa only [planeChart_source, unitDisc, TopologicalSpace.Opens.mem_mk] using a.property)

/-- Positive real periods of the constructed SAME coordinate are actual
periods of the embedded covering map on its full domain. -/
theorem projectedCoordinate_periods (C : Prop52FullCoordinateData A)
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, 0 < C.period n ∧ ∀ ζ ∈ (C.planeChart n).target,
      ζ + (C.period n : ℂ) ∈ (C.planeChart n).target ∧
      C.projectedCoordinate N n (ζ + (C.period n : ℂ)) = C.projectedCoordinate N n ζ := by
  filter_upwards [C.translation] with n hn
  refine ⟨hn.1, ?_⟩
  intro ζ hζ
  rw [planeChart_target] at hζ
  obtain ⟨a, ha, rfl⟩ := hζ
  let v : unitDisc := ⟨a, ha⟩
  have hshift : C.coordinate n ((C.generator n).val.val v) =
      C.coordinate n a + (C.period n : ℂ) := hn.2 v
  constructor
  · rw [← hshift]
    simpa only [planeChart_apply] using (C.planeChart n).map_source (show (((C.generator n).val.val v : unitDisc) : ℂ) ∈ (C.planeChart n).source by simpa only [planeChart_source, unitDisc, TopologicalSpace.Opens.mem_mk] using ((C.generator n).val.val v).property)
  · rw [← hshift, C.projectedCoordinate_at_disc N n ((C.generator n).val.val v)]
    change N.embedding _ ((P.cover _).projection ((C.generator n).val.val v)) =
      C.projectedCoordinate N n (C.coordinate n v)
    rw [(C.generator n).property v, C.projectedCoordinate_at_disc N n v]

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData



