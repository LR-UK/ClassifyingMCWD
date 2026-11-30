module
public import MCWDClassification.Prop52ActualCoordinateUniversalCover
public import MCWDClassification.Prop52ActualMaximalPreimagePeriods

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}

/-- The actual full covering maps every open coordinate subdomain to an
open physical set, with no injectivity or quotient-coordinate assumption. -/
theorem projectedCoordinate_open_image_subdomain
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D)
    (n : ℕ) (W : TopologicalSpace.Opens ℂ) (hW : (W : Set ℂ) ⊆ (C.planeChart n).target) :
    IsOpen (C.projectedCoordinate N n '' (W : Set ℂ)) := by
  let U := C.fullCoordinateDomain n
  let V := N.planeDomain (n+A.cutoff)
  let i : W → U := Set.inclusion hW
  have hi : Topology.IsOpenEmbedding i :=
    Topology.IsOpenEmbedding.inclusion hW (W.isOpen.preimage continuous_subtype_val)
  let f : W → ℂ := fun a => (C.fullCoordinateProjection N n (i a) : ℂ)
  have hf : IsLocalHomeomorph f :=
    V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      ((C.fullCoordinateProjection_universal N n).1.isLocalHomeomorph.comp hi.isLocalHomeomorph)
  have him : range f = C.projectedCoordinate N n '' (W : Set ℂ) := by
    ext w
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,a.property,(C.fullCoordinateProjection_coe N n (i a)).symm⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,C.fullCoordinateProjection_coe N n (i ⟨a,ha⟩)⟩
  exact him ▸ hf.isOpenMap.isOpen_range

/-- The lower collar's actual image is open for its SAME positive K and
period, so extracted-annulus statements can use the image set directly. -/
theorem actual_lower_collar_image_open
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D)
    (n : ℕ) (K : ℝ) (hK : 0 < K) (ht : 0 < C.period n) :
    IsOpen (C.projectedCoordinate N n ''
      {ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0}) := by
  let W : TopologicalSpace.Opens ℂ := ⟨{ζ : ℂ | -1+K*C.period n < ζ.im ∧ ζ.im < 0},
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)⟩
  apply C.projectedCoordinate_open_image_subdomain N n W
  intro ζ hζ
  have hlow : (-1 : ℝ) < ζ.im := by
    have hρ := mul_pos hK ht
    linarith [hζ.1]
  rw [planeChart_target]
  rcases C.image n with hh | ⟨b,hb,hh⟩
  · rw [hh]
    exact hlow
  · rw [hh]
    exact ⟨hlow,hζ.2.trans hb⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
