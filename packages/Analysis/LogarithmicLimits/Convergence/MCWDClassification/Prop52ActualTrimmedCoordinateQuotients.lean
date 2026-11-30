module
public import MCWDClassification.Prop52ActualTrimmedTranslationFibres
public import MCWDClassification.Prop52OpenImageCoverProjection
public import MCWDClassification.Prop52ActualCoordinateUniversalCover

@[expose] public section
open Set Function Filter Metric Topology AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The actual image of ANY open band lying inside the universal boundary
margin has a CONSTRUCTED holomorphic translation quotient. Both image and
quotient coordinate refer to the author's SAME full projection and period. -/
theorem exists_uniform_trimmed_coordinate_quotients
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (C : Prop52FullCoordinateData A) (N : Prop52NormalizedPlaneData F z u D) :
    ∃ K : ℝ, 1 < K ∧ ∀ᶠ n in atTop, 0 < C.period n ∧
      ∀ W : TopologicalSpace.Opens ℂ, (W : Set ℂ).Nonempty →
      (∀ ζ ∈ W, ball ζ (K*C.period n) ⊆ (C.planeChart n).target) →
      ∃ (B : TopologicalSpace.Opens ℂ) (q : C(W,B)) (e : OpenPartialHomeomorph B ℂ),
      (B : Set ℂ) = C.projectedCoordinate N n '' (W : Set ℂ) ∧
      (∀ a : W, (q a : ℂ) = C.projectedCoordinate N n a) ∧
      e.source = univ ∧ e.target = translationExp (C.period n) '' (W : Set ℂ) ∧
      (∀ a : W, e (q a) = translationExp (C.period n) a) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  obtain ⟨K,hK,hfib⟩ := C.exists_uniform_trimmed_coordinate_fibre_iff
  refine ⟨K,hK,?_⟩
  filter_upwards [hfib] with n hn
  refine ⟨hn.1,?_⟩
  intro W hWne hball
  let U := C.fullCoordinateDomain n
  let V := N.planeDomain (n+A.cutoff)
  let p := C.fullCoordinateProjection N n
  have hWU : (W : Set ℂ) ⊆ U := by
    intro a ha
    exact hball a ha (mem_ball_self (mul_pos (lt_trans zero_lt_one hK) hn.1))
  have hpr (a : U) : (p a : ℂ) = C.projectedCoordinate N n a :=
    C.fullCoordinateProjection_coe N n a
  have hph : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p := by
    apply (mdifferentiable_subtypeVal_comp_iff V p).mp
    have heq : (Subtype.val ∘ p) = fun a : U => C.projectedCoordinate N n a := funext hpr
    rw [heq]
    intro a
    exact ((C.projectedCoordinate_mdifferentiableOn N n a a.2).mdifferentiableAt
      (U.isOpen.mem_nhds a.2)).comp a (mdifferentiable_subtype_val U a)
  obtain ⟨B,q,hq,hB,hquot,hl,hhq⟩ := prop52_exists_open_image_projection U V W hWU p
    (C.fullCoordinateProjection_universal N n).1 hph
  have hqa (a : W) : (q a : ℂ) = C.projectedCoordinate N n a :=
    (hq a).trans (hpr ⟨a,hWU a.property⟩)
  have hpmod (a b : W) : q a = q b ↔
      ∃ k : ℤ, (b : ℂ) = (a : ℂ)+((k • C.period n : ℝ) : ℂ) := by
    let aa := (C.fullCoordinateHomeomorph n).symm ⟨a,hWU a.property⟩
    let bb := (C.fullCoordinateHomeomorph n).symm ⟨b,hWU b.property⟩
    have ha : C.coordinate n aa = (a : ℂ) := by
      have hh := congrArg (fun x : U => (x : ℂ))
        ((C.fullCoordinateHomeomorph n).apply_symm_apply ⟨a,hWU a.property⟩)
      simpa only [fullCoordinateHomeomorph_coe] using hh
    have hb : C.coordinate n bb = (b : ℂ) := by
      have hh := congrArg (fun x : U => (x : ℂ))
        ((C.fullCoordinateHomeomorph n).apply_symm_apply ⟨b,hWU b.property⟩)
      simpa only [fullCoordinateHomeomorph_coe] using hh
    have hh := hn.2 aa bb (by rw [ha]; exact hball a a.property)
      (by rw [hb]; exact hball b b.property)
    rw [ha,hb] at hh
    rw [Subtype.ext_iff,hqa a,hqa b,←ha,←hb,
      C.projectedCoordinate_at_disc N n aa,C.projectedCoordinate_at_disc N n bb,
      (N.open_embedding (n+A.cutoff)).injective.eq_iff]
    rw [ha,hb]
    exact hh
  obtain ⟨e,hes,het,he,heh,heih⟩ := open_domain_translation_quotient_coordinate
    W _ hWne q hquot hl hhq (C.period n) hn.1.ne' rfl hpmod
  refine ⟨B,q,e,?_,hqa,hes,het,he,heh,heih⟩
  rw [hB]
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a,a.property,(hpr ⟨a,hWU a.property⟩).symm⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,ha⟩,hpr ⟨a,hWU ha⟩⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
