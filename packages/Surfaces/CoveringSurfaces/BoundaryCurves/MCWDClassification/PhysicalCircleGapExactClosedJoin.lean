module
public import MCWDClassification.CanonicalCirclePathMetric
public import MCWDClassification.PhysicalCircleExitCyclicOrder
public import TauCeti.Topology.JordanCurve.Basic
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
open scoped ENNReal
namespace MCWDClassification

/-- The complete ACTUAL circular gap has an injective path between its
original exits, exact closed carrier, and the original spherical budget.
This supplies closure and endpoint matching, not only a path subset. -/
theorem physical_circle_gap_exact_closed_join (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {x y : ℂ} (hne : x ≠ y) (hx : x ∈ sphere p ρ) (hy : y ∈ sphere p ρ) :
    let G := {z : ℂ | z ∈ sphere p ρ ∧ Complex.orthonormalBasisOneI.repr (z-p) ∈
      Plane.arcCCW (physicalCircleExitDirection p x) (physicalCircleExitDirection p y)}
    ∃ q : Path x y,Injective q ∧ range q = G ∪ {x,y} ∧ closure G = range q ∧
      eVariationOn (fun t => NoWanderingDomains.stereoEmbed (q t : OnePoint ℂ)) univ ≤
        ENNReal.ofReal (4*Real.pi*ρ) := by
  let H := TauCeti.sphereCircleHomeomorph p hρ
  let X : Circle := H ⟨x,hx⟩
  let Y : Circle := H ⟨y,hy⟩
  let F : Circle → ℂ := fun z => (H.symm z : ℂ)
  have hFc : Continuous F := continuous_subtype_val.comp H.symm.continuous
  have hFi : Injective F := Subtype.val_injective.comp H.symm.injective
  have hF (z : Circle) : F z = p+(ρ : ℂ)*(z : ℂ) := TauCeti.coe_sphereCircleHomeomorph_symm_apply p hρ z
  have hFX : F X = x := congrArg Subtype.val (H.symm_apply_apply ⟨x,hx⟩)
  have hFY : F Y = y := congrArg Subtype.val (H.symm_apply_apply ⟨y,hy⟩)
  have hXY : X ≠ Y := fun h => hne (hFX.symm.trans ((congrArg F h).trans hFY))
  have hcoord (z : Circle) : Complex.orthonormalBasisOneI.repr (F z-p) =
      ρ • Complex.orthonormalBasisOneI.repr (z : ℂ) := by
    rw [hF,add_sub_cancel_left,← Complex.real_smul,LinearIsometryEquiv.map_smul]
  have hdir (z : Circle) : physicalCircleExitDirection p (F z) =
      Complex.orthonormalBasisOneI.repr (z : ℂ) := by
    unfold physicalCircleExitDirection
    rw [hcoord,Plane.dir,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,
      LinearIsometryEquiv.norm_map,z.norm_coe,mul_one,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  let Q := {z : Circle | Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ Plane.arcCCW
    (Complex.orthonormalBasisOneI.repr (X : ℂ)) (Complex.orthonormalBasisOneI.repr (Y : ℂ))}
  let G := {z : ℂ | z ∈ sphere p ρ ∧ Complex.orthonormalBasisOneI.repr (z-p) ∈
    Plane.arcCCW (physicalCircleExitDirection p x) (physicalCircleExitDirection p y)}
  have him : F '' Q = G := by
    have hdX : physicalCircleExitDirection p x = Complex.orthonormalBasisOneI.repr (X : ℂ) := hFX ▸ hdir X
    have hdY : physicalCircleExitDirection p y = Complex.orthonormalBasisOneI.repr (Y : ℂ) := hFY ▸ hdir Y
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨(H.symm v).property,?_⟩
      rw [hcoord,hdX,hdY]
      exact (Plane.smul_mem_arcCCW hρ).mpr hv
    · rintro ⟨hz,hzg⟩
      let v := H ⟨z,hz⟩
      have hv : F v = z := congrArg Subtype.val (H.symm_apply_apply ⟨z,hz⟩)
      refine ⟨v,?_,hv⟩
      rw [← hv,hcoord,hdX,hdY] at hzg
      exact (Plane.smul_mem_arcCCW hρ).mp hzg
  obtain ⟨q,hqi,hqr,hqc,hchoice⟩ := circle_arcCCW_exact_closed_path hXY
  let P : Path x y := (q.map hFc).cast hFX.symm hFY.symm
  have hP (t : unitInterval) : P t = F (q t) := rfl
  have hrange : range P = G ∪ {x,y} := by
    change range (F ∘ q) = _
    rw [range_comp,hqr,image_union,him]
    simp only [image_insert_eq,image_singleton,hFX,hFY]
  refine ⟨P,hFi.comp hqi,hrange,?_,?_⟩
  · change closure G = range (F ∘ q)
    rw [← him,hFc.isClosedMap.closure_image_eq_of_continuous hFc,hqc,range_comp]
  · change eVariationOn (fun t => NoWanderingDomains.stereoEmbed (F (q t) : OnePoint ℂ)) univ ≤ _
    simp only [hF]
    rcases hchoice with rfl | rfl
    · exact circle_path_physical_spherical_variation p hρ X Y
    · exact circle_path_reverse_physical_spherical_variation p hρ Y X
end MCWDClassification
