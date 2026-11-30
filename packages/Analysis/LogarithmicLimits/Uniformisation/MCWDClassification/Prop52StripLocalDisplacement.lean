module
public import MCWDClassification.DiscAutomorphismValueDirection
public import MCWDClassification.PointedDiscNormality
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Function Metric AreaDeficit.Surfaces
open scoped Manifold Topology
noncomputable section
namespace MCWDClassification

/-- An actual holomorphic disc automorphism recentres any chosen point. -/
theorem prop52_exists_discAut_recenter (a : unitDisc) :
    ∃ r : DiscAut, r.val a = discZero ∧ r.val.symm discZero = a := by
  let q := discAutValueDirectionHomeomorph.symm (a,(1 : Circle))
  have hq : q.val discZero = a := by
    have h := congrArg Prod.fst (discAutValueDirectionHomeomorph.apply_symm_apply (a,(1 : Circle)))
    rw [discAutValueDirectionHomeomorph_apply] at h
    exact h
  let r : DiscAut := q⁻¹
  have hr : r.val a = discZero := by
    change q.val.symm a = discZero
    rw [←hq,q.val.symm_apply_apply]
  refine ⟨r,hr,?_⟩
  rw [←hr,r.val.symm_apply_apply]

/-- A Euclidean disc inside the author's FULL coordinate gives a uniform
displacement estimate for its actual translation, by the checked Schwarz
lemma. No hyperbolic collar or quotient injectivity is assumed. -/
theorem prop52_chart_translation_recentered_displacement_le
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hs : e.source = ball (0 : ℂ) 1)
    (hi : DifferentiableOn ℂ e.symm e.target)
    (a : unitDisc) (ζ : ℂ) (ha : e a = ζ)
    (ρ t : ℝ) (hρ : 0 < ρ) (ht : 0 < t) (htρ : t < ρ)
    (hball : ball ζ ρ ⊆ e.target) (r γ : DiscAut)
    (hr : r.val a = discZero)
    (htrans : e (γ.val a) = ζ+(t : ℂ)) :
    ‖(r.val (γ.val a) : ℂ)‖ ≤ t/ρ := by
  let R : ℂ → ℂ := planeExtension (fun v : unitDisc => (r.val v : ℂ))
  let L : ℂ → ℂ := fun w => ζ+(ρ : ℂ)*w
  let f : ℂ → ℂ := fun w => R (e.symm (L w))
  have hL : Differentiable ℂ L := (differentiable_const ζ).add ((differentiable_const (ρ : ℂ)).mul differentiable_id)
  have hLm : MapsTo L (ball (0 : ℂ) 1) e.target := by
    intro w hw
    apply hball
    rw [mem_ball,dist_eq_norm]
    have heq : L w-ζ = (ρ : ℂ)*w := by dsimp only [L]; ring
    rw [heq,norm_mul,Complex.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.mp hw)
  have him : MapsTo (e.symm : ℂ → ℂ) e.target (ball (0 : ℂ) 1) := by
    intro w hw
    rw [←hs]
    exact e.map_target hw
  have hR : DifferentiableOn ℂ R (ball (0 : ℂ) 1) :=
    planeExtension_differentiableOn ((mdifferentiable_subtype_val unitDisc).comp r.property.1)
  have hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
    hR.comp (hi.comp hL.differentiableOn hLm) (fun _ hw => him (hLm hw))
  have hEa : e.symm ζ = (a : ℂ) := by
    rw [←ha]
    exact e.left_inv (by rw [hs]; exact a.property)
  have hf0 : f 0 = 0 := by
    dsimp only [f,L]
    rw [mul_zero,add_zero,hEa]
    rw [show R (a : ℂ) = (r.val a : ℂ) from planeExtension_coe _ a,hr]
    rfl
  have hfm : MapsTo f (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro w hw
    let b : unitDisc := ⟨e.symm (L w),him (hLm hw)⟩
    have hb : f w = (r.val b : ℂ) := planeExtension_coe _ b
    rw [hb]
    exact ball_subset_closedBall (r.val b).property
  have hx : ‖((t/ρ : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg (div_nonneg ht.le hρ.le)]
    exact (div_lt_one hρ).mpr htρ
  have hh := Complex.norm_le_norm_of_mapsTo_ball hf hfm hf0 hx
  have hLt : L ((t/ρ : ℝ) : ℂ) = ζ+(t : ℂ) := by
    dsimp only [L]
    push_cast
    field_simp [hρ.ne']
  have hEγ : e.symm (ζ+(t : ℂ)) = (γ.val a : ℂ) := by
    rw [←htrans]
    exact e.left_inv (by rw [hs]; exact (γ.val a).property)
  change ‖R (e.symm (L ((t/ρ : ℝ) : ℂ)))‖ ≤ _ at hh
  rw [hLt,hEγ,show R (γ.val a : ℂ) = (r.val (γ.val a) : ℂ) from planeExtension_coe _ (γ.val a),
    Complex.norm_of_nonneg (div_nonneg ht.le hρ.le)] at hh
  exact hh
end MCWDClassification

