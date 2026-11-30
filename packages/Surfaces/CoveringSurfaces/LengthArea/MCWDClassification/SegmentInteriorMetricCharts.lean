module
public import MCWDClassification.AnalyticSegmentArcs
public import MCWDClassification.PolygonalArcComplexVertexData
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology NNReal
namespace MCWDClassification
/-- At an actual open segment point, the explicit complex affine map is a
GLOBAL chart with BOTH Lipschitz bounds and the exact local segment axis.
No analytic-parameter regularity or supplied metric chart is assumed. -/
theorem complex_segment_interior_bilipschitz_im_axis {a b p : ℂ}
    (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e p = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ p ∈ V ∧
      ∀ w ∈ V,w ∈ segment ℝ a b ↔ (e w).im = 0 := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let q : ℂ → ℂ := fun w => (w-a)/d
  let A : ℂ →ᵃ[ℝ] ℂ := d⁻¹ • (AffineMap.id ℝ ℂ-AffineMap.const ℝ ℂ a)
  have hA (w : ℂ) : A w = q w := by simp [A,q,div_eq_mul_inv,mul_comm]
  have hqa : q a = 0 := by simp [q]
  have hqb : q b = 1 := by simp [q,d,hd]
  have hclosed : q '' segment ℝ a b = segment ℝ (0 : ℂ) 1 := by
    simpa only [hA,hqa,hqb] using image_segment ℝ A a b
  have hopen : q '' openSegment ℝ a b = openSegment ℝ (0 : ℂ) 1 := by
    simpa only [hA,hqa,hqb] using image_openSegment ℝ A a b
  have hi : Injective q := by intro x y hxy;exact sub_left_inj.mp ((div_left_inj' hd).mp hxy)
  have hpre : q ⁻¹' segment ℝ (0 : ℂ) 1 = segment ℝ a b := by rw [←hclosed,preimage_image_eq _ hi]
  have hqp : q p ∈ openSegment ℝ (0 : ℂ) 1 := hopen ▸ mem_image_of_mem q hp
  obtain ⟨t,ht,htp⟩ := (openSegment_eq_image_lineMap ℝ (0 : ℂ) 1 ▸ hqp)
  have hqpim : (q p).im = 0 := by rw [←htp];simp [AffineMap.lineMap_apply_module]
  have hqpre : (q p).re ∈ Ioo (0 : ℝ) 1 := by rw [←htp];simpa [AffineMap.lineMap_apply_module] using ht
  let e : ℂ ≃ₜ ℂ := {
    toEquiv := {
      toFun := fun w => (w-p)/d
      invFun := fun z => z*d+p
      left_inv := by intro w;change (w-p)/d*d+p = w;rw [div_mul_cancel₀ _ hd,sub_add_cancel]
      right_inv := by intro z;change (z*d+p-p)/d = z;rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hd] }
    continuous_toFun := (continuous_id.sub continuous_const).div_const d
    continuous_invFun := (continuous_id.mul_const d).add_const p }
  have hL : LipschitzWith ‖d⁻¹‖₊ e := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((x-p)/d) ((y-p)/d) ≤ ‖d⁻¹‖*dist x y
    rw [dist_eq_norm,dist_eq_norm,←sub_div,show (x-p)-(y-p) = x-y by abel,div_eq_mul_inv,norm_mul,mul_comm]
  have hLi : LipschitzWith ‖d‖₊ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (x*d+p) (y*d+p) ≤ ‖d‖*dist x y
    rw [dist_eq_norm,dist_eq_norm,show (x*d+p)-(y*d+p) = (x-y)*d by ring,norm_mul,mul_comm]
  let V := {w : ℂ | (q w).re ∈ Ioo (0 : ℝ) 1}
  have hVo : IsOpen V := isOpen_Ioo.preimage (Complex.continuous_re.comp ((continuous_id.sub continuous_const).div_const d))
  refine ⟨_,_,e,V,?_,hL,hLi,hVo,hqpre,?_⟩
  · change (p-p)/d = 0
    rw [sub_self,zero_div]
  · intro w hw
    have hwq : (q w).re ∈ Ioo (0 : ℝ) 1 := hw
    have hquot : (w-p)/d = q w-q p := by dsimp [q];rw [←sub_div];congr 1;abel
    have heq : (e w).im = (q w).im := by
      change ((w-p)/d).im = (q w).im
      rw [hquot,Complex.sub_im,hqpim,sub_zero]
    rw [heq,←hpre]
    change q w ∈ segment ℝ (0 : ℂ) 1 ↔ (q w).im = 0
    rw [mem_complex_unit_segment_iff]
    exact ⟨And.left,fun h => ⟨h,hwq.1.le,hwq.2.le⟩⟩
/-- Same actual native straight edge, in the fixed complex-plane
coordinates, retaining its derived global affine metric chart. -/
theorem plane_segment_interior_bilipschitz_im_axis
    {a b : Schoenflies.Plane} {z : ℂ} (hab : a ≠ b)
    (hz : EremenkosConjecture.complexPlaneHomeomorph z ∈ openSegment ℝ a b) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),e z = 0 ∧
      LipschitzWith K e ∧ LipschitzWith K' e.symm ∧ IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V,w ∈ EremenkosConjecture.complexPlaneHomeomorph ⁻¹' segment ℝ a b ↔ (e w).im = 0 := by
  let H := EremenkosConjecture.complexPlaneHomeomorph
  let A := Complex.orthonormalBasisOneI.repr.toLinearMap.toAffineMap
  have hA : (A : ℂ → Schoenflies.Plane) = H := by
    change (Complex.orthonormalBasisOneI.repr : ℂ → Schoenflies.Plane) = (EremenkosConjecture.complexPlaneHomeomorph : ℂ → Schoenflies.Plane)
    rw [complexPlaneHomeomorph_eq_orthonormalBasis]
    rfl
  have hopen : H '' openSegment ℝ (H.symm a) (H.symm b) = openSegment ℝ a b := by
    simpa only [hA,H.apply_symm_apply] using image_openSegment ℝ A (H.symm a) (H.symm b)
  have hzopen : z ∈ openSegment ℝ (H.symm a) (H.symm b) := by
    have hh : z ∈ H ⁻¹' openSegment ℝ a b := hz
    rwa [←hopen,preimage_image_eq _ H.injective] at hh
  rw [complexPlaneHomeomorph_preimage_segment]
  exact complex_segment_interior_bilipschitz_im_axis (H.symm.injective.ne hab) hzopen
end MCWDClassification
