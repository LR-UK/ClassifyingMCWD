module
public import MCWDClassification.SegmentInteriorMetricCharts
public import MCWDClassification.ArcInteriorFiniteAvoidance
@[expose] public section
noncomputable section
open Set Function Filter Metric Schoenflies
open scoped Topology NNReal
namespace MCWDClassification
/-- Retain the EXPLICIT original complex-affine formula omitted by the
older existential metric chart interface. Same construction and bounds. -/
theorem complex_open_segment_explicit_affine_axis {a b p : ℂ}
    (hab : a ≠ b) (hp : p ∈ openSegment ℝ a b) :
    ∃ (K K' : NNReal) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),(∀ w,e w = (w-p)/(b-a)) ∧ e p = 0 ∧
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
  refine ⟨_,_,e,V,(fun _ => rfl),?_,hL,hLi,hVo,hqpre,?_⟩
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

/-- Select a genuine straight germ in the SAME original polygonal arc,
away from any finite physical exceptions and true endpoints. The finite
original PreArc vertex set is excluded by the actual point selection. -/
theorem polygonal_arc_exists_explicit_affine_straight_germ_avoiding_finite
    {A E : Set ℂ} {p q : ℂ}
    (hpoly : IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A))
    (harc : IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A)
      (EremenkosConjecture.complexPlaneHomeomorph p) (EremenkosConjecture.complexPlaneHomeomorph q))
    (hE : E.Finite) :
    ∃ z ∈ A \ {p,q},z ∉ E ∧ ∃ (d : ℂ) (e : ℂ ≃ₜ ℂ) (V : Set ℂ),d ≠ 0 ∧
      (∀ w,e w = (w-z)/d) ∧ IsOpen V ∧ z ∈ V ∧
      Disjoint V (E ∪ {p,q}) ∧ (∀ w ∈ V,w ∈ A ↔ (e w).im = 0) := by
  classical
  let H := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨m,B,hB,_h0,_h1⟩ := exists_preArc_of_isArcBetween harc hpoly
  let Q := H.symm '' (B.vertex '' Iic (m+1))
  have hQ : Q.Finite := (finite_Iic (m+1)).image B.vertex |>.image H.symm
  obtain ⟨z,hz,hzbad⟩ := complex_arc_exists_interior_avoiding_finite H harc (hE.union hQ)
  have hzE : z ∉ E := fun h => hzbad (Or.inl h)
  have hzQ : z ∉ Q := fun h => hzbad (Or.inr h)
  have hzB : H z ∈ B.carrier := hB.symm ▸ mem_image_of_mem H hz.1
  have hpv : H z ∉ B.vertex '' Iic (m+1) := by
    rintro ⟨i,hi,hiz⟩
    exact hzQ ⟨B.vertex i,⟨i,hi,rfl⟩,by rw [hiz,H.symm_apply_apply]⟩
  obtain ⟨i,_hi,hzedge,hgEdge⟩ := preArc_nonvertex_locally_one_edge B hzB hpv
  let a := H.symm (B.vertex i)
  let b := H.symm (B.vertex (i+1))
  have hab : a ≠ b := H.symm.injective.ne (B.vertex_ne (i := i))
  let L := Complex.orthonormalBasisOneI.repr.toLinearMap.toAffineMap
  have hL : (L : ℂ → Schoenflies.Plane) = H := by
    change (Complex.orthonormalBasisOneI.repr : ℂ → Schoenflies.Plane) = (EremenkosConjecture.complexPlaneHomeomorph : ℂ → Schoenflies.Plane)
    rw [complexPlaneHomeomorph_eq_orthonormalBasis]
    rfl
  have hopen : H '' openSegment ℝ a b = openSegment ℝ (B.vertex i) (B.vertex (i+1)) := by
    simpa only [hL,a,b,H.apply_symm_apply] using image_openSegment ℝ L a b
  have hzopen : z ∈ openSegment ℝ a b := by
    have hh : z ∈ H ⁻¹' openSegment ℝ (B.vertex i) (B.vertex (i+1)) := hzedge
    rwa [←hopen,preimage_image_eq _ H.injective] at hh
  obtain ⟨_K,_K',e,V,he,_,_hLip,_hLipi,hV,hzV,haxis⟩ :=
    complex_open_segment_explicit_affine_axis hab hzopen
  have hg : ∀ᶠ w in 𝓝 z,w ∈ A ↔ w ∈ segment ℝ a b := by
    filter_upwards [H.continuous.continuousAt.eventually hgEdge] with w hw
    rw [←H.injective.mem_set_image,hB.symm]
    rw [←complexPlaneHomeomorph_preimage_segment]
    exact hw
  obtain ⟨O,hO,hOo,hzO⟩ := _root_.mem_nhds_iff.mp hg
  let Bad := E ∪ ({p,q} : Set ℂ)
  have hBad : IsClosed Bad := (hE.union ((finite_singleton q).insert p)).isClosed
  have hzBad : z ∉ Bad := by rintro (h|h);exact hzE h;exact hz.2 h
  refine ⟨z,hz,hzE,b-a,e,V ∩ O ∩ Badᶜ,sub_ne_zero.mpr hab.symm,he,
    (hV.inter hOo).inter hBad.isOpen_compl,⟨⟨hzV,hzO⟩,hzBad⟩,?_,?_⟩
  · exact disjoint_left.mpr (fun _ hw hbad => hw.2 hbad)
  · intro w hw
    exact (hO hw.1.2).trans (haxis w hw.1.1)
end MCWDClassification
