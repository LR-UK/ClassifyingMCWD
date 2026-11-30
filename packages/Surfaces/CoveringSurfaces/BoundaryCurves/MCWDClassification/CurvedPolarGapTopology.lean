module
public import MCWDClassification.OpenProductConnectedSections
public import MCWDClassification.ContinuousCircleCyclicOrder
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The actual polar gap between two moving directions; the direction
vectors may approach the same limiting tangent at radius zero. -/
def curvedPolarGap (r : ℝ) (u w : Ioo (0 : ℝ) r → Plane) : Set Plane :=
  {z | ∃ ρ : Ioo (0 : ℝ) r,‖z‖ = (ρ : ℝ) ∧ z ∈ Plane.arcCCW (u ρ) (w ρ)}

/-- Continuous distinct actual boundary directions give a connected curved
polar gap. The proof uses the existing connected open cones as the fibres
of an open product, then radially normalizes them onto the actual circles. -/
theorem isConnected_curvedPolarGap {r : ℝ} (hr : 0 < r)
    (u w : Ioo (0 : ℝ) r → Plane) (hu : Continuous u) (hw : Continuous w)
    (hdu : ∀ ρ,Plane.IsDirection (u ρ)) (hdw : ∀ ρ,Plane.IsDirection (w ρ))
    (hne : ∀ ρ,u ρ ≠ w ρ) : IsConnected (curvedPolarGap r u w) := by
  let X := Ioo (0 : ℝ) r
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp (isConnected_Ioo hr)
  let T : Set (X × Plane) := {q | q.2 ∈ Plane.arcCCW (u q.1) (w q.1) ∧ q.2 ∈ ball 0 1}
  have hTo : IsOpen T := (isOpen_moving_arcCCW
    (fun q : X × Plane => u q.1) Prod.snd (fun q => w q.1)
    (hu.comp continuous_fst) continuous_snd (hw.comp continuous_fst)).inter
    (isOpen_ball.preimage continuous_snd)
  have hTc : IsConnected T := isConnected_open_product_of_connected_sections hTo
    (fun ρ => Plane.isConnected_arcCCW_ball_of_ne (hdu ρ) (hdw ρ) (hne ρ) (by norm_num))
  have hTne (q : X × Plane) (hq : q ∈ T) : q.2 ≠ 0 := by
    intro heq
    have hh := hq.1
    rw [heq] at hh
    simp [Plane.arcCCW,Plane.det] at hh
  let f : X × Plane → Plane := fun q => (q.1 : ℝ) • Plane.dir q.2
  have hfc : ContinuousOn f T :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.smul
      ((continuous_snd.continuousOn.norm.inv₀ (fun q hq => norm_ne_zero_iff.mpr (hTne q hq))).smul
        continuous_snd.continuousOn)
  have himage : f '' T = curvedPolarGap r u w := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      refine ⟨q.1,?_,?_⟩
      · change ‖(q.1 : ℝ) • Plane.dir q.2‖ = (q.1 : ℝ)
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos q.1.property.1,
          (Plane.isDirection_dir (hTne q hq)).norm,mul_one]
      · exact (Plane.smul_mem_arcCCW q.1.property.1).mpr
          ((Plane.dir_mem_arcCCW_iff (hTne q hq)).mpr hq.1)
    · rintro ⟨ρ,hρ,hz⟩
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hρ.symm ▸ ρ.property.1)
      let v : Plane := (1/2 : ℝ) • Plane.dir z
      have hvn : ‖v‖ = 1/2 := by
        simp only [v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2),
          (Plane.isDirection_dir hz0).norm,mul_one]
      have hvd : Plane.dir v = Plane.dir z := by
        change ‖v‖⁻¹ • v = Plane.dir z
        rw [hvn]
        change (1/2 : ℝ)⁻¹ • ((1/2 : ℝ) • Plane.dir z) = Plane.dir z
        rw [smul_smul]
        norm_num
      refine ⟨(ρ,v),⟨?_,?_⟩,?_⟩
      · exact (Plane.smul_mem_arcCCW (by norm_num : (0 : ℝ) < 1/2)).mpr
          ((Plane.dir_mem_arcCCW_iff hz0).mpr hz)
      · simp only [mem_ball,dist_zero_right,hvn]
        norm_num
      · change (ρ : ℝ) • Plane.dir v = z
        rw [hvd,Plane.dir,hρ,smul_smul,mul_inv_cancel₀ ρ.property.1.ne',one_smul]
  rw [←himage]
  exact hTc.image f hfc

/-- The curved polar gap is actually open in the plane, as opposed to just
an open subset of an auxiliary parameter space. -/
theorem isOpen_curvedPolarGap {r : ℝ}
    (u w : Ioo (0 : ℝ) r → Plane) (hu : Continuous u) (hw : Continuous w) :
    IsOpen (curvedPolarGap r u w) := by
  let D : Set Plane := {z | ‖z‖ ∈ Ioo (0 : ℝ) r}
  have hDo : IsOpen D := isOpen_Ioo.preimage continuous_norm
  let ρ : D → Ioo (0 : ℝ) r := fun z => ⟨‖z.val‖,z.property⟩
  have hρ : Continuous ρ := (continuous_norm.comp continuous_subtype_val).subtype_mk _
  let A : Set D := {z | z.val ∈ Plane.arcCCW (u (ρ z)) (w (ρ z))}
  have hAo : IsOpen A := isOpen_moving_arcCCW (u ∘ ρ) Subtype.val (w ∘ ρ)
    (hu.comp hρ) continuous_subtype_val (hw.comp hρ)
  have himage : (Subtype.val : D → Plane) '' A = curvedPolarGap r u w := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨ρ x,rfl,hx⟩
    · rintro ⟨t,ht,hz⟩
      have hzD : z ∈ D := by
        change ‖z‖ ∈ Ioo (0 : ℝ) r
        rw [ht]
        exact t.property
      refine ⟨⟨z,hzD⟩,?_,rfl⟩
      have heq : ρ ⟨z,hzD⟩ = t := Subtype.ext ht
      change z ∈ Plane.arcCCW (u (ρ ⟨z,hzD⟩)) (w (ρ ⟨z,hzD⟩))
      rwa [heq]
  rw [←himage]
  exact hDo.isOpenEmbedding_subtypeVal.isOpenMap A hAo
end MCWDClassification
