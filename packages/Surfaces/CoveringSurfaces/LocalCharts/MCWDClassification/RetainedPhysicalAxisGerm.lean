module
public import MCWDClassification.AnalyticAxisParallelBanks
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- An open physical subdivision edge and its RETAINED inverse-axis
parameter derive the whole carrier's axis germ at each interior point.
The ambient chart is unchanged; no common-axis/physical-germ equality is
supplied as an extra hypothesis. -/
theorem retained_physical_open_edge_axis_germ
    (S : Set ℂ) (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0)
    (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∀ᶠ w in 𝓝 (γ t₀ : ℂ),w ∈ S ↔ (e w).re = 0 := by
  let y : ℂ := γ t₀
  have ht₀c := Ioo_subset_Icc_self ht₀
  have hye : y ∈ e.source := by
    rw [show y = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ ht₀c]
    exact e.map_target (htarget t₀ ht₀c)
  have hey : e y = (((d*t₀ : ℝ) : ℂ)*Complex.I) := by
    rw [show y = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ ht₀c,e.right_inv (htarget t₀ ht₀c)]
  obtain ⟨U,hUo,hUeq⟩ := isOpen_induced_iff.mp hopen
  have hyU : y ∈ U := by
    have hh : γ t₀ ∈ γ '' Ioo a b := mem_image_of_mem γ ht₀
    rw [←hUeq] at hh
    exact hh
  have hc : ContinuousAt (fun w : ℂ => (e w).im/d) y :=
    (Complex.continuous_im.continuousAt.comp (e.continuousOn.continuousAt (e.open_source.mem_nhds hye))).div_const d
  have htime : ∀ᶠ w in 𝓝 y,(e w).im/d ∈ Ioo a b := by
    apply hc.eventually
    apply isOpen_Ioo.mem_nhds
    simpa only [hey,Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
      Complex.I_re,mul_one,mul_zero,zero_add,add_zero,mul_div_cancel_left₀ _ hd] using ht₀
  filter_upwards [e.open_source.mem_nhds hye,hUo.mem_nhds hyU,htime] with w hwe hwU hwt
  constructor
  · intro hwS
    have hh : (⟨w,hwS⟩ : S) ∈ γ '' Ioo a b := by
      rw [←hUeq]
      exact hwU
    obtain ⟨t,ht,hγ⟩ := hh
    have hwγ : w = (γ t : ℂ) := (congrArg Subtype.val hγ).symm
    rw [hwγ,hparam t (Ioo_subset_Icc_self ht),e.right_inv (htarget t (Ioo_subset_Icc_self ht))]
    simp
  · intro hz
    let t := (e w).im/d
    have hcoord : e w = (((d*t : ℝ) : ℂ)*Complex.I) := by
      apply Complex.ext
      · simpa only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,
          Complex.I_im,mul_zero,zero_mul,sub_self] using hz
      · simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
          Complex.I_re,mul_one,mul_zero,add_zero,t]
        exact (mul_div_cancel₀ (e w).im hd).symm
    have heq : w = (γ t : ℂ) := by
      rw [hparam t (Ioo_subset_Icc_self hwt),←hcoord,e.left_inv hwe]
    exact heq ▸ (γ t).property
/-- The SAME retained physical axis can be centered by a purely
imaginary translation and restricted to its derived whole-carrier germ.
Its real coordinate is unchanged everywhere, so original signed banks
keep their literal negative/positive labels. -/
theorem exists_retained_physical_centered_axis_chart
    (S : Set ℂ) (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∃ c : OpenPartialHomeomorph ℂ ℂ,
      (γ t₀ : ℂ) ∈ c.source ∧ c (γ t₀) = 0 ∧
      c.source ⊆ e.source ∧ (∀ w : ℂ,(c w).re = (e w).re) ∧
      ∀ w ∈ c.source,w ∈ S ↔ (c w).re = 0 := by
  let y : ℂ := γ t₀
  have ht₀c := Ioo_subset_Icc_self ht₀
  have hye : y ∈ e.source := by
    rw [show y = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ ht₀c]
    exact e.map_target (htarget t₀ ht₀c)
  have hey : e y = (((d*t₀ : ℝ) : ℂ)*Complex.I) := by
    rw [show y = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ ht₀c,e.right_inv (htarget t₀ ht₀c)]
  have heyre : (e y).re = 0 := by rw [hey];simp
  obtain ⟨U,hUsub,hUo,hyU⟩ := mem_nhds_iff.mp
    (retained_physical_open_edge_axis_germ S γ e d a b hd hopen htarget hparam ht₀)
  let e' := e.trans (Homeomorph.addRight (-e y)).toOpenPartialHomeomorph
  let c := e'.restr U
  have hcs : c.source = e'.source ∩ U := e'.restr_source' U hUo
  have hformula (w : ℂ) : c w = e w-e y := by rfl
  have hre (w : ℂ) : (c w).re = (e w).re := by rw [hformula,Complex.sub_re,heyre,sub_zero]
  refine ⟨c,?_,?_,?_,hre,?_⟩
  · rw [hcs]
    exact ⟨⟨hye,mem_univ _⟩,hyU⟩
  · rw [hformula]
    exact sub_self _
  · intro w hw
    exact (hcs ▸ hw).1.1
  · intro w hw
    rw [hre]
    exact hUsub ((hcs ▸ hw).2)
end MCWDClassification
