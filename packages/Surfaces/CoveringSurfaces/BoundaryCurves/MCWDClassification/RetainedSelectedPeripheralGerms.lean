module
public import MCWDClassification.RetainedPhysicalAxisGerm
public import MCWDClassification.RegularOpenAxisSide
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification

/-- A genuinely selected open physical edge has the OWN boundary's axis
germ in its ORIGINAL retained chart. Relative openness of the physical
edge excludes all other carrier pieces; no frontier-germ equality is an
input. The ambient frontier support is the established layer support. -/
theorem retained_selected_boundary_axis_germ
    {S W : Set ℂ} (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hsupport : frontier W ⊆ S)
    (hselected : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier W)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    ∀ᶠ w in 𝓝 (γ t₀ : ℂ),w ∈ frontier W ↔ (e w).re = 0 := by
  obtain ⟨N,hN,hNeq⟩ := isOpen_induced_iff.mp hopen
  have hpN : (γ t₀ : ℂ) ∈ N := by
    have hh : γ t₀ ∈ γ '' Ioo a b := mem_image_of_mem γ ht₀
    rwa [← hNeq] at hh
  filter_upwards [hN.mem_nhds hpN,
    retained_physical_open_edge_axis_germ S γ e d a b hd hopen htarget hparam ht₀] with w hwN haxis
  constructor
  · exact fun hw => haxis.mp (hsupport hw)
  · intro hw
    have hwS := haxis.mpr hw
    have hwi : (⟨w,hwS⟩ : S) ∈ γ '' Ioo a b := by
      rw [← hNeq]
      exact hwN
    obtain ⟨t,ht,hγ⟩ := hwi
    have hh := hselected t ht
    rwa [show (γ t : ℂ) = w from congrArg Subtype.val hγ] at hh

/-- A selected ORIGINAL peripheral edge occupies exactly one signed side
in its SAME retained coordinates. The exterior condition is derived from
W subset Omega and the target's proved regular openness; the layer itself
need not be regular open and interior slit banks remain unrestricted. -/
theorem retained_selected_peripheral_one_sided_germ
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω)
    (γ : ℝ → S) (e : OpenPartialHomeomorph ℂ ℂ)
    (d a b : ℝ) (hd : d ≠ 0) (hopen : IsOpen (γ '' Ioo a b))
    (htarget : ∀ t ∈ Icc a b,(((d*t : ℝ) : ℂ)*Complex.I) ∈ e.target)
    (hparam : ∀ t ∈ Icc a b,(γ t : ℂ) = e.symm (((d*t : ℝ) : ℂ)*Complex.I))
    (hsupport : frontier W ⊆ S)
    (hselected : ∀ t ∈ Ioo a b,(γ t : ℂ) ∈ frontier W)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hper : (γ t₀ : ℂ) ∈ frontier Ω) :
    ∃ N : Set ℂ,IsOpen N ∧ (γ t₀ : ℂ) ∈ N ∧ N ⊆ e.source ∧
      ((∀ w ∈ N,w ∈ W ↔ (e w).re < 0) ∨
       (∀ w ∈ N,w ∈ W ↔ 0 < (e w).re)) := by
  let p : ℂ := γ t₀
  have hpt : p ∈ e.source := by
    rw [show p = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ (Ioo_subset_Icc_self ht₀)]
    exact e.map_target (htarget t₀ (Ioo_subset_Icc_self ht₀))
  have hpre : (e p).re = 0 := by
    rw [show p = e.symm (((d*t₀ : ℝ) : ℂ)*Complex.I) from hparam t₀ (Ioo_subset_Icc_self ht₀),
      e.right_inv (htarget t₀ (Ioo_subset_Icc_self ht₀))]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,
      mul_zero,zero_mul,sub_self]
  obtain ⟨O,hOsub,hO,hpO⟩ := mem_nhds_iff.mp
    (retained_selected_boundary_axis_germ γ e d a b hd hopen htarget hparam hsupport hselected ht₀)
  let c := e.restr O
  have hpc : p ∈ c.source := by
    rw [e.restr_source' O hO]
    exact ⟨hpt,hpO⟩
  have hfront : ∀ w ∈ c.source,w ∈ frontier W ↔ (c w).re = 0 := by
    intro w hw
    change w ∈ (e.restr O).source at hw
    rw [e.restr_source' O hO] at hw
    exact hOsub hw.2
  have hext : p ∉ interior (closure W) := by
    intro hp
    have hpΩ : p ∈ Ω := hΩreg ▸ interior_mono (closure_mono hWΩ) hp
    exact (hΩ.frontier_eq ▸ hper).2 hpΩ
  obtain ⟨N,hN,hpN,hNc,hside⟩ := exists_one_sided_neighbourhood_of_frontier_axis hW c p hpc hpre hfront hext
  refine ⟨N,hN,hpN,?_,hside⟩
  intro w hw
  have hh := hNc hw
  change w ∈ (e.restr O).source at hh
  rw [e.restr_source' O hO] at hh
  exact hh.1
end MCWDClassification
