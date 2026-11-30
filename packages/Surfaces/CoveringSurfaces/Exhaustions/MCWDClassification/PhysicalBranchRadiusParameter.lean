module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- A strictly radially increasing ACTUAL branch has a continuous inverse
radius parameter on its entire closed prefix. Compactness supplies inverse
continuity; the branch itself is unchanged. -/
theorem physical_branch_radius_homeomorph
    (γ : ℝ → ℂ) (p : ℂ) {s r : ℝ} (hs : 0 < s)
    (hc : ContinuousOn γ (Icc 0 s)) (hzero : γ 0 = p)
    (hmono : StrictMonoOn (fun t => ‖γ t-p‖) (Icc 0 s))
    (hend : ‖γ s-p‖ = r) :
    ∃ e : Icc (0 : ℝ) s ≃ₜ Icc (0 : ℝ) r,
      (∀ t,(e t : ℝ) = ‖γ t-p‖) ∧
      (∀ ρ,‖γ (e.symm ρ)-p‖ = (ρ : ℝ)) ∧
      range (fun ρ : Icc (0 : ℝ) r => γ (e.symm ρ)) = γ '' Icc 0 s := by
  let R := fun t => ‖γ t-p‖
  have hR : ContinuousOn R (Icc 0 s) := (hc.sub continuousOn_const).norm
  have hR0 : R 0 = 0 := by simp only [R,hzero,sub_self,norm_zero]
  have himage : R '' Icc 0 s = Icc 0 r := by
    simpa only [hR0,show R s = r from hend] using hR.image_Icc_of_monotoneOn hs.le hmono.monotoneOn
  let q : Icc (0 : ℝ) s → Icc (0 : ℝ) r :=
    fun t => ⟨R t,by rw [←himage];exact mem_image_of_mem R t.property⟩
  have hqc : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hR).subtype_mk _
  have hqbij : Bijective q := by
    constructor
    · intro t u htu
      exact Subtype.ext (hmono.injOn t.property u.property (congrArg Subtype.val htu))
    · intro ρ
      obtain ⟨t,ht,he⟩ : (ρ : ℝ) ∈ R '' Icc 0 s := himage.symm ▸ ρ.property
      exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  let e : Icc (0 : ℝ) s ≃ₜ Icc (0 : ℝ) r :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hqbij) hqc
  refine ⟨e,(fun _ => rfl),?_,?_⟩
  · intro ρ
    exact congrArg Subtype.val (e.apply_symm_apply ρ)
  · ext z
    constructor
    · rintro ⟨ρ,rfl⟩
      exact mem_image_of_mem γ (e.symm ρ).property
    · rintro ⟨t,ht,rfl⟩
      refine ⟨e ⟨t,ht⟩,?_⟩
      simp only [e.symm_apply_apply]

/-- The inverse radius parameters simultaneously retain all actual branch
labels and their distinct physical points at EVERY positive intermediate
radius, including when limiting tangent directions coincide. -/
theorem finite_physical_branches_radius_parameters
    {ι : Type*} (γ : ι → ℝ → ℂ) (p : ℂ) (s : ι → ℝ) (r : ℝ)
    (hs : ∀ i,0 < s i)
    (hc : ∀ i,ContinuousOn (γ i) (Icc 0 (s i))) (hzero : ∀ i,γ i 0 = p)
    (hmono : ∀ i,StrictMonoOn (fun t => ‖γ i t-p‖) (Icc 0 (s i)))
    (hend : ∀ i,‖γ i (s i)-p‖ = r)
    (hpair : ∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {p}) :
    ∃ e : ∀ i,Icc (0 : ℝ) (s i) ≃ₜ Icc (0 : ℝ) r,
      (∀ i t,(e i t : ℝ) = ‖γ i t-p‖) ∧
      (∀ i ρ,‖γ i ((e i).symm ρ)-p‖ = (ρ : ℝ)) ∧
      (∀ i,range (fun ρ : Icc (0 : ℝ) r => γ i ((e i).symm ρ)) = γ i '' Icc 0 (s i)) ∧
      ∀ ρ : Icc (0 : ℝ) r,0 < (ρ : ℝ) → Injective (fun i => γ i ((e i).symm ρ)) := by
  choose e he hrange himage using (fun i => physical_branch_radius_homeomorph
    (γ i) p (hs i) (hc i) (hzero i) (hmono i) (hend i))
  refine ⟨e,he,hrange,himage,?_⟩
  intro ρ hρ i j hij
  dsimp only at hij
  by_contra hne
  have hp := hpair i j hne ⟨mem_image_of_mem (γ i) ((e i).symm ρ).property,
    by rw [hij];exact mem_image_of_mem (γ j) ((e j).symm ρ).property⟩
  have hp' : γ i ((e i).symm ρ) = p := hp
  have hn := hrange i ρ
  rw [hp',sub_self,norm_zero] at hn
  exact hρ.ne' hn.symm
end MCWDClassification
