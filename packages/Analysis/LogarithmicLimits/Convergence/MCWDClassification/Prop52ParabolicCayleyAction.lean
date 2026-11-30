module
public import MCWDClassification.Prop52TwoEndpointStripAction

@[expose] public section
open Set Function Filter Topology Metric AreaDeficit.Surfaces
open scoped Topology Manifold ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification

/-- The established Cayley formula is injective away from its pole,
including the boundary points needed for parabolic finite stages. -/
theorem prop52_boundaryCayley_injective_away_from_pole
    (a : Circle) (z w : ℂ) (hz : z ≠ (a : ℂ)) (hw : w ≠ (a : ℂ))
    (heq : boundaryCayley a z = boundaryCayley a w) : z = w := by
  have ha : (a : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hdz : 1 - (a : ℂ)⁻¹ * z ≠ 0 := fun h => hz ((boundaryCayley_denominator_eq_zero_iff a z).mp h)
  have hdw : 1 - (a : ℂ)⁻¹ * w ≠ 0 := fun h => hw ((boundaryCayley_denominator_eq_zero_iff a w).mp h)
  unfold boundaryCayley RiemannDynamics.cayleyToHalfPlane at heq
  have h := (div_eq_div_iff hdz hdw).mp heq
  have hmul : (2 * Complex.I * (a : ℂ)⁻¹) * (z - w) = 0 := by linear_combination h
  have hcoef : 2 * Complex.I * (a : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (inv_ne_zero ha)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)

/-- The Cayley affine action extends to every boundary point distinct
from its fixed pole, using the already established closed-disc action. -/
theorem prop52_boundaryCayley_affine_at_boundary
    (e : DiscAut) (a : Circle) (b : ClosedDisc)
    (ha : discAutClosedMap e ⟨a, by simp⟩ = (a : ℂ))
    (hb : (b : ℂ) ≠ (a : ℂ)) (s t : ℝ)
    (haff : ∀ z : unitDisc, boundaryCayley a (e.val z : ℂ) =
      (s : ℂ) * boundaryCayley a z + (t : ℂ)) :
    boundaryCayley a (discAutClosedMap e b) =
      (s : ℂ) * boundaryCayley a (b : ℂ) + (t : ℂ) := by
  have himg : discAutClosedMap e b ≠ (a : ℂ) := by
    intro h
    have heq : discAutClosedHomeomorph e b = discAutClosedHomeomorph e ⟨a, by simp⟩ :=
      Subtype.ext (h.trans ha.symm)
    exact hb (congrArg (fun v : ClosedDisc => (v : ℂ)) ((discAutClosedHomeomorph e).injective heq))
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_discIntoClosedDisc b)
  choose z hz using hv
  have hzc : Tendsto (fun n => discIntoClosedDisc (z n)) atTop (𝓝 b) := by simpa only [hz] using ht
  have hzC : Tendsto (fun n => (z n : ℂ)) atTop (𝓝 (b : ℂ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hzc
  have heC : Tendsto (fun n => (e.val (z n) : ℂ)) atTop (𝓝 (discAutClosedMap e b)) := by
    have h := (discAutClosedMap e).continuous.continuousAt.tendsto.comp hzc
    change Tendsto (fun n => discAutClosedMap e (discIntoClosedDisc (z n))) atTop (𝓝 (discAutClosedMap e b)) at h
    exact h.congr' (Eventually.of_forall (fun n => discAutClosedMap_agrees e (z n)))
  have hleft := (prop52_boundaryCayley_continuousAt_of_ne a (discAutClosedMap e b) himg).tendsto.comp heC
  have hright : Tendsto (fun n => (s : ℂ) * boundaryCayley a (z n) + (t : ℂ)) atTop
      (𝓝 ((s : ℂ) * boundaryCayley a (b : ℂ) + (t : ℂ))) :=
    (tendsto_const_nhds.mul ((prop52_boundaryCayley_continuousAt_of_ne a b hb).tendsto.comp hzC)).add tendsto_const_nhds
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall (fun n => (haff (z n)).symm)))

/-- Every real half-plane boundary value has a circle preimage distinct
from the Cayley pole; this is the existing inverse rational formula. -/
theorem prop52_boundaryCayley_real_preimage (a : Circle) (r : ℝ) :
    ∃ b : Circle, b ≠ a ∧ boundaryCayley a (b : ℂ) = (r : ℂ) := by
  have ha : (a : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hd : (r : ℂ) + Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  let w : ℂ := (a : ℂ) * ((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)
  have hnorm : ‖(r : ℂ) - Complex.I‖ = ‖(r : ℂ) + Complex.I‖ := by
    rw [show (r : ℂ) - Complex.I = conj ((r : ℂ) + Complex.I) by simp [sub_eq_add_neg]]
    exact Complex.norm_conj _
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, norm_mul, Circle.norm_coe, one_mul, hnorm,
      div_self (norm_ne_zero_iff.mpr hd)]
  let b : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hba : b ≠ a := by
    intro h
    have he : (a : ℂ) * (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)) = (a : ℂ) * 1 := by
      have hv := congrArg (fun q : Circle => (q : ℂ)) h
      simpa only [b, w, mul_div_assoc, mul_one] using hv
    have hfrac := mul_left_cancel₀ ha he
    have hline := (div_eq_iff hd).mp hfrac
    have hi := congrArg Complex.im hline
    norm_num at hi
  refine ⟨b, hba, ?_⟩
  change Complex.I * (1 + (a : ℂ)⁻¹ * w) / (1 - (a : ℂ)⁻¹ * w) = (r : ℂ)
  dsimp [w]
  field_simp [ha, hd]
  ring

/-- A disc automorphism with exactly one boundary fixed point has unit
Cayley affine slope, hence the actual half-plane coordinate acts by real
translation. This covers the parabolic finite stages of Proposition5.2. -/
theorem prop52_singleton_boundary_fixed_cayley_translation
    (e : DiscAut) (a : Circle)
    (hfixed : discBoundaryFixedPoints e = {(⟨a, by simp⟩ : ClosedDisc)}) :
    ∃ t : ℝ, ∀ z : unitDisc,
      boundaryCayley a (e.val z : ℂ) = boundaryCayley a z + (t : ℂ) := by
  have hfa : (⟨a, by simp⟩ : ClosedDisc) ∈ discBoundaryFixedPoints e := by rw [hfixed]; exact mem_singleton _
  have ha : discAutClosedMap e ⟨a, by simp⟩ = (a : ℂ) := congrArg (fun v : ClosedDisc => (v : ℂ)) hfa.2
  obtain ⟨s, t, hs, haff⟩ := discAut_boundaryCayley_real_affine e a ha
  by_cases hs1 : s = 1
  · exact ⟨t, fun z => by simpa only [hs1, Complex.ofReal_one, one_mul] using haff z⟩
  · let r : ℝ := t / (1 - s)
    have hden : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hcentre : s * r + t = r := by dsimp [r]; field_simp [hden]; ring
    obtain ⟨b, hba, hbr⟩ := prop52_boundaryCayley_real_preimage a r
    let bD : ClosedDisc := ⟨b, by simp⟩
    have hb : (bD : ℂ) ≠ (a : ℂ) := fun h => hba (Subtype.ext h)
    have hbd := prop52_boundaryCayley_affine_at_boundary e a bD ha hb s t haff
    have himg : discAutClosedMap e bD ≠ (a : ℂ) := by
      intro h
      have heq : discAutClosedHomeomorph e bD = discAutClosedHomeomorph e ⟨a, by simp⟩ :=
        Subtype.ext (h.trans ha.symm)
      exact hb (congrArg (fun v : ClosedDisc => (v : ℂ)) ((discAutClosedHomeomorph e).injective heq))
    have hcentreC : (s : ℂ) * (r : ℂ) + (t : ℂ) = (r : ℂ) := by exact_mod_cast hcentre
    have heq : boundaryCayley a (discAutClosedMap e bD) = boundaryCayley a (b : ℂ) := by
      rw [hbd, hbr, hcentreC]
    have heb : discAutClosedMap e bD = (b : ℂ) :=
      prop52_boundaryCayley_injective_away_from_pole a _ _ himg hb heq
    have hbf : bD ∈ discBoundaryFixedPoints e := ⟨Circle.norm_coe b, Subtype.ext heb⟩
    rw [hfixed] at hbf
    exact False.elim (hba (Subtype.ext (congrArg (fun v : ClosedDisc => (v : ℂ)) (mem_singleton_iff.mp hbf))))

end MCWDClassification
