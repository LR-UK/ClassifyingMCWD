module
public import MCWDClassification.BlaschkeModelRealisedComponents

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The source domain and its actual realised Fatou component have the
prescribed global coordinate and translation as their homeomorphism. -/
def chart (R : BlaschkeModelRealisation D) (n : ℕ) : D.domain n ≃ₜ R.domain n :=
  ((modelTranslation n).isEmbedding.homeomorphImage (D.domain n)).trans
    (R.coordinate.isEmbedding.homeomorphImage (D.translatedDomain n))

@[simp] theorem chart_apply (R : BlaschkeModelRealisation D) (n : ℕ) (z : D.domain n) :
    (R.chart n z : ℂ) = R.coordinate (modelTranslation n z) := rfl

/-- The actual one-step map, transported through the same realised charts. -/
def domainMap (R : BlaschkeModelRealisation D) (n : ℕ) : R.domain n → R.domain (n + 1) :=
  R.chart (n + 1) ∘ D.domainMap n ∘ (R.chart n).symm

@[simp] theorem domainMap_val (R : BlaschkeModelRealisation D) (n : ℕ) (x : R.domain n) :
    (R.domainMap n x : ℂ) = R.map.representative x := by
  let z := (R.chart n).symm x
  have hx : R.coordinate (modelTranslation n z) = (x : ℂ) := by
    simpa only [chart_apply] using congrArg Subtype.val ((R.chart n).apply_symm_apply x)
  change R.coordinate (modelTranslation (n + 1) (modelBlaschkeEval (D.parameter n) z)) = _
  rw [← hx]
  have H := R.conjugacy n (modelTranslation n z) ⟨z, subset_closure z.property, rfl⟩
  rw [D.translatedBlaschke_apply_translation] at H
  exact H.symm

/-- Every realised one-step restriction is an unbranched covering of the
actual wandering Fatou components. -/
theorem isCoveringMap_domainMap (R : BlaschkeModelRealisation D) (n : ℕ) :
    IsCoveringMap (R.domainMap n) := by
  exact ((D.isCoveringMap_domainMap n).comp_homeomorph (R.chart n).symm).homeomorph_comp
    (R.chart (n + 1))

/-- The exact degree survives the same coordinate conjugacy. -/
theorem domainMap_fibre_ncard (R : BlaschkeModelRealisation D) (n : ℕ)
    (y : R.domain (n + 1)) : (R.domainMap n ⁻¹' {y}).ncard = 2 := by
  have heq : R.domainMap n ⁻¹' {y} = R.chart n ''
      (D.domainMap n ⁻¹' {(R.chart (n + 1)).symm y}) := by
    ext x
    constructor
    · intro hx
      refine ⟨(R.chart n).symm x, ?_, (R.chart n).apply_symm_apply x⟩
      change D.domainMap n ((R.chart n).symm x) = (R.chart (n + 1)).symm y
      apply (R.chart (n + 1)).injective
      rw [(R.chart (n + 1)).apply_symm_apply]
      exact hx
    · rintro ⟨w, hw, rfl⟩
      change D.domainMap n w = (R.chart (n + 1)).symm y at hw
      change R.chart (n + 1) (D.domainMap n ((R.chart n).symm (R.chart n w))) = y
      rw [(R.chart n).symm_apply_apply, hw, (R.chart (n + 1)).apply_symm_apply]
  rw [heq, ncard_image_of_injective _ (R.chart n).injective]
  exact D.domainMap_fibre_ncard n ((R.chart (n + 1)).symm y)

/-- No realised one-step covering is injective: every target point has two
preimages. This does not yet assert the global eventual-distance conclusion. -/
theorem not_injective_domainMap (R : BlaschkeModelRealisation D) (n : ℕ) :
    ¬ Injective (R.domainMap n) := by
  intro hi
  let y : R.domain (n + 1) := ⟨R.basePoint (n + 1), R.basePoint_mem_domain (n + 1)⟩
  have hsub : (R.domainMap n ⁻¹' {y}).Subsingleton := by
    intro a ha b hb
    change R.domainMap n a = y at ha
    change R.domainMap n b = y at hb
    exact hi (ha.trans hb.symm)
  have hle : (R.domainMap n ⁻¹' {y}).ncard ≤ 1 := (ncard_le_one hsub.finite).mpr hsub

  rw [R.domainMap_fibre_ncard n y] at hle
  norm_num at hle

end MCWDClassification.BlaschkeModelRealisation
