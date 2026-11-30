module
public import MCWDClassification.BlaschkeModelRealisedCoverings
public import MCWDClassification.MeromorphicWanderingBehaviour
public import MCWDClassification.SurfaceSchwarzEquality

@[expose] public section
open Set Metric Function Filter
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- Every choice of original point selects the same actual forward Fatou
components. Only membership proofs change in the wandering-system interface. -/
theorem forwardComponent_eq_domain (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) :
    (R.map.forwardComponent z n : Set ℂ) = R.domain n := by
  have h := R.iterate_mem_domain 0 n hz
  rw [Nat.zero_add, R.domain_eq_fatouComponent n] at h
  change R.map.fatouComponent ((R.map.representative^[n]) z) = _
  rw [R.domain_eq_fatouComponent n]
  exact (connectedComponentIn_eq h).symm

/-- Identity on plane values, between the retained realised component and
the component type selected by an arbitrary original point. -/
def forwardComponentHomeomorph (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) : R.domain n ≃ₜ R.map.forwardComponent z n :=
  Homeomorph.setCongr (R.forwardComponent_eq_domain hz n).symm

theorem forwardComponentMap_eq (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) :
    R.map.forwardComponentMap (R.isWanderingDomain_domain 0).nonconstant
      (R.domain_subset_fatouSet 0 hz) n =
      R.forwardComponentHomeomorph hz (n + 1) ∘ R.domainMap n ∘
        (R.forwardComponentHomeomorph hz n).symm := by
  funext x
  apply Subtype.ext
  change R.map.representative x =
    (R.domainMap n ((R.forwardComponentHomeomorph hz n).symm x) : ℂ)
  rw [R.domainMap_val]
  rfl

theorem forwardComponentMap_covering (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) :
    IsCoveringMap (R.map.forwardComponentMap (R.isWanderingDomain_domain 0).nonconstant
      (R.domain_subset_fatouSet 0 hz) n) := by
  rw [R.forwardComponentMap_eq hz n]
  exact ((R.isCoveringMap_domainMap n).comp_homeomorph
    (R.forwardComponentHomeomorph hz n).symm).homeomorph_comp
      (R.forwardComponentHomeomorph hz (n + 1))

theorem domainMap_surjective (R : BlaschkeModelRealisation D) (n : ℕ) :
    Surjective (R.domainMap n) := by
  intro y
  have hc := R.domainMap_fibre_ncard n y
  have hne : (R.domainMap n ⁻¹' {y}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, ncard_empty] at hc
    norm_num at hc
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, hx⟩

theorem forwardComponentMap_surjective (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) :
    Surjective (R.map.forwardComponentMap (R.isWanderingDomain_domain 0).nonconstant
      (R.domain_subset_fatouSet 0 hz) n) := by
  rw [R.forwardComponentMap_eq hz n]
  exact (R.forwardComponentHomeomorph hz (n + 1)).surjective.comp
    ((R.domainMap_surjective n).comp (R.forwardComponentHomeomorph hz n).symm.surjective)

theorem forwardComponentMap_not_injective (R : BlaschkeModelRealisation D) {z : ℂ}
    (hz : z ∈ R.domain 0) (n : ℕ) :
    ¬ Injective (R.map.forwardComponentMap (R.isWanderingDomain_domain 0).nonconstant
      (R.domain_subset_fatouSet 0 hz) n) := by
  intro hi
  apply R.not_injective_domainMap n
  intro x y hxy
  apply (R.forwardComponentHomeomorph hz n).injective
  apply hi
  rw [R.forwardComponentMap_eq hz n]
  simp only [comp_apply, Homeomorph.symm_apply_apply, hxy]

/-- Unit distortion is asserted on the actual meromorphic wandering model,
including its chosen auxiliary point, rather than on an unrelated adapter. -/
theorem wanderingModel_distortion_eq_one (R : BlaschkeModelRealisation D) (n : ℕ)
    (x : (R.map.wanderingModel (R.isWanderingDomain_domain 0)).U 0) :
    (R.map.wanderingModel (R.isWanderingDomain_domain 0)).distortion n x = 1 := by
  let F := R.map.wanderingModel (R.isWanderingDomain_domain 0)
  have hc : IsCoveringMap (F.map n) :=
    R.forwardComponentMap_covering (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n
  exact hyperbolicDistortion_eq_one_of_covering (F.discCover n) (F.discCover (n + 1))
    (F.holomorphic n) hc (F.orbit x n)

theorem wanderingInfinitesimallyEventuallyIsometric (R : BlaschkeModelRealisation D) :
    R.map.WanderingInfinitesimallyEventuallyIsometric (R.isWanderingDomain_domain 0) := by
  apply (R.map.wanderingInfinitesimallyEventuallyIsometric_iff (R.isWanderingDomain_domain 0)).mpr
  exact ⟨0, fun n _ x => R.wanderingModel_distortion_eq_one n x⟩

end MCWDClassification.BlaschkeModelRealisation
