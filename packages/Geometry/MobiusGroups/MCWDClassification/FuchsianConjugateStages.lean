module
public import MCWDClassification.ConjugateStageImages
public import MCWDClassification.FuchsianRepresentationImages

@[expose] public section
noncomputable section
namespace MCWDClassification

/-- A torsion-free subgroup containing a nonidentity element is infinite. -/
theorem torsionFreeSubgroup_infinite_of_mem {G : Type*} [Group G]
    (K : Subgroup G) (hK : IsTorsionFreeSubgroup K)
    (x : G) (hx : x ∈ K) (hne : x ≠ 1) : Infinite K := by
  rcases finite_or_infinite K with hfin | hinf
  · let : Finite K := hfin
    let e : K := ⟨x, hx⟩
    have he : e ≠ 1 := fun h => hne (congrArg (fun a : K => a.val) h)
    exact False.elim (hK e he (isOfFinOrder_of_finite e))
  · exact hinf

/-- The finite-stage image groups in the small-element proof are discrete,
torsion-free, finitely generated and infinite in the present Fuchsian setting. -/
theorem fuchsian_conjugateStage_image_properties
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (ρ : A →* DiscAut) (hρ : ρ.range ≤ H.toSubgroup) (hw : ρ w ≠ 1) (n : ℕ) :
    let K := (Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ
    DiscreteTopology K ∧ IsTorsionFreeSubgroup K ∧ Group.FG K ∧ Infinite K := by
  let K := (Subgroup.closure (finiteConjugateStage S w n : Set A)).map ρ
  have hKH : K ≤ H.toSubgroup := by
    rintro x ⟨a, ha, rfl⟩
    exact hρ ⟨a, rfl⟩
  have hfree : IsTorsionFreeSubgroup K := torsionFreeSubgroup_of_le hKH hH.2
  exact ⟨discreteTopology_subgroup_of_le hKH hH.1, hfree,
    conjugateStage_image_fg S w ρ n,
    torsionFreeSubgroup_infinite_of_mem K hfree (ρ w) (conjugateStage_image_self_mem S w ρ n) hw⟩

end MCWDClassification
