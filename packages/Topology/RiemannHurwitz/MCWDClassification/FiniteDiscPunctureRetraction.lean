module
public import MCWDClassification.ClosedDiscPunctureRetraction

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
namespace MCWDClassification
open DifferentialGeometry.Topology

/-- Composition retains the literal-inclusion property. -/
theorem homotopyEquivInclusion_trans {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hAB : isHomotopyEquivInclusion A B)
    (hBC : isHomotopyEquivInclusion B C) : isHomotopyEquivInclusion A C := by
  obtain ⟨e, he⟩ := hAB
  obtain ⟨f, hf⟩ := hBC
  refine ⟨e.trans f, ?_⟩
  intro x
  exact (hf (e x)).trans (he x)

/-- Delete a finite disjoint family of actual closed-disc interiors, or
one chosen point in each interior: the literal inclusion is a homotopy
equivalence. The ambient subset may have arbitrary additional boundary. -/
theorem finite_disjoint_disc_puncture_retraction
    {ι : Type*} [Fintype ι] (K : ι → Set ℂ) (X : Set ℂ)
    (hK : ∀ i, IsClosedTopologicalDisc (K i))
    (hdis : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hsub : ∀ i, K i ⊆ X) :
    ∃ p : ι → ℂ, (∀ i, p i ∈ interior (K i)) ∧ Injective p ∧
      isHomotopyEquivInclusion (X \ ⋃ i, interior (K i)) (X \ range p) := by
  classical
  choose p hp hret using fun i => (hK i).exists_supported_puncture_retraction
  have hpK (i : ι) : p i ∈ K i := interior_subset (hp i)
  have hinj : Injective p := by
    intro i j hij
    by_contra hne
    exact (disjoint_left.mp (hdis hne) (hpK i)) (hij.symm ▸ hpK j)
  let B (s : Finset ι) : Set ℂ := (X \ range p) \ ⋃ i ∈ s, interior (K i)
  have hstage (s : Finset ι) : isHomotopyEquivInclusion (B s) (B ∅) := by
    induction s using Finset.induction_on with
    | empty => exact isHomotopyEquivInclusion_refl _
    | @insert i s his ih =>
      have hcontain : K i \ {p i} ⊆ B s := by
        rintro x ⟨hxK, hxp⟩
        refine ⟨⟨hsub i hxK, ?_⟩, ?_⟩
        · rintro ⟨j, rfl⟩
          by_cases hji : j = i
          · subst j
            exact hxp (mem_singleton _)
          · exact disjoint_left.mp (hdis (Ne.symm hji)) hxK (hpK j)
        · intro hx
          obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          have hij : i ≠ j := fun h => his (h ▸ hj)
          exact disjoint_left.mp (hdis hij) hxK (interior_subset hxj)
      have hpnot : p i ∉ B s := fun h => h.1.2 ⟨i, rfl⟩
      have hremove := hret i (B s) hcontain hpnot
      have heq : B (insert i s) = B s \ interior (K i) := by
        ext x
        simp [B, Finset.mem_insert]
        tauto
      rw [← heq] at hremove
      exact homotopyEquivInclusion_trans hremove ih
  have hfin : B Finset.univ = X \ ⋃ i, interior (K i) := by
    ext x
    constructor
    · rintro ⟨⟨hx, _⟩, hxi⟩
      exact ⟨hx, by simpa using hxi⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rintro ⟨i, rfl⟩
        exact hxi (mem_iUnion.mpr ⟨i, hp i⟩)
      · simpa using hxi
  have hempty : B ∅ = X \ range p := by simp [B]
  refine ⟨p, hp, hinj, ?_⟩
  simpa only [hfin, hempty] using hstage Finset.univ

end MCWDClassification
