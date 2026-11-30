module
public import MCWDClassification.PhysicalCircleTwoReferenceArcs
public import MCWDClassification.FiniteClosedPieceArcAssignment
@[expose] public section
noncomputable section
open Set Function Metric
open scoped ENNReal
namespace MCWDClassification

/-- Refine actual bank/circle pieces into embedded metric references. Each
circle uses TWO fixed half-circle references, independent of the number of
moving gaps. The only added seams are their two opposite fixed endpoints. -/
theorem bank_circle_embedded_reference_seams
    {ι κ : Type*} [Finite ι] [Finite κ]
    (γ : ι → ℝ → ℂ) (l r : ι → ℝ) (c : κ → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ i,ContinuousOn (γ i) (Icc (l i) (r i)))
    (hi : ∀ i,InjOn (γ i) (Icc (l i) (r i)))
    (M : Set ℂ) (hM : M.Finite)
    (hpair : ∀ i j : Sum ι κ,i ≠ j →
      (Sum.elim (fun i => γ i '' Icc (l i) (r i)) (fun j => sphere (c j) ρ) i) ∩
      (Sum.elim (fun i => γ i '' Icc (l i) (r i)) (fun j => sphere (c j) ρ) j) ⊆ M) :
    ∃ β : κ → Bool → ℝ → ℂ,
      (∀ j b,ContinuousOn (β j b) (Icc 0 1) ∧ InjOn (β j b) (Icc 0 1) ∧
        β j b '' Icc 0 1 ⊆ sphere (c j) ρ ∧
        eVariationOn (fun t => NoWanderingDomains.stereoEmbed (β j b t : OnePoint ℂ)) (Icc 0 1) ≤
          ENNReal.ofReal (4*Real.pi*ρ)) ∧
      let δ : Sum ι (κ × Bool) → ℝ → ℂ := Sum.elim γ (fun j => β j.1 j.2)
      let a : Sum ι (κ × Bool) → ℝ := Sum.elim l (fun _ => 0)
      let b : Sum ι (κ × Bool) → ℝ := Sum.elim r (fun _ => 1)
      let T : Set ℂ := M ∪ (range fun j => c j+(ρ : ℂ)) ∪ (range fun j => c j-(ρ : ℂ))
      T.Finite ∧
      (∀ i,ContinuousOn (δ i) (Icc (a i) (b i)) ∧ InjOn (δ i) (Icc (a i) (b i))) ∧
      (∀ i j,i ≠ j → (δ i '' Icc (a i) (b i)) ∩ (δ j '' Icc (a j) (b j)) ⊆ T) ∧
      (⋃ i,δ i '' Icc (a i) (b i)) =
        ((⋃ i,γ i '' Icc (l i) (r i)) ∪ ⋃ j,sphere (c j) ρ) := by
  classical
  choose β hβ hcover hβpair using fun j => physical_circle_two_reference_arcs (c j) hρ
  refine ⟨β,hβ,(hM.union (Set.finite_range _)).union (Set.finite_range _),?_,?_,?_⟩
  · intro i
    cases i with
    | inl i => exact ⟨hc i,hi i⟩
    | inr j => exact ⟨(hβ j.1 j.2).1,(hβ j.1 j.2).2.1⟩
  · intro i j hij z hz
    have hMT : M ⊆ (M ∪ (range fun j => c j+(ρ : ℂ))) ∪ (range fun j => c j-(ρ : ℂ)) :=
      fun _ hm => Or.inl (Or.inl hm)
    cases i with
    | inl i =>
      cases j with
      | inl j => exact hMT (hpair (Sum.inl i) (Sum.inl j) (fun h => hij (congrArg Sum.inl (Sum.inl.inj h))) hz)
      | inr j => exact hMT (hpair (Sum.inl i) (Sum.inr j.1) (by simp)
          ⟨hz.1,(hβ j.1 j.2).2.2.1 hz.2⟩)
    | inr i =>
      cases j with
      | inl j => exact hMT (hpair (Sum.inr i.1) (Sum.inl j) (by simp)
          ⟨(hβ i.1 i.2).2.2.1 hz.1,hz.2⟩)
      | inr j =>
        by_cases heq : i.1 = j.1
        · have hsign : i.2 ≠ j.2 := by
            intro hs
            exact hij (congrArg Sum.inr (Prod.ext heq hs))
          have hz' : z ∈ (β i.1 i.2 '' Icc 0 1) ∩ (β i.1 j.2 '' Icc 0 1) := by
            change z ∈ (β i.1 i.2 '' Icc 0 1) ∩ (β j.1 j.2 '' Icc 0 1) at hz
            simpa only [heq] using hz
          rcases hβpair i.1 i.2 j.2 hsign hz' with hp | hp
          · exact Or.inl (Or.inr ⟨i.1,hp.symm⟩)
          · exact Or.inr ⟨i.1,(mem_singleton_iff.mp hp).symm⟩
        · exact hMT (hpair (Sum.inr i.1) (Sum.inr j.1)
            (fun h => heq (Sum.inr.inj h))
            ⟨(hβ i.1 i.2).2.2.1 hz.1,(hβ j.1 j.2).2.2.1 hz.2⟩)
  · ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      cases i with
      | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
      | inr j => exact Or.inr (mem_iUnion.mpr ⟨j.1,(hβ j.1 j.2).2.2.1 hi⟩)
    · rintro (hz | hz)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        exact mem_iUnion.mpr ⟨Sum.inl i,hi⟩
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        rw [← hcover j] at hj
        obtain ⟨b,hb⟩ := mem_iUnion.mp hj
        exact mem_iUnion.mpr ⟨Sum.inr (j,b),hb⟩
end MCWDClassification
