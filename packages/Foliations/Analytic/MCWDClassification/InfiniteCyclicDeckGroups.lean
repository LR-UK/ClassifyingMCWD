module
public import MCWDClassification.TranslationDeckGroups
public import MCWDClassification.NontrivialLifts

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- A multiply connected surface has a nontrivial universal-cover deck group.
The proof reuses nontrivial fibres and transitivity of the deck action. -/
theorem discDeckGroup_nontrivial_of_not_simplyConnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M) :
    Nontrivial (discDeckGroup p) := by
  obtain ⟨b, hb, hne⟩ := exists_nontrivial_fibre_point p hnot discZero
  obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p discZero b hb.symm
  refine ⟨⟨γ, 1, ?_⟩⟩
  intro he
  rw [he] at hγ
  exact hne hγ.symm

/-- Ordinary torsion-freeness passes to subgroups; no commutativity is used. -/
theorem isTorsionFreeSubgroup_of_le {G : Type*} [Group G]
    {K H : Subgroup G} (hKH : K ≤ H) (hH : IsTorsionFreeSubgroup H) :
    IsTorsionFreeSubgroup K := by
  apply (isTorsionFreeSubgroup_iff K).mpr
  intro g n hn hp
  let gH : H := ⟨g.val, hKH g.property⟩
  have hpH : gH ^ n = 1 := Subtype.ext (congrArg (fun x : K => (x : G)) hp)
  have he := (isTorsionFreeSubgroup_iff H).mp hH gH n hn hpH
  exact Subtype.ext (congrArg (fun x : H => (x : G)) he)

/-- The nontrivial cyclic deck group at source line 796 is isomorphic to the
integers. Torsion-freeness of the limit group is an explicit Lemma 4.3 input. -/
theorem discDeckGroup_int_equiv_of_le_translation_group
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M) (hnot : ¬ SimplyConnectedSpace M)
    (H : ClosedSubgroup DiscAut) (Ω : Set ℂ)
    (hH : ConformallyConjugateToTranslations H Ω)
    (hfree : IsTorsionFreeSubgroup H.toSubgroup)
    (hKH : discDeckGroup p ≤ H.toSubgroup) :
    Nonempty (Multiplicative ℤ ≃* discDeckGroup p) := by
  let : IsCyclic (discDeckGroup p) :=
    discDeckGroup_isCyclic_of_le_translation_group p H Ω hH hKH
  let : Nontrivial (discDeckGroup p) := discDeckGroup_nontrivial_of_not_simplyConnected p hnot
  obtain ⟨g, hg⟩ := exists_ne (1 : discDeckGroup p)
  let : Infinite (discDeckGroup p) := Infinite.of_injective (fun n : ℕ => g ^ n)
    (torsionFreeSubgroup_pow_injective (isTorsionFreeSubgroup_of_le hKH hfree) g hg)
  exact ⟨intCyclicMulEquiv⟩

end MCWDClassification
