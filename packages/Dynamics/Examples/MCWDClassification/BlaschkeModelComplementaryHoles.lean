module
public import MCWDClassification.BlaschkeModelHoleGrowth
public import MCWDClassification.FiniteDiscHoleFamilyCommonDifference
public import MCWDClassification.DeletedStageStability

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification.ModelInfiniteHoleData

/-- Reindexing the source's triangular row does not discard any deleted hole. -/
theorem domain_eq_tail (D : ModelInfiniteHoleData) (n : ℕ) :
    D.domain n = ball (0 : ℂ) 1 \ ⋃ j, (D.holes n (n + j)).support := by
  change ball (0 : ℂ) 1 \ stageDeletedUnion _ n = _
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz
    obtain ⟨hnm, hzm⟩ := mem_iUnion.mp hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact mem_iUnion.mpr ⟨j, hzm⟩
  · intro hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨n + j, mem_iUnion.mpr ⟨by omega, hj⟩⟩

theorem deletedHole_disc (D : ModelInfiniteHoleData) {n : ℕ} {A : Set ℂ}
    (hA : A ∈ D.deletedHoles n) : IsClosedTopologicalDisc A := by
  obtain ⟨m, _, hm⟩ := hA
  exact (D.holes n m).disc A hm

theorem deletedHole_subset_disc (D : ModelInfiniteHoleData) {n : ℕ} {A : Set ℂ}
    (hA : A ∈ D.deletedHoles n) : A ⊆ ball (0 : ℂ) 1 := by
  obtain ⟨m, _, hm⟩ := hA
  exact (D.holes n m).inside A hm

theorem deletedHole_subset_compl_domain (D : ModelInfiniteHoleData) {n : ℕ} {A : Set ℂ}
    (hA : A ∈ D.deletedHoles n) : A ⊆ (D.domain n)ᶜ := by
  obtain ⟨m, hnm, hm⟩ := hA
  intro z hz hzU
  exact hzU.2 (mem_iUnion.mpr ⟨m, mem_iUnion.mpr
    ⟨hnm, (D.holes n m).member_subset_support hm hz⟩⟩)

/-- Filling just one persistent hole leaves an open set. The remaining
finite hole families still stabilise locally; their closedness comes from
the actual finite disjoint component lists, not a difference of closed sets. -/
theorem isOpen_domain_union_deletedHole (D : ModelInfiniteHoleData) {n : ℕ} {A : Set ℂ}
    (hA : A ∈ D.deletedHoles n) : IsOpen (D.domain n ∪ A) := by
  classical
  obtain ⟨m, hnm, hm⟩ := hA
  have hdisc := (D.holes n m).disc A hm
  have hAD := (D.holes n m).inside A hm
  let G := FiniteDiscHoleFamily.singleton A hdisc hAD
  let F : ℕ → FiniteDiscHoleFamily := fun j => D.holes n (n + j)
  let B : ℕ → FiniteDiscHoleFamily := fun j => (F j).difference G
  have hB : ∀ j, (B j).support = (F j).support \ A := by
    intro j
    let E := D.holes n (max m (n + j))
    have hFE : (F j).holes ⊆ E.holes :=
      D.holes_mono n (n + j) _ (by omega) (le_max_right _ _)
    have hGE : G.holes ⊆ E.holes := by
      intro C hC
      have hCA : C = A := Finset.mem_singleton.mp hC
      subst C
      exact D.holes_mono n m _ (by omega) (le_max_left _ _) hm
    simpa only [G, FiniteDiscHoleFamily.support_singleton] using
      FiniteDiscHoleFamily.support_difference_of_common_extension (F j) G E hFE hGE
  have hmono : Monotone (fun j => (B j).support) := by
    intro i j hij
    change (B i).support ⊆ (B j).support
    rw [hB i, hB j]
    exact sdiff_subset_sdiff_left (FiniteDiscHoleFamily.support_mono
      (D.holes_mono n (n + i) (n + j) (by omega) (by omega)))
  have ht : Tendsto (fun j => D.radius (n + j)) atTop (𝓝 1) := by
    simpa only [comp_def, Nat.add_comm] using D.radius_limit.comp (tendsto_add_atTop_nat n)
  have hnew : ∀ j, Disjoint ((B (j + 1)).support \ (B j).support)
      (ball (0 : ℂ) (D.radius (n + (j + 1)))) := by
    intro j
    apply disjoint_left.mpr
    intro z hz hzr
    rw [hB (j + 1), hB j] at hz
    have hzold : z ∉ (D.holes n (n + j)).support := by
      intro hold
      exact hz.2 ⟨hold, hz.1.2⟩
    have hznew : z ∈ (D.holes n ((n + j) + 1)).support := by
      simpa only [F, Nat.add_assoc] using hz.1.1
    exact disjoint_left.mp (D.new_holes_outside n (n + j) (by omega))
      ⟨hznew, hzold⟩ (by simpa only [Nat.add_assoc] using hzr)

  have hopen := isOpen_deleted_domain (fun j => (B j).support)
    (fun j => D.radius (n + j)) hmono
    (fun i j hij => D.radius_strict.monotone (by omega))
    (fun j => (D.radius_mem (n + j)).2) ht
    (fun j => (B j).isCompact_support.isClosed) hnew
  have hBU : (⋃ j, (B j).support) = (⋃ j, (F j).support) \ A := by
    ext z
    constructor
    · intro hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      rw [hB j] at hj
      exact ⟨mem_iUnion.mpr ⟨j, hj.1⟩, hj.2⟩
    · rintro ⟨hz, hzA⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨j, (hB j).symm ▸ ⟨hj, hzA⟩⟩
  have heq : ball (0 : ℂ) 1 \ (⋃ j, (B j).support) = D.domain n ∪ A := by
    rw [hBU, D.domain_eq_tail n]
    ext z
    have hzAD : z ∈ A → z ∈ ball (0 : ℂ) 1 := fun hz => hAD hz
    simp only [Set.mem_sdiff, mem_union]
    change (z ∈ ball (0 : ℂ) 1 ∧ ¬ (z ∈ (⋃ j, (F j).support) ∧ z ∉ A)) ↔
      (z ∈ ball (0 : ℂ) 1 ∧ z ∉ (⋃ j, (F j).support)) ∨ z ∈ A
    tauto
  exact heq ▸ hopen

/-- Every surviving hole is an entire complementary component of the
actual infinite deleted domain. Filling it gives the separating closed
remainder; persistence prevents a hole from merging with future holes. -/
theorem deletedHole_component (D : ModelInfiniteHoleData) {n : ℕ} {A : Set ℂ}
    (hA : A ∈ D.deletedHoles n) {x : ℂ} (hx : x ∈ A) :
    connectedComponentIn (D.domain n)ᶜ x = A := by
  let B := (D.domain n ∪ A)ᶜ
  have hAc := (D.deletedHole_disc hA).isCompact.isClosed
  have hBc : IsClosed B := (D.isOpen_domain_union_deletedHole hA).isClosed_compl
  have hd : Disjoint A B := disjoint_left.mpr (fun _ hzA hzB => hzB (Or.inr hzA))
  have heq : (D.domain n)ᶜ = A ∪ B := by
    ext z
    have hzout : z ∈ A → z ∉ D.domain n := fun hz => D.deletedHole_subset_compl_domain hA hz
    simp only [mem_compl_iff, mem_union, B]
    tauto
  rw [heq]
  exact connectedComponentIn_union_disjoint_closed hAc hBc hd
    (D.deletedHole_disc hA).isConnected.isPreconnected hx

/-- The constructed domain has infinitely many complementary components
in the plane, witnessed by its persistent deleted closed discs. -/
theorem infinite_complement_components (D : ModelInfiniteHoleData) (n : ℕ) :
    Infinite (ConnectedComponents ↥((D.domain n)ᶜ : Set ℂ)) := by
  classical
  let H := D.deletedHoles n
  let x : H → ℂ := fun A => (D.deletedHole_disc A.property).nonempty.choose
  have hx : ∀ A : H, x A ∈ (A : Set ℂ) :=
    fun A => (D.deletedHole_disc A.property).nonempty.choose_spec
  let p : H → ↥((D.domain n)ᶜ : Set ℂ) := fun A =>
    ⟨x A, D.deletedHole_subset_compl_domain A.property (hx A)⟩
  let f : H → ConnectedComponents ↥((D.domain n)ᶜ : Set ℂ) := fun A => ConnectedComponents.mk (p A)
  have hi : Injective f := by
    intro A B h
    have he := ConnectedComponents.coe_eq_coe.mp h
    apply Subtype.ext
    calc
      (A : Set ℂ) = connectedComponentIn (D.domain n)ᶜ (x A) :=
        (D.deletedHole_component A.property (hx A)).symm
      _ = Subtype.val '' connectedComponent (p A) := connectedComponentIn_eq_image (p A).property
      _ = Subtype.val '' connectedComponent (p B) := congrArg (fun K => Subtype.val '' K) he
      _ = connectedComponentIn (D.domain n)ᶜ (x B) :=
        (connectedComponentIn_eq_image (p B).property).symm
      _ = (B : Set ℂ) := D.deletedHole_component B.property (hx B)
  let : Infinite H := Set.infinite_coe_iff.mpr (D.deletedHoles_infinite n)
  exact Infinite.of_injective f hi

end MCWDClassification.ModelInfiniteHoleData
