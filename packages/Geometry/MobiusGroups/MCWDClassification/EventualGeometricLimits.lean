module
public import MCWDClassification.GeometricLimits

@[expose] public section
open Set Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                        
                                                                         
                                                                           
                                                                          
                                                              -/
def EventuallyGeometricallyConverges {X : Type*} [TopologicalSpace X]
    (C : ℕ → Set X) (D : Set X) : Prop :=
  (∀ (k : ℕ → ℕ), StrictMono k → ∀ (x : ℕ → X) (a : X),
    (∀ n, x n ∈ C (k n)) → Tendsto x atTop (𝓝 a) → a ∈ D) ∧
  (∀ a ∈ D, ∃ x : ℕ → X, (∀ᶠ n in atTop, x n ∈ C n) ∧ Tendsto x atTop (𝓝 a))

/--Source: source/MCWD.pdf.                       -/
theorem GeometricallyConverges.to_eventual {X : Type*} [TopologicalSpace X]
    {C : ℕ → Set X} {D : Set X} (h : GeometricallyConverges C D) :
    EventuallyGeometricallyConverges C D := by
  refine ⟨h.1, fun a ha => ?_⟩
  obtain ⟨x, hx, ht⟩ := h.2 a ha
  exact ⟨x, Eventually.of_forall hx, ht⟩

/-- For nonempty sets, filling the finite prefix proves equivalence with
the existing internal interface. No selection from an empty set is used. -/
theorem eventuallyGeometricallyConverges_iff_of_nonempty
    {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {D : Set X}
    (hne : ∀ n, (C n).Nonempty) :
    EventuallyGeometricallyConverges C D ↔ GeometricallyConverges C D := by
  classical
  constructor
  · intro h
    refine ⟨h.1, fun a ha => ?_⟩
    obtain ⟨x, hx, ht⟩ := h.2 a ha
    choose y hy using hne
    let v (n : ℕ) := if x n ∈ C n then x n else y n
    have hv (n : ℕ) : v n ∈ C n := by
      dsimp [v]
      split_ifs with hn
      · exact hn
      · exact hy n
    have he : x =ᶠ[atTop] v := by
      filter_upwards [hx] with n hn
      simp only [v, ite_eq_left hn]
    exact ⟨v, hv, ht.congr' he⟩
  · exact GeometricallyConverges.to_eventual

/--Source: source/MCWD.pdf.                  
                                                              -/
theorem eventuallyGeometricallyConverges_subgroups_iff
    {G : Type*} [Group G] [TopologicalSpace G]
    (H : ℕ → Subgroup G) (D : Set G) :
    EventuallyGeometricallyConverges (fun n => (H n : Set G)) D ↔
      GeometricallyConverges (fun n => (H n : Set G)) D :=
  eventuallyGeometricallyConverges_iff_of_nonempty (fun n => ⟨1, (H n).one_mem⟩)

/-- Clause (i) also accepts an eventually defined selection, by discarding
its finite prefix as in the author's revised clause (ii). -/
theorem EventuallyGeometricallyConverges.mem_of_tendsto
    {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {D : Set X}
    (h : EventuallyGeometricallyConverges C D) {u : ℕ → X} {a : X}
    (hu : ∀ᶠ n in atTop, u n ∈ C n) (ht : Tendsto u atTop (𝓝 a)) : a ∈ D := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  have hk : StrictMono (fun n : ℕ => n + N) := fun i j hij => Nat.add_lt_add_right hij N
  exact h.1 (fun n => n + N) hk (fun n => u (n + N)) a
    (fun n => hN (n + N) (Nat.le_add_left N n)) (ht.comp hk.tendsto_atTop)

/--Source: source/MCWD.pdf.                    
                                         -/
theorem EventuallyGeometricallyConverges.unique
    {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {D E : Set X}
    (hD : EventuallyGeometricallyConverges C D)
    (hE : EventuallyGeometricallyConverges C E) : D = E := by
  apply Subset.antisymm
  · intro a ha
    obtain ⟨u, hu, ht⟩ := hD.2 a ha
    exact hE.mem_of_tendsto hu ht
  · intro a ha
    obtain ⟨u, hu, ht⟩ := hE.2 a ha
    exact hD.mem_of_tendsto hu ht

/--Source: source/MCWD.pdf.    -/
theorem EventuallyGeometricallyConverges.subsequence
    {X : Type*} [TopologicalSpace X] {C : ℕ → Set X} {D : Set X}
    (h : EventuallyGeometricallyConverges C D) {k : ℕ → ℕ} (hk : StrictMono k) :
    EventuallyGeometricallyConverges (C ∘ k) D := by
  constructor
  · intro j hj u a hu ht
    exact h.1 (k ∘ j) (hk.comp hj) u a hu ht
  · intro a ha
    obtain ⟨u, hu, ht⟩ := h.2 a ha
    exact ⟨u ∘ k, hk.tendsto_atTop.eventually hu, ht.comp hk.tendsto_atTop⟩

end MCWDClassification
