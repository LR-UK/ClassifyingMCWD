module
public import MCWDClassification.EventualGeometricLimits
public import MCWDClassification.CoverChangeDeckConjugacy
public import MCWDClassification.DiscAutomorphismTopology
public import MCWDClassification.PreferredLimitComparison

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                     
                                                                   -/
theorem geometric_limit_conjugacy_mem_iff
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (C D : ℕ → Set G) (A B : Set G)
    (hC : EventuallyGeometricallyConverges C A)
    (hD : EventuallyGeometricallyConverges D B)
    (e : ℕ → G) (E : G) (he : Tendsto e atTop (𝓝 E))
    (hi : ∀ n a, e n * a * (e n)⁻¹ ∈ D n ↔ a ∈ C n) (a : G) :
    E * a * E⁻¹ ∈ B ↔ a ∈ A := by
  constructor
  · intro ha
    obtain ⟨v, hv, ht⟩ := hD.2 _ ha
    have hm : ∀ᶠ n in atTop, (e n)⁻¹ * v n * e n ∈ C n := by
      filter_upwards [hv] with n hn
      apply (hi n _).mp
      simpa [mul_assoc] using hn
    have hl := (he.inv.mul ht).mul he
    have hmem := hC.mem_of_tendsto hm hl
    simpa [mul_assoc] using hmem
  · intro ha
    obtain ⟨u, hu, ht⟩ := hC.2 a ha
    exact hD.mem_of_tendsto
      (hu.mono (fun n hn => (hi n (u n)).mpr hn)) ((he.mul ht).mul he.inv)

/-- The geometric limit deck groups of two covering choices are conjugate
by a subsequential limit of the covering changes. -/
theorem geometric_limit_deck_groups_conjugate
    (F : HyperbolicSystem)
    (p q : ∀ n, DiscCover (F.U n))
    (e : ℕ → DiscAut)
    (he : ∀ n, (q n).projection ∘ (e n).val = (p n).projection)
    (A B : ClosedSubgroup DiscAut)
    (hA : EventuallyGeometricallyConverges (fun n => (discDeckGroup (p n) : Set DiscAut)) A)
    (hB : EventuallyGeometricallyConverges (fun n => (discDeckGroup (q n) : Set DiscAut)) B)
    (E : DiscAut) (s : ℕ → ℕ) (hs : StrictMono s)
    (hE : Tendsto (e ∘ s) atTop (𝓝 E)) :
    A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup := by
  have hiff (a : DiscAut) : E * a * E⁻¹ ∈ B ↔ a ∈ A :=
    geometric_limit_conjugacy_mem_iff
      (fun n => (discDeckGroup (p (s n)) : Set DiscAut))
      (fun n => (discDeckGroup (q (s n)) : Set DiscAut)) A B
      (hA.subsequence hs) (hB.subsequence hs) (e ∘ s) E hE
      (fun n a => mem_discDeckGroup_conj_iff (p (s n)) (q (s n)) (e (s n)) (he (s n)) a) a
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hiff a).mpr ha
  · intro hb
    have hb' : b ∈ B := hb
    refine ⟨E⁻¹ * b * E, ?_, ?_⟩
    · apply (hiff _).mp
      simpa [mul_assoc] using hb'
    · simp [MulAut.conj_apply, mul_assoc]

/-- One constructed automorphism simultaneously compares the limit-map
sequences and conjugates their geometric limit deck groups. -/
theorem PreferredDiscLift.exists_limit_maps_and_groups_comparison
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w)
    (G H : ℕ → unitDisc → unitDisc)
    (hG : ∀ k a, Tendsto (fun n => liftedDiscIterate P.map k n a) atTop (𝓝 (G k a)))
    (hH : ∀ k a, Tendsto (fun n => liftedDiscIterate Q.map k n a) atTop (𝓝 (H k a)))
    (A B : ClosedSubgroup DiscAut)
    (hA : EventuallyGeometricallyConverges (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) A)
    (hB : EventuallyGeometricallyConverges (fun n => (discDeckGroup (Q.cover n) : Set DiscAut)) B) :
    ∃ (e : ℕ → DiscAut) (E : DiscAut),
      (∀ n, (Q.cover n).projection ∘ (e n).val = (P.cover n).projection) ∧
      (∀ k a, E.val (G k a) = H k ((e k).val a)) ∧
      A.toSubgroup.map (MulAut.conj E).toMonoidHom = B.toSubgroup := by
  obtain ⟨e, E, s, hs, hse, he, hmaps⟩ :=
    P.exists_limit_sequence_comparison Q G H hG hH
  exact ⟨e, E, he, hmaps,
    geometric_limit_deck_groups_conjugate F P.cover Q.cover e he A B hA hB E s hs hse⟩
end MCWDClassification
