module
public import MCWDClassification.RegionTranslationDiscreteness
public import MCWDClassification.PositiveTranslationPeriod

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Integer powers multiply the local translation parameter. -/
theorem regionTranslationParameter_zpow
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V)
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ))
    (γ : discRegionStabilizer p V) (n : ℤ) :
    regionTranslationParameter p V q a (γ ^ n) = n • regionTranslationParameter p V q a γ := by
  have h := congrArg Multiplicative.toAdd
    (map_zpow (regionTranslationParameterHom p V q a ha ht) γ n)
  simpa [regionTranslationParameterHom, toAdd_zpow] using h

/-- A nontrivial region stabilizer with an embedded translation coordinate
has a positive period, and its orbits are exactly integer-period classes. -/
theorem exists_positive_region_translation_period
    (p : DiscCover M) (V : Set unitDisc) (q : unitDisc → ℂ)
    (a : unitDisc) (ha : a ∈ V)
    [Nontrivial (discRegionStabilizer p V)]
    (hq : IsEmbedding (fun x : V => q x))
    (ht : ∀ γ : discRegionStabilizer p V, ∃ t : ℝ,
      ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ ∀ b ∈ V, ∀ c ∈ V,
      (∃ γ : discRegionStabilizer p V, γ.val.val.val b = c) ↔
        ∃ n : ℤ, q c = q b + ((n • t : ℝ) : ℂ) := by
  let : IsCyclic (discRegionStabilizer p V) :=
    region_stabilizer_isCyclic_of_translation_coordinate p V q a ha hq ht
  obtain ⟨γ, hgen⟩ := IsCyclic.exists_generator (α := discRegionStabilizer p V)
  have hne : γ ≠ 1 := by
    intro he
    obtain ⟨δ, hδ⟩ := exists_ne (1 : discRegionStabilizer p V)
    obtain ⟨n, hn⟩ := hgen δ
    exact hδ (by simpa only [he, one_zpow] using hn.symm)
  have hi : InjOn q V := by
    intro x hx y hy he
    exact congrArg Subtype.val (hq.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) he)
  let t := regionTranslationParameter p V q a γ
  have ht0 : t ≠ 0 := stabilizer_translation_shift_ne_zero p V a ha q hi γ hne t
    (regionTranslationParameter_spec p V q a ha γ (ht γ))
  have horbit : ∀ b ∈ V, ∀ c ∈ V,
      (∃ δ : discRegionStabilizer p V, δ.val.val.val b = c) ↔
        ∃ n : ℤ, q c = q b + ((n • t : ℝ) : ℂ) := by
    intro b hb c hc
    constructor
    · rintro ⟨δ, hδ⟩
      obtain ⟨n, hn⟩ := hgen δ
      have hs := regionTranslationParameter_spec p V q a ha δ (ht δ) b hb
      rw [hδ, ← hn, regionTranslationParameter_zpow p V q a ha ht γ n] at hs
      exact ⟨n, hs⟩
    · rintro ⟨n, hn⟩
      refine ⟨γ ^ n, ?_⟩
      have hmem : (γ ^ n).val.val.val b ∈ V :=
        (show (γ ^ n).val.val.val '' V = V from (γ ^ n).property).subset
          (mem_image_of_mem (γ ^ n).val.val.val hb)
      apply hi hmem hc
      rw [regionTranslationParameter_spec p V q a ha (γ ^ n) (ht (γ ^ n)) b hb,
        regionTranslationParameter_zpow p V q a ha ht γ n, hn]
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · refine ⟨-t, neg_pos.mpr hneg, ?_⟩
    intro b hb c hc
    rw [int_translation_neg_iff]
    exact horbit b hb c hc
  · exact ⟨t, hpos, horbit⟩

/-- For a connected lifted band component, the positive stabilizer period
describes the actual covering fibres, not only an abstract orbit relation. -/
theorem exists_positive_lifted_region_fibre_period
    (p : DiscCover M) (A : Set M) (a : unitDisc) (ha : p.projection a ∈ A)
    (q : unitDisc → ℂ)
    [Nontrivial (discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' A) a))]
    (hq : IsEmbedding (fun x : connectedComponentIn (p.projection ⁻¹' A) a => q x))
    (ht : ∀ γ : discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' A) a),
      ∃ t : ℝ, ∀ x ∈ connectedComponentIn (p.projection ⁻¹' A) a,
        q (γ.val.val.val x) = q x + (t : ℂ)) :
    ∃ t : ℝ, 0 < t ∧ ∀ b ∈ connectedComponentIn (p.projection ⁻¹' A) a,
      ∀ c ∈ connectedComponentIn (p.projection ⁻¹' A) a,
        p.projection b = p.projection c ↔
          ∃ n : ℤ, q c = q b + ((n • t : ℝ) : ℂ) := by
  obtain ⟨t, htpos, horbit⟩ := exists_positive_region_translation_period p _ q a
    (mem_connectedComponentIn ha) hq ht
  refine ⟨t, htpos, ?_⟩
  intro b hb c hc
  exact (lifted_region_component_fibre_iff_stabilizer_orbit p A a b c ha hb hc).trans
    (horbit b hb c hc)

end MCWDClassification
