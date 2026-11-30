module
public import MCWDClassification.MinimisingLifts

@[expose] public section
open Set Function Metric
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]

/-- A nonsimply connected surface has a second point in every fibre of
its universal disc covering. A singleton fibre would force all deck
transformations, and hence all fibres, to be trivial. -/
theorem exists_nontrivial_fibre_point (p : DiscCover M)
    (hnot : ¬ SimplyConnectedSpace M) (a : unitDisc) :
    ∃ b : unitDisc, p.projection b = p.projection a ∧ b ≠ a := by
  by_contra hn
  push Not at hn
  have hinj : Injective p.projection := by
    intro u v huv
    obtain ⟨e, he, hdeck, _, _⟩ := exists_holomorphic_deck p u v huv
    have hea : e a = a := hn (e a) (congrFun hdeck a)
    have hid := deck_eq_id_of_fixed_point p e hdeck a hea
    have heu : e u = u := congrFun hid u
    exact heu.symm.trans he
  let E : unitDisc ≃ₜ M := (Equiv.ofBijective p.projection ⟨hinj, p.surjective⟩).toHomeomorphOfContinuousOpen
     p.holomorphic.continuous p.covering.isOpenMap
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  exact hnot E.symm.toHomotopyEquiv.simplyConnectedSpace

variable [T1Space M]

/-- A fibre remains closed after removing one of its points, since
covering fibres are discrete. -/
theorem isClosed_nontrivial_fibre (p : DiscCover M) (a : unitDisc) :
    IsClosed {b : unitDisc | p.projection b = p.projection a ∧ b ≠ a} := by
  let F : Set unitDisc := p.projection ⁻¹' {p.projection a}
  have hF : IsClosed F := isClosed_singleton.preimage p.holomorphic.continuous
  let : DiscreteTopology F := (p.covering (p.projection a)).1
  have hclosed := hF.isClosedMap_subtype_val {b : F | b.val ≠ a} (isClosed_discrete _)
  have he : (Subtype.val : F → unitDisc) '' {b : F | b.val ≠ a} =
      {b : unitDisc | p.projection b = p.projection a ∧ b ≠ a} := by
    ext b
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨c.property, hc⟩
    · rintro ⟨hb, hba⟩
      exact ⟨⟨b, hb⟩, hba, rfl⟩
  rwa [he] at hclosed

/-- The nontrivial-fibre minimum appearing in the author's revised Lemma
2.11 exists and is positive. This does not identify it with injectivity
radius; that identification still requires the paper's loop-length proof. -/
theorem exists_minimising_nontrivial_lift (p : DiscCover M)
    (hnot : ¬ SimplyConnectedSpace M) (a : unitDisc) :
    ∃ b : unitDisc, p.projection b = p.projection a ∧ b ≠ a ∧
      0 < RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ∧
      ∀ c : unitDisc, p.projection c = p.projection a → c ≠ a →
        RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤
          RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) := by
  obtain ⟨b₀, hb₀, hb₀a⟩ := exists_nontrivial_fibre_point p hnot a
  let R := RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b₀ : ℂ)
  let K : Set unitDisc := {b | (p.projection b = p.projection a ∧ b ≠ a) ∧
    RiemannDynamics.hyperbolicDistDisk (a : ℂ) (b : ℂ) ≤ R}
  have hclosed : IsClosed K := (isClosed_nontrivial_fibre p a).inter
    (isClosed_le (disc_distance_continuous a) continuous_const)
  have hK : IsCompact K := (disc_sublevel_isCompact a R).of_isClosed_subset hclosed
    (fun b hb => hb.2)
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn ⟨b₀, ⟨hb₀, hb₀a⟩, le_rfl⟩
    (disc_distance_continuous a).continuousOn
  refine ⟨b, hb.1.1, hb.1.2, ?_, ?_⟩
  · apply lt_of_le_of_ne (RiemannDynamics.hyperbolicDistDisk_nonneg _ _)
    intro he
    have hab := (RiemannDynamics.hyperbolicDistDisk_eq_zero_iff a.property b.property).mp he.symm
    exact hb.1.2 (Subtype.ext hab.symm)
  · intro c hc hca
    by_cases hcle : RiemannDynamics.hyperbolicDistDisk (a : ℂ) (c : ℂ) ≤ R
    · exact hmin ⟨⟨hc, hca⟩, hcle⟩
    · exact hb.2.trans (le_of_not_ge hcle)

end MCWDClassification
