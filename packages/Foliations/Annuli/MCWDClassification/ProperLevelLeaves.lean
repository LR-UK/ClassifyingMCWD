module
public import MCWDClassification.LevelComponents
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Connected components of a continuous real level set are closed in the
ambient surface, not merely relatively closed in a local plaque. -/
theorem isClosed_levelComponent (u : X → ℝ) (hu : Continuous u) (a : X) :
    IsClosed (levelComponent u a) := by
  have hc : IsClosed {x | u x = u a} := isClosed_eq hu continuous_const
  rw [levelComponent, connectedComponentIn_eq_image (show a ∈ {x | u x = u a} from rfl)]
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- Restriction to the individual source and target connected level leaves.
This does not assert that the full inverse image is a single leaf. -/
def levelLeafMap (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : Continuous f) (hrec : ∀ x, u x = v (f x)) (a : X) :
    levelComponent u a → levelComponent v (f a) :=
  fun x => ⟨f x, mapsTo_levelComponent u v f hf hrec a x.property⟩

theorem continuous_levelLeafMap (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : Continuous f) (hrec : ∀ x, u x = v (f x)) (a : X) :
    Continuous (levelLeafMap f u v hf hrec a) :=
  (hf.comp continuous_subtype_val).subtype_mk _

/--Source: source/MCWD.pdf.                       
                                                                 -/
theorem isProperMap_levelLeafMap (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : IsProperMap f) (hu : Continuous u)
    (hrec : ∀ x, u x = v (f x)) (a : X) :
    IsProperMap (levelLeafMap f u v hf.continuous hrec a) := by
  apply isProperMap_of_comp_of_inj
    (continuous_levelLeafMap f u v hf.continuous hrec a)
    continuous_subtype_val
    (hf.restrict (isClosed_levelComponent u hu a))
    Subtype.val_injective

/-- A compact target leaf gives a compact source leaf under a proper map. -/
theorem isCompact_levelComponent_of_proper (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : IsProperMap f) (hu : Continuous u)
    (hrec : ∀ x, u x = v (f x)) (a : X)
    (hv : IsCompact (levelComponent v (f a))) :
    IsCompact (levelComponent u a) := by
  exact (hf.isCompact_preimage hv).of_isClosed_subset
    (isClosed_levelComponent u hu a)
    (mapsTo_levelComponent u v f hf.continuous hrec a)

/-- Once regularity supplies a local homeomorphism of the leaf restriction,
compactness supplies the covering-map conclusion. Regularity and the circle
classification are separate obligations, not assumptions of Proposition 5.3. -/
theorem isCoveringMap_levelLeafMap_of_isLocalHomeomorph
    [T2Space X] [T2Space Y]
    (f : X → Y) (u : X → ℝ) (v : Y → ℝ)
    (hf : IsProperMap f) (hu : Continuous u)
    (hrec : ∀ x, u x = v (f x)) (a : X)
    (hv : IsCompact (levelComponent v (f a)))
    (hl : IsLocalHomeomorph (levelLeafMap f u v hf.continuous hrec a)) :
    IsCoveringMap (levelLeafMap f u v hf.continuous hrec a) := by
  let : CompactSpace (levelComponent u a) :=
    isCompact_iff_compactSpace.mp (isCompact_levelComponent_of_proper f u v hf hu hrec a hv)
  exact isLocalHomeomorph_iff_isCoveringMap.mp hl

end MCWDClassification
