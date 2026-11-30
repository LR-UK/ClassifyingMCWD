module
public import MCWDClassification.ProperEndMap

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.SurfaceEnd
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A curve approaches an end by eventually entering its selected component
outside every compact set. This uses the component description directly. -/
def TendsToEnd (γ : ℝ → X) (e : SurfaceEnd X) : Prop :=
  ∀ K hK, ∀ᶠ t in atTop, γ t ∈ e.region K hK

/-- Proper maps carry curves approaching an end to curves approaching
the image end. -/
theorem TendsToEnd.map {γ : ℝ → X} {e : SurfaceEnd X} (hγ : TendsToEnd γ e)
    (f : X → Y) (hf : IsProperMap f) : TendsToEnd (f ∘ γ) (e.map f hf) := by
  intro K hK
  filter_upwards [hγ (f ⁻¹' K) (hf.isCompact_preimage hK)] with t ht
  exact e.image_subset_mapRegion f hf K hK ⟨γ t, ht, rfl⟩

/-- An end admitting a continuous approaching curve along which a scalar
coordinate has a prescribed limit. For the paper's two boundaries the
filter is a neighbourhood of zero or one, or the filter at positive infinity. -/
def HasCurveLimit {Z : Type*} (e : SurfaceEnd X) (u : X → Z) (l : Filter Z) : Prop :=
  ∃ γ : C(ℝ, X), TendsToEnd γ e ∧ Tendsto (u ∘ γ) atTop l

/-- The forward inclusion in the boundary-image identities uses precisely
the functional relation and proper-map action in the paper. Surjectivity
onto the target boundary remains a separate step. -/
theorem HasCurveLimit.map {Z : Type*} {e : SurfaceEnd X} {u : X → Z} {v : Y → Z}
    {l : Filter Z} (hu : HasCurveLimit e u l)
    (f : X → Y) (hf : IsProperMap f) (hrec : ∀ x, u x = v (f x)) :
    HasCurveLimit (e.map f hf) v l := by
  obtain ⟨γ, hγ, hlim⟩ := hu
  refine ⟨⟨f ∘ γ, hf.continuous.comp γ.continuous⟩, hγ.map f hf, ?_⟩
  have he : (fun t => v (f (γ t))) = u ∘ γ := funext (fun t => (hrec (γ t)).symm)
  change Tendsto (fun t => v (f (γ t))) atTop l
  rw [he]
  exact hlim

end MCWDClassification.SurfaceEnd
