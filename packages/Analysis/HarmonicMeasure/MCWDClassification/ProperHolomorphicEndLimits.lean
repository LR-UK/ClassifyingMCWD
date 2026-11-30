module
public import MCWDClassification.RayCurveLifting
public import MCWDClassification.LiftedEndCurveLimits

@[expose] public section
open Set Function Filter
open scoped Topology Manifold
namespace MCWDClassification.SurfaceEnd

/-- End convergence depends only on the eventual values of a curve. -/
theorem TendsToEnd.congr_eventually
    {X : Type*} [TopologicalSpace X] {γ δ : ℝ → X} {e : SurfaceEnd X}
    (hγ : TendsToEnd γ e) (h : δ =ᶠ[atTop] γ) : TendsToEnd δ e := by
  intro K hK
  filter_upwards [hγ K hK, h] with t ht heq
  rwa [heq]

/-- An eventual lift suffices to transfer the scalar boundary limit and
identify the preimage end; no condition on negative parameters is needed. -/
theorem hasCurveLimit_preimage_of_eventual_lift
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsProperMap f) (u : X → Z) (v : Y → Z)
    (hrec : ∀ x, u x = v (f x)) (l : Filter Z)
    (γ : C(ℝ, Y)) (δ : C(ℝ, X)) (hδ : f ∘ δ =ᶠ[atTop] γ)
    (d : SurfaceEnd Y) (hγ : TendsToEnd γ d) (hl : Tendsto (v ∘ γ) atTop l) :
    ∃ e : SurfaceEnd X, e.map f hf = d ∧ HasCurveLimit e u l := by
  let β : C(ℝ, Y) := ⟨f ∘ δ, hf.continuous.comp δ.continuous⟩
  have hβ : TendsToEnd β d := hγ.congr_eventually hδ
  have hlim : Tendsto (v ∘ β) atTop l := hl.congr' (by
    filter_upwards [hδ] with t ht
    exact (congrArg v ht).symm)
  exact hasCurveLimit_preimage_of_lift f hf u v hrec l β δ rfl d hβ hlim

/-- Reverse transport of curve-defined boundary limits under proper open
holomorphic maps, including maps with critical points. -/
theorem hasCurveLimit_preimage_of_proper_holomorphic
    {M N Z : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (u : M → Z) (v : N → Z) (hrec : ∀ x, u x = v (f x))
    (l : Filter Z) (d : SurfaceEnd N) (hd : HasCurveLimit d v l) :
    ∃ e : SurfaceEnd M, e.map f hp = d ∧ HasCurveLimit e u l := by
  have hc : IsClopen (range f) := ⟨hp.isClosedMap.isClosed_range, ho.isOpen_range⟩
  have hs : Surjective f := range_eq_univ.mp (hc.eq_univ (range_nonempty f))
  obtain ⟨γ, hγ, hlim⟩ := hd
  obtain ⟨a, ha⟩ := hs (γ 0)
  obtain ⟨δ, _, hδ⟩ := exists_proper_surface_ray_lift f hf ho hp γ a ha.symm
  apply hasCurveLimit_preimage_of_eventual_lift f hp u v hrec l γ δ _ d hγ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hδ t ht

/-- Equality of the images of curve-defined end boundaries. The scalar
filter covers the zero, one, and positive-infinity cases of Proposition 5.3. -/
theorem image_curveLimit_boundary_of_proper_holomorphic
    {M N Z : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f)
    (u : M → Z) (v : N → Z) (hrec : ∀ x, u x = v (f x)) (l : Filter Z) :
    (fun e : SurfaceEnd M => e.map f hp) '' {e | HasCurveLimit e u l} =
      {d | HasCurveLimit d v l} := by
  ext d
  constructor
  · rintro ⟨e, he, rfl⟩
    exact he.map f hp hrec
  · intro hd
    obtain ⟨e, hed, he⟩ := hasCurveLimit_preimage_of_proper_holomorphic f hf ho hp u v hrec l d hd
    exact ⟨e, he, hed⟩

end MCWDClassification.SurfaceEnd

namespace MCWDClassification

/-- The boundary-image equality for actual proper system maps and their
compatible scalar coordinates, before the genus-zero separation assertion. -/
theorem PreferredDiscLift.image_curveLimit_boundary
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n)) {Z : Type*}
    (u : F.U n → Z) (v : F.U (n + 1) → Z)
    (hrec : ∀ x, u x = v (F.map n x)) (l : Filter Z) :
    (fun e : SurfaceEnd (F.U n) => e.map (F.map n) hp) ''
      {e | SurfaceEnd.HasCurveLimit e u l} =
      {d | SurfaceEnd.HasCurveLimit d v l} :=
  SurfaceEnd.image_curveLimit_boundary_of_proper_holomorphic (F.map n)
    (F.holomorphic n) (P.system_map_isOpenMap n) hp u v hrec l

end MCWDClassification
