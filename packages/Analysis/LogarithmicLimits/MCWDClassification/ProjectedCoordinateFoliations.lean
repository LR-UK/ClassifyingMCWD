module
public import MCWDClassification.ProjectedLeafLocalComponents
public import MCWDClassification.DeckInvariantFoliations

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- A holomorphic coordinate whose imaginary part changes by additive
constants under deck transformations defines an analytic singular foliation
on the surface. Its leaves are the images of whole upstairs coordinate leaves.
No globally single-valued scalar coordinate on the surface is assumed. -/
theorem exists_projected_coordinate_foliation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (q : unitDisc → ℂ)
    (hq : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q)
    (hn : ¬ ∃ c : ℂ, ∀ a, q a = c)
    (ht : ∀ γ : discDeckGroup p, ∃ t : ℝ, ∀ a,
      (q (γ.val.val a)).im = (q a).im + t) :
    ∃ D : SingularAnalyticFoliation M, ∀ a,
      D.leaf (p.projection a) = p.projection '' levelComponent (fun b => (q b).im) a := by
  let u : unitDisc → ℝ := fun a => (q a).im
  have hu : Continuous u := Complex.continuous_im.comp hq.continuous
  obtain ⟨C, hC⟩ := exists_disc_imaginary_level_foliation q hq hn
  have hi : ∀ (γ : discDeckGroup p) a,
      γ.val.val '' C.leaf a = C.leaf (γ.val.val a) := by
    intro γ a
    obtain ⟨t, ht⟩ := ht γ
    simpa only [hC] using image_levelComponent_additive_homeomorph u γ.val.val t ht a
  choose lift hlift using p.surjective
  let leaf : M → Set M := fun y => p.projection '' C.leaf (lift y)
  have hleaf (a : unitDisc) : leaf (p.projection a) = p.projection '' C.leaf a :=
    projected_leaf_eq_of_same_cover_point p C hi _ a (hlift _)
  have hpoint (y : M) : y ∈ leaf y := ⟨lift y, C.point_mem _, hlift y⟩
  have heq (x y : M) (hy : y ∈ leaf x) : leaf x = leaf y := by
    apply projected_leaf_eq_of_mem p C hi (lift x) (lift y)
    simpa only [hlift] using hy
  have hmodels : ∀ x, ∃ (V : Set M) (r : M → ℂ), IsOpen V ∧ x ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) r V ∧
      (∀ y ∈ V, ¬ ∃ c : ℂ, r =ᶠ[𝓝 y] (fun _ => c)) ∧
      ∀ y ∈ V, connectedComponentIn (leaf y ∩ V) y =
        connectedComponentIn ({w | (r w).im = (r y).im} ∩ V) y := by
    intro x
    obtain ⟨e, ha, hep⟩ := p.covering.isLocalHomeomorph (lift x)
    have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
      rw [← hep]
      exact p.holomorphic.mdifferentiableOn
    have hei := AreaDeficit.Surfaces.mdifferentiableOn_symm he
    have hloc : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (q ∘ e.symm) e.target := by
      intro w hw
      exact ((hq (e.symm w)).comp w
        ((hei w hw).mdifferentiableAt (e.open_target.mem_nhds hw))).mdifferentiableWithinAt
    refine ⟨e.target, q ∘ e.symm, e.open_target, ?_, hloc,
      (fun y hy => inverse_section_not_eventually_constant q hq hn e y hy), ?_⟩
    · simpa only [← hep, hlift] using e.map_source ha
    · intro y hy
      have hp : p.projection (e.symm y) = y := by
        rw [hep]
        exact e.right_inv hy
      have hly : leaf y = p.projection '' levelComponent u (e.symm y) := by
        exact (congrArg leaf hp).symm.trans ((hleaf (e.symm y)).trans (congrArg (fun S => p.projection '' S) (hC (e.symm y))))
      rw [hly]
      exact projected_coordinate_leaf_local_component p u hu ht e
        (fun a _ => congrFun hep a) y hy
  let D : SingularAnalyticFoliation M :=
    { leaf := leaf
      point_mem := hpoint
      connected := fun y => isConnected_projected_leaf p C (lift y)
      leaf_eq := heq
      local_model := hmodels }
  refine ⟨D, ?_⟩
  intro a
  exact (hleaf a).trans (congrArg (fun S => p.projection '' S) (hC a))

end MCWDClassification
