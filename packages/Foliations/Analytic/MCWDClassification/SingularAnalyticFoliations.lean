module
public import MCWDClassification.LocalLevelGerms
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Restricting a global level component and taking its component at x
agrees with first restricting the level and then taking the component.
Thus the local plaque relation is proved, not assumed. -/
theorem local_component_levelComponent
    {X Y : Type*} [TopologicalSpace X] (u : X → Y) (V : Set X) (x : X) (hx : x ∈ V) :
    connectedComponentIn (levelComponent u x ∩ V) x =
      connectedComponentIn ({y | u y = u x} ∩ V) x := by
  apply Subset.antisymm
  · exact connectedComponentIn_mono x (inter_subset_inter_left V (levelComponent_subset u x))
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    · exact mem_connectedComponentIn ⟨rfl, hx⟩
    · intro y hy
      exact ⟨connectedComponentIn_mono x inter_subset_left hy,
        (connectedComponentIn_subset _ _ hy).2⟩

/-- The analytic singular foliations described at manuscript line 249:
a partition into connected leaves, with local connected plaques given by
horizontal-line preimages under holomorphic functions with nonconstant
germs. Critical points are permitted; no regularity of the derivative is
assumed. Local plaques account for leaves re-entering a neighbourhood. -/
structure SingularAnalyticFoliation (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] where
  leaf : M → Set M
  point_mem : ∀ x, x ∈ leaf x
  connected : ∀ x, IsConnected (leaf x)
  leaf_eq : ∀ x y, y ∈ leaf x → leaf x = leaf y
  local_model : ∀ x, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ x ∈ V ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
    (∀ y ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 y] (fun _ => c)) ∧
    ∀ y ∈ V, connectedComponentIn (leaf y ∩ V) y =
      connectedComponentIn ({w | (q w).im = (q y).im} ∩ V) y

/-- Nonconstant local holomorphic potentials produce the analytic singular
foliation by connected level components. -/
def levelComponentFoliation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ)
    (hmodels : ∀ x, ∃ (V : Set M) (q : M → ℂ), IsOpen V ∧ x ∈ V ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) q V ∧
      (∀ y ∈ V, ¬ ∃ c : ℂ, q =ᶠ[𝓝 y] (fun _ => c)) ∧
      ∀ y ∈ V, u y = (q y).im) : SingularAnalyticFoliation M where
  leaf := levelComponent u
  point_mem := mem_levelComponent u
  connected := isConnected_levelComponent u
  leaf_eq := fun _ _ hy => levelComponent_eq_of_mem u hy
  local_model := by
    intro x
    obtain ⟨V, q, hVo, hx, hq, hqn, hread⟩ := hmodels x
    refine ⟨V, q, hVo, hx, hq, hqn, ?_⟩
    intro y hy
    rw [local_component_levelComponent u V y hy]
    apply congrArg (fun S => connectedComponentIn S y)
    ext w
    constructor
    · rintro ⟨heq, hw⟩
      exact ⟨by simpa only [mem_ofPred_eq, hread w hw, hread y hy] using heq, hw⟩
    · rintro ⟨heq, hw⟩
      exact ⟨by simpa only [mem_ofPred_eq, hread w hw, hread y hy] using heq, hw⟩

/-- The cover construction gives an analytic singular foliation whose
leaves are exactly the connected components of the descended levels. -/
theorem exists_foliation_of_cover_imaginary_descent
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (h : unitDisc → ℂ)
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hn : ¬ ∃ c : ℂ, ∀ x, h x = c)
    (u : M → ℝ) (hu : ∀ x, u (p.projection x) = (h x).im) :
    ∃ C : SingularAnalyticFoliation M, ∀ x, C.leaf x = levelComponent u x := by
  exact ⟨levelComponentFoliation u
    (exists_local_holomorphic_level_model_germs p h hh hn u hu), fun _ => rfl⟩

/-- Analytic foliation and harmonic coordinate obtained together from the
translation model, with no foliation existence hypothesis. -/
theorem exists_harmonic_translation_coordinate_foliation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : DiscCover M) (H : ClosedSubgroup DiscAut)
    (φ : C(unitDisc, ℂ)) (G : C(unitDisc, unitDisc))
    (hφhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφinj : Injective φ)
    (hGhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hGn : ¬ ∃ a : unitDisc, ∀ x, G x = a)
    (Ψ : discDeckGroup p →* H)
    (hG : ∀ γ x, G (γ.val.val x) = (Ψ γ).val.val (G x))
    (hφ : ∀ γ : H, ∃ t : ℝ, ∀ x, φ (γ.val.val x) = φ x + (t : ℂ)) :
    ∃ (u : C(M, ℝ)) (C : SingularAnalyticFoliation M),
      (∀ x, u (p.projection x) = (φ (G x)).im) ∧
      RiemannDynamics.MHarmonicOn u univ ∧
      ∀ x, C.leaf x = levelComponent (u : M → ℝ) x := by
  obtain ⟨u, hu, hh⟩ := exists_harmonic_translation_coordinate p H φ G hφhol hGhol Ψ hG hφ
  obtain ⟨C, hC⟩ := exists_foliation_of_cover_imaginary_descent p (φ ∘ G)
    (hφhol.comp hGhol) (coordinate_comp_nonconstant φ hφinj G hGn) u hu
  exact ⟨u, C, hu, hh, hC⟩

end MCWDClassification
