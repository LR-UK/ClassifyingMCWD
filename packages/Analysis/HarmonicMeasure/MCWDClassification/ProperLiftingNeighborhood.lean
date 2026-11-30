module
public import MCWDClassification.SurfaceLiftingNeighborhood
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
open Set Function
open scoped Topology Manifold
namespace MCWDClassification

/-- Properness upgrades source-based curve lifting neighbourhoods to a
single target neighbourhood valid for every starting point above it. -/
theorem proper_target_lifting_neighborhood
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hp : IsProperMap f)
    (hlocal : ∀ a : X, ∃ (U : Set X) (V : Set Y),
      IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ f a ∈ V ∧
      ∀ (γ : C(ℝ, Y)) (t₀ : ℝ) (b : X), b ∈ U → (∀ t, γ t ∈ V) → γ t₀ = f b →
        ∃ η : C(ℝ, X), η t₀ = b ∧ (∀ t, η t ∈ U) ∧ ∀ t, f (η t) = γ t)
    (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ (γ : C(ℝ, Y)) (t₀ : ℝ) (a : X), (∀ t, γ t ∈ V) → γ t₀ = f a →
        ∃ η : C(ℝ, X), η t₀ = a ∧ ∀ t, f (η t) = γ t := by
  classical
  let K := f ⁻¹' {y}
  choose U V hU haU hV haV hl using (fun a : K => hlocal a.val)
  have hcover : K ⊆ ⋃ a : K, U a := by
    intro a ha
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, haU ⟨a, ha⟩⟩
  obtain ⟨s, hs⟩ := (hp.isCompact_preimage isCompact_singleton).elim_finite_subcover U hU hcover
  let O := ⋃ a ∈ s, U a
  let T := ⋂ a ∈ s, V a
  have hOo : IsOpen O := isOpen_iUnion (fun a => isOpen_iUnion (fun _ => hU a))
  have hTo : IsOpen T := isOpen_biInter_finset (fun a _ => hV a)
  have hclosed : IsClosed (f '' Oᶜ) := hp.isClosedMap _ hOo.isClosed_compl
  refine ⟨T ∩ (f '' Oᶜ)ᶜ, hTo.inter hclosed.isOpen_compl, ?_, ?_⟩
  · constructor
    · simp only [T, mem_iInter]
      intro a _
      have hay : f a.val = y := a.property
      exact hay ▸ haV a
    · rintro ⟨a, ha, hay⟩
      exact ha (hs (show a ∈ K from hay))
  · intro γ t₀ a hγ hγ0
    have haO : a ∈ O := by
      by_contra ha
      exact (hγ t₀).2 ⟨a, ha, hγ0.symm⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp haO
    obtain ⟨hbs, hab⟩ := mem_iUnion.mp hb
    obtain ⟨η, hη0, _, hη⟩ := hl b γ t₀ a hab
      (fun t => mem_iInter.mp (mem_iInter.mp (hγ t).1 b) hbs) hγ0
    exact ⟨η, hη0, hη⟩

/-- Proper open holomorphic surface maps have target neighbourhoods on
which every real curve lifts from every compatible preimage. -/
theorem proper_surface_target_lifting_neighborhood
    {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (ho : IsOpenMap f) (hp : IsProperMap f) (y : N) :
    ∃ V : Set N, IsOpen V ∧ y ∈ V ∧
      ∀ (γ : C(ℝ, N)) (t₀ : ℝ) (a : M), (∀ t, γ t ∈ V) → γ t₀ = f a →
        ∃ η : C(ℝ, M), η t₀ = a ∧ ∀ t, f (η t) = γ t := by
  apply proper_target_lifting_neighborhood f hp _ y
  intro a
  obtain ⟨U, V, _, hU, ha, hV, hfa, hl⟩ :=
    exists_surface_lifting_neighborhood f hf ho a univ isOpen_univ (mem_univ a)
  exact ⟨U, V, hU, ha, hV, hfa, hl⟩

/-- The uniform target-neighbourhood statement for a proper system map. -/
theorem PreferredDiscLift.proper_system_target_lifting_neighborhood
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (hp : IsProperMap (F.map n)) (y : F.U (n + 1)) :
    ∃ V : Set (F.U (n + 1)), IsOpen V ∧ y ∈ V ∧
      ∀ (γ : C(ℝ, F.U (n + 1))) (t₀ : ℝ) (a : F.U n),
        (∀ t, γ t ∈ V) → γ t₀ = F.map n a →
        ∃ η : C(ℝ, F.U n), η t₀ = a ∧ ∀ t, F.map n (η t) = γ t :=
  proper_surface_target_lifting_neighborhood (F.map n) (F.holomorphic n)
    (P.system_map_isOpenMap n) hp y

end MCWDClassification
