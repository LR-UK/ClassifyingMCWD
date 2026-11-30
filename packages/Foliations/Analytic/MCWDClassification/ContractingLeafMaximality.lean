module
public import MCWDClassification.Sections.Section05Harmonic
public import MCWDClassification.FoliationDynamicsPredicates

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- The harmonic contraction criterion identifies connected contracting sets
with subsets of a single connected level component. -/
theorem connected_contracting_iff_subset_levelComponent
    (F : HyperbolicSystem) (u : F.U 0 → ℝ)
    (hu : ∀ x y, u x = u y ↔
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0))
    (A : Set (F.U 0)) (hA : IsPreconnected A) {a : F.U 0} (ha : a ∈ A) :
    (∀ x ∈ A, ∀ y ∈ A,
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)) ↔
      A ⊆ levelComponent u a := by
  constructor
  · intro h
    exact hA.subset_connectedComponentIn ha (fun x hx => (hu x a).mpr (h x hx a ha))
  · intro h x hx y hy
    apply (hu x y).mp
    exact (levelComponent_subset u a (h hx)).trans
      (levelComponent_subset u a (h hy)).symm

/-- Every contracting analytic foliation refines the harmonic level foliation.
This is one direction towards uniqueness, not an assertion that refinement
alone establishes equality of singular foliations. -/
theorem contracting_foliation_leaf_subset_levelComponent
    (F : HyperbolicSystem) (u : F.U 0 → ℝ)
    (hu : ∀ x y, u x = u y ↔
      Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0))
    (D : SingularAnalyticFoliation (F.U 0)) (hD : F.IsContractingFoliation D)
    (a : F.U 0) : D.leaf a ⊆ levelComponent u a :=
  (connected_contracting_iff_subset_levelComponent F u hu (D.leaf a)
    (D.connected a).isPreconnected (D.point_mem a)).mp
      (fun x hx y hy => hD a x y hx hy)

/-- The actual thin-system construction gives analytic leaves that are the
largest connected contracting sets through their points, at every time.
The construction and contraction criterion are those of Theorem 5.1. -/
theorem exists_maximal_connected_contracting_foliations
    (F : HyperbolicSystem) (hnc : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) :
    ∃ C : ∀ k, SingularAnalyticFoliation (F.U k),
      (∀ k a, MapsTo (F.map k) ((C k).leaf a)
        ((C (k + 1)).leaf (F.map k a))) ∧
      ∀ k, (F.shift k).IsContractingFoliation (C k) ∧
        ∀ (A : Set (F.U k)) (a : F.U k), IsPreconnected A → a ∈ A →
          ((∀ x ∈ A, ∀ y ∈ A,
            Tendsto (fun n => (F.shift k).orbitDistance n x y) atTop (𝓝 0)) ↔
            A ⊆ (C k).leaf a) := by
  obtain ⟨z, L, H, hg, u, C, hc, hlevels, hcontract, hrest⟩ :=
    theorem_5_1 F hnc hthin
  refine ⟨C, fun k => (hc k).2.2.2.2.2, fun k => ⟨hcontract k, ?_⟩⟩
  intro A a hA ha
  rw [(hc k).2.2.2.2.1 a]
  exact connected_contracting_iff_subset_levelComponent (F.shift k) (u k)
    (hlevels k) A hA ha

end MCWDClassification
