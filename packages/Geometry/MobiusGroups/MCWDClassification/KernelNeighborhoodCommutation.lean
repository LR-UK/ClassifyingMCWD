module
public import MCWDClassification.NilpotentStagesCommutation

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology
namespace MCWDClassification

/-- Finite kernel-conjugate stages eventually satisfy a supplied Zassenhaus
neighborhood property. Existence of such a neighborhood is not asserted. -/
theorem eventually_nilpotent_conjugateStage_of_neighborhood
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (ρLimit : A →* DiscAut)
    (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (hlim : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 (ρLimit a)))
    (hw : ρLimit w = 1) (U : Set DiscAut) (hU : U ∈ 𝓝 (1 : DiscAut))
    (hZ : ∀ T : Set DiscAut, T ⊆ U → DiscreteTopology (Subgroup.closure T) →
      Group.IsNilpotent (Subgroup.closure T)) (k : ℕ) :
    ∀ᶠ n in atTop, Group.IsNilpotent
      ((Subgroup.closure (finiteConjugateStage S w k : Set A)).map (ρ n)) := by
  filter_upwards [finiteConjugateStage_eventually_mem S w ρ ρLimit hlim hw k U hU] with n hn
  have hle : (Subgroup.closure (finiteConjugateStage S w k : Set A)).map (ρ n) ≤
      (H n).toSubgroup := by
    rintro x ⟨a, ha, rfl⟩
    exact hρ n ⟨a, rfl⟩
  have hd := discreteTopology_subgroup_of_le hle (hH n).1
  rw [MonoidHom.map_closure] at hd ⊢
  apply hZ _ _ hd
  rintro x ⟨a, ha, rfl⟩
  exact hn a ha

/-- In the Fuchsian setting, a nontrivial image of a limit-kernel word
forces eventual commutativity, conditional on the stated neighborhood input. -/
theorem eventually_commuting_images_of_kernel_neighborhood
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (hgen : Subgroup.closure (S : Set A) = ⊤)
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (ρLimit : A →* DiscAut)
    (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (hlim : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 (ρLimit a)))
    (hw : ρLimit w = 1) (hne : ∀ n, ρ n w ≠ 1)
    (U : Set DiscAut) (hU : U ∈ 𝓝 (1 : DiscAut))
    (hZ : ∀ T : Set DiscAut, T ⊆ U → DiscreteTopology (Subgroup.closure T) →
      Group.IsNilpotent (Subgroup.closure T)) :
    ∀ᶠ n in atTop, ∀ a b : A, Commute (ρ n a) (ρ n b) := by
  have h0 := eventually_nilpotent_conjugateStage_of_neighborhood S w H hH ρ ρLimit hρ hlim hw U hU hZ 0
  have h1 := eventually_nilpotent_conjugateStage_of_neighborhood S w H hH ρ ρLimit hρ hlim hw U hU hZ 1
  filter_upwards [h0, h1] with n hn0 hn1
  exact fuchsian_representation_commute_of_nilpotent_stages S w hgen (H n) (hH n)
    (ρ n) (hρ n) (hne n) 0 hn0 hn1

end MCWDClassification
