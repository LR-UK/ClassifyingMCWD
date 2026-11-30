module
public import MCWDClassification.FuchsianCommutingNeighborhood
public import MCWDClassification.GeometricNeighborhoodCommutation

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Direct Mobius neighbourhood commutation supplies the kernel argument,
without an assumed general nilpotence theorem. -/
theorem eventually_commuting_images_of_small_kernel
    {A : Type*} [Group A] [DecidableEq A] (S : Finset A) (w : A)
    (hgen : Subgroup.closure (S : Set A) = ⊤)
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (ρLimit : A →* DiscAut)
    (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (hlim : ∀ a, Tendsto (fun n => ρ n a) atTop (𝓝 (ρLimit a)))
    (hw : ρLimit w = 1) (hne : ∀ n, ρ n w ≠ 1) :
    ∀ᶠ n in atTop, ∀ a b : A, Commute (ρ n a) (ρ n b) := by
  obtain ⟨V, hV, hc⟩ := exists_fuchsian_commuting_neighborhood
  have hwV : ∀ᶠ n in atTop, ρ n w ∈ V := by
    apply (hlim w).eventually
    change V ∈ 𝓝 (ρLimit w)
    rw [hw]
    exact hV
  have hconj : ∀ᶠ n in atTop, ∀ a ∈ S, (ρ n a)⁻¹ * ρ n w * ρ n a ∈ V := by
    apply (eventually_all_finset S).mpr
    intro a ha
    have ht := ((hlim a).inv.mul (hlim w)).mul (hlim a)
    have ht' : Tendsto (fun n => (ρ n a)⁻¹ * ρ n w * ρ n a) atTop (𝓝 1) := by
      simpa only [hw, mul_one, inv_mul_cancel] using ht
    exact ht'.eventually hV
  filter_upwards [hwV, hconj] with n hn hcj
  apply fuchsian_representation_commute_of_generator_conjugates (S : Set A) hgen
    (H n) (hH n) (ρ n) (hρ n) w (hne n)
  intro a ha
  apply hc (H n) (hH n) _ (hρ n ⟨w, rfl⟩) _ ?_ hn (hcj a ha)
  exact (H n).mul_mem ((H n).mul_mem ((H n).inv_mem (hρ n ⟨a, rfl⟩))
    (hρ n ⟨w, rfl⟩)) (hρ n ⟨a, rfl⟩)

/-- The small-element geometric-limit commutation conclusion with its
local Mobius input proved, rather than assumed. -/
theorem geometric_limit_commute_of_small_elements
    (H : ℕ → ClosedSubgroup DiscAut) (D : Set DiscAut)
    (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (hlim : EventuallyGeometricallyConverges (fun n => (H n : Set DiscAut)) D)
    (g : ∀ n, H n) (hg : ∀ n, g n ≠ 1)
    (ht : Tendsto (fun n => (g n : DiscAut)) atTop (𝓝 1))
    (a b : DiscAut) (ha : a ∈ D) (hb : b ∈ D) : Commute a b := by
  classical
  obtain ⟨ρ, ρLimit, hconv, hrange, _, _, hne, hw, ha', hb'⟩ :=
    fuchsian_three_generator_representations H D hH hlim g hg ht a b ha hb
  obtain ⟨S, _, hgen⟩ := exists_finite_symmetric_generators (A := FreeGroup (Fin 3))
  have hc := eventually_commuting_images_of_small_kernel S (FreeGroup.of 0)
    hgen H hH ρ ρLimit hrange hconv hw hne
  have hab := commute_of_tendsto_eventually (hconv (FreeGroup.of 1))
    (hconv (FreeGroup.of 2)) (hc.mono (fun n hn => hn _ _))
  simpa only [ha', hb'] using hab

end MCWDClassification

