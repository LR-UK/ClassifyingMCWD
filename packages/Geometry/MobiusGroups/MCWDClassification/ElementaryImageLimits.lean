module
public import MCWDClassification.ElementaryDiscData
public import MCWDClassification.CommutationLimits

@[expose] public section
open Set Filter Topology
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- Once the geometric alternatives are established for the image groups,
commutation passes to the algebraic limit. This does not assume or assert the
external theorem producing those alternatives. -/
theorem fuchsian_algebraic_limit_commute_of_elementaryData
    {A : Type*} [Group A]
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (ρLimit : A →* DiscAut)
    (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (hlim : ∀ w, Tendsto (fun n => ρ n w) atTop (𝓝 (ρLimit w)))
    (he : ∀ᶠ n in atTop, DiscElementaryData (ρ n).range) :
    ∀ u v : A, Commute (ρLimit u) (ρLimit v) := by
  intro u v
  apply commute_of_tendsto_eventually (hlim u) (hlim v)
  exact he.mono (fun n hn =>
    fuchsian_representation_elementaryData_commute (H n) (hH n) (ρ n) (hρ n) hn u v)

/-- In the torsion-free Fuchsian setting, a nontrivial image cannot fix even
one interior point. Thus explicit identity/elementary/fixed-point alternatives
reduce to the elementary case. Producing the alternatives remains external. -/
theorem eventually_elementaryData_of_fuchsian_alternatives
    {A : Type*} [Group A]
    (H : ℕ → ClosedSubgroup DiscAut) (hH : ∀ n, IsTorsionFreeFuchsian (H n))
    (ρ : ℕ → A →* DiscAut) (hρ : ∀ n, (ρ n).range ≤ (H n).toSubgroup)
    (w : A) (hne : ∀ n, ρ n w ≠ 1)
    (halt : ∀ᶠ n in atTop, ρ n w = 1 ∨ DiscElementaryData (ρ n).range ∨
      ∃ z : unitDisc, (ρ n w).val z = z) :
    ∀ᶠ n in atTop, DiscElementaryData (ρ n).range := by
  filter_upwards [halt] with n hn
  rcases hn with hn | hn | ⟨z, hz⟩
  · exact False.elim (hne n hn)
  · exact hn
  · let e : H n := ⟨ρ n w, hρ n ⟨w, rfl⟩⟩
    have he : e ≠ 1 := fun h => hne n (congrArg (fun x : H n => x.val) h)
    exact False.elim (fuchsian_fixed_point_free (H n) (hH n) e he z hz)

end MCWDClassification
