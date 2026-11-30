module
public import MCWDClassification.ThinSystemRegularNeighborhoods
public import MCWDClassification.AnnularEndpointConvergence
public import MCWDClassification.AnnularNontriviality
public import MCWDClassification.VanishingRegionPeriods
public import MCWDClassification.CyclicTranslationOrbits

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- The actual small deck returns in the constructed thin-system data
have nonzero translation parameters tending to zero in the same retained
harmonic coordinate. These are semiconjugacy parameters; identifying them
with periods in the varying full-disc conformal normalisations is separate. -/
theorem prop52_small_return_translation_parameters
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ s : ℕ → ℝ,
      (∀ n a, c (G (n + A.cutoff) ((A.deck n).val.val a)) =
        c (G (n + A.cutoff) a) + (s n : ℂ)) ∧
      Tendsto s atTop (𝓝 0) ∧ ∀ᶠ n in atTop, s n ≠ 0 := by
  let Gt : ℕ → unitDisc → unitDisc := fun n => G (n + A.cutoff)
  have hGt : TendstoLocallyUniformly Gt id atTop := by
    intro v hv a
    obtain ⟨S, hSa, hS⟩ := A.limit_identity v hv a
    exact ⟨S, hSa, (tendsto_add_atTop_nat A.cutoff).eventually hS⟩
  let E (n : ℕ) : H := A.hom (n + A.cutoff) (A.deck n)
  let s : ℕ → ℝ := fun n => translationParameter A.forward (E n).val
  have hshift (n : ℕ) (a : unitDisc) :
      c (Gt n ((A.deck n).val.val a)) = c (Gt n a) + (s n : ℂ) := by
    change c (G (n + A.cutoff) ((A.deck n).val.val a)) =
      c (G (n + A.cutoff) a) + (s n : ℂ)
    rw [A.equivariant]
    rw [← A.coordinate_eq, ← A.coordinate_eq]
    exact translationParameter_spec A.forward (E n).val (A.translations _ (E n).property) (Gt n a)
  have hq : TendstoLocallyUniformly (fun n a => c (Gt n a)) c atTop := by
    let : LocallyCompactSpace unitDisc := (isOpen_ball : IsOpen (ball (0 : ℂ) 1)).locallyCompactSpace
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    exact (annular_endpoint_coordinates_tendstoUniformlyOn Gt hGt (fun _ => 1)
      tendsto_const_nhds c c.continuous K hK).1
  have hsmall := moving_coordinate_shift_tendsto_zero (fun n a => c (Gt n a)) c hq
    discZero c.continuous.continuousAt (fun n => (A.deck n).val) A.deck_limit
  have hsval (n : ℕ) : (c (Gt n ((A.deck n).val.val discZero)) - c (Gt n discZero)).re = s n := by
    rw [hshift]
    simp
  have hs : Tendsto s atTop (𝓝 0) := hsmall.congr hsval
  let Ψ (n : ℕ) : discDeckGroup (P.cover (n + A.cutoff)) →* DiscAut :=
    H.toSubgroup.subtype.comp (A.hom (n + A.cutoff))
  have hne := eventually_limit_deck_image_ne_one (fun n => P.cover (n + A.cutoff)) Gt
    (fun n => A.holomorphic (n + A.cutoff)) hGt A.deck A.deck_limit
    (Eventually.of_forall A.deck_nonidentity) Ψ
    (fun n γ a => A.equivariant (n + A.cutoff) γ a)
  have hfi : InjOn A.forward (ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have h := congrArg A.inverse hab
    simpa only [A.left_inverse a ha, A.left_inverse b hb] using h
  refine ⟨s, hshift, hs, ?_⟩
  filter_upwards [hne] with n hn
  exact translationParameter_ne_zero H A.forward hfi A.translations (E n)
    (fun he => hn (congrArg Subtype.val he))

/-- Replacing a small return by its inverse when required gives positive
actual return shifts tending to zero. The sign choice is made at every
time; it does not assert a new global coordinate or a primitive period. -/
theorem prop52_oriented_small_return_parameters
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c) :
    ∃ (γ : ∀ n, discDeckGroup (P.cover (n + A.cutoff))) (t : ℕ → ℝ),
      (∀ n, γ n = A.deck n ∨ γ n = (A.deck n)⁻¹) ∧
      (∀ n, γ n ≠ 1) ∧ (∀ᶠ n in atTop, 0 < t n) ∧
      Tendsto t atTop (𝓝 0) ∧
      ∀ n a, c (G (n + A.cutoff) ((γ n).val.val a)) =
        c (G (n + A.cutoff) a) + (t n : ℂ) := by
  classical
  obtain ⟨s, hshift, hs, hne⟩ := A.prop52_small_return_translation_parameters
  let γ (n : ℕ) : discDeckGroup (P.cover (n + A.cutoff)) :=
    if 0 ≤ s n then A.deck n else (A.deck n)⁻¹
  let t : ℕ → ℝ := fun n => |s n|
  refine ⟨γ, t, ?_, ?_, hne.mono (fun n hn => abs_pos.mpr hn), by simpa [t] using hs.abs, ?_⟩
  · intro n
    by_cases hn : 0 ≤ s n
    · exact Or.inl (ite_eq_left hn)
    · exact Or.inr (ite_eq_right hn)
  · intro n
    by_cases hn : 0 ≤ s n
    · simpa only [γ, ite_eq_left hn] using A.deck_nonidentity n
    · simpa only [γ, ite_eq_right hn, inv_ne_one] using A.deck_nonidentity n
  · intro n a
    by_cases hn : 0 ≤ s n
    · simpa only [γ, ite_eq_left hn, t, abs_of_nonneg hn] using hshift n a
    · have hneg : s n < 0 := lt_of_not_ge hn
      have h := hshift n (((A.deck n)⁻¹).val.val a)
      have hinv : (A.deck n).val.val (((A.deck n)⁻¹).val.val a) = a :=
        (A.deck n).val.val.apply_symm_apply a
      rw [hinv] at h
      have hsub := eq_sub_of_add_eq h.symm
      simpa only [γ, ite_eq_right hn, t, abs_of_neg hneg, Complex.ofReal_neg,
        sub_eq_add_neg] using hsub

end MCWDClassification.PreferredDiscLift.AnnularCoordinateData