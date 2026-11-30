module
public import MCWDClassification.Prop52FullCoordinateFlows
public import MCWDClassification.Prop52FundamentalIdentifications

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Every actual deck identification on the small real fundamental segment
is the global real translation determined by its two parameters. Local
commutation is derived by the preceding actual shrinking-segment theorem;
the comparison uses the existing three-point Möbius rigidity. -/
theorem fundamental_corrections_are_real_translations
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) (C.period n), ∀ r ∈ Icc (0 : ℝ) (C.period n),
      ∀ δ : discDeckGroup (P.cover (n + A.cutoff)),
        δ.val.val (C.realLift n s) = C.realLift n r →
        ∀ a : unitDisc, C.coordinate n (δ.val.val a) = C.coordinate n a + ((r - s : ℝ) : ℂ) := by
  filter_upwards [C.fundamental_segment_identifications_commute hc, C.translation,
    C.realLift_translation] with n hn hshift hlift
  intro s hs r hr δ hrel
  let γ : DiscAut := (C.generator n).val
  have hδcomm : Commute δ.val γ := hn s hs r hr δ hrel
  obtain ⟨χ, hχ⟩ := C.exists_real_shift_automorphism n (r - s)
  have hχcomm : Commute χ γ := by
    change χ * γ = γ * χ
    apply Subtype.ext
    apply Homeomorph.ext
    intro a
    apply C.coordinate_disc_injective n
    change C.coordinate n (χ.val (γ.val a)) = C.coordinate n (γ.val (χ.val a))
    rw [hχ, hshift.2, hshift.2, hχ]
    ring
  have hδγ (a : unitDisc) : δ.val.val (γ.val a) = γ.val (δ.val.val a) := by
    exact congrArg (fun e : DiscAut => e.val a) hδcomm.eq
  have hχγ (a : unitDisc) : χ.val (γ.val a) = γ.val (χ.val a) := by
    exact congrArg (fun e : DiscAut => e.val a) hχcomm.eq
  have hχa : χ.val (C.realLift n s) = C.realLift n r := by
    apply C.coordinate_disc_injective n
    change C.coordinate n (χ.val (C.realLift n s)) = C.coordinate n (C.realLift n r)
    rw [hχ, realLift_coordinate, realLift_coordinate]
    push_cast
    ring
  have ha : δ.val.val (C.realLift n s) = χ.val (C.realLift n s) := hrel.trans hχa.symm
  have hnext (a : unitDisc) (ha : δ.val.val a = χ.val a) :
      δ.val.val (γ.val a) = χ.val (γ.val a) := by rw [hδγ, ha, ← hχγ]
  have hb : δ.val.val (C.realLift n (s + C.period n)) = χ.val (C.realLift n (s + C.period n)) := by
    rw [hlift.2 s]
    exact hnext _ ha
  have hd : δ.val.val (C.realLift n ((s + C.period n) + C.period n)) =
      χ.val (C.realLift n ((s + C.period n) + C.period n)) := by
    rw [hlift.2 (s + C.period n)]
    exact hnext _ hb
  have hab : C.realLift n s ≠ C.realLift n (s + C.period n) := by
    intro h
    have he := C.realLift_injective n h
    linarith [hshift.1]
  have had : C.realLift n s ≠ C.realLift n ((s + C.period n) + C.period n) := by
    intro h
    have he := C.realLift_injective n h
    linarith [hshift.1]
  have hbd : C.realLift n (s + C.period n) ≠ C.realLift n ((s + C.period n) + C.period n) := by
    intro h
    have he := C.realLift_injective n h
    linarith [hshift.1]
  have hδχ : δ.val = χ := MCWDClassification.prop52_discAut_eq_of_three_values δ.val χ
    (C.realLift n s) (C.realLift n (s + C.period n))
    (C.realLift n ((s + C.period n) + C.period n)) hab had hbd ha hb hd
  intro a
  rw [hδχ]
  exact hχ a

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
