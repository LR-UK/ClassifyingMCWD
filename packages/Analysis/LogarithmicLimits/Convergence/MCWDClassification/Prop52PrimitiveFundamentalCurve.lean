module
public import MCWDClassification.Prop52PositiveRealLiftNorms
public import MCWDClassification.Prop52FundamentalCorrectionTranslations

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- The author's ACTUAL displacement-minimizing generator excludes every
smaller nonzero real deck shift in the SAME full coordinate. -/
theorem actual_real_deck_shift_lower_bound (C : Prop52FullCoordinateData A) :
    ∀ᶠ n in atTop, ∀ δ : discDeckGroup (P.cover (n + A.cutoff)), ∀ d : ℝ,
      (∀ a : unitDisc, C.coordinate n (δ.val.val a) = C.coordinate n a + (d : ℂ)) →
        d = 0 ∨ C.period n ≤ |d| := by
  filter_upwards [C.translation] with n hn
  have hγ0 : (C.generator n).val.val discZero = C.realLift n (C.period n) := by
    apply C.coordinate_disc_injective n
    change C.coordinate n ((C.generator n).val.val discZero) = C.coordinate n (C.realLift n (C.period n))
    rw [hn.2, realLift_coordinate]
    change C.coordinate n 0 + (C.period n : ℂ) = (C.period n : ℂ)
    rw [C.zero n, zero_add]
  have hpos (δ : discDeckGroup (P.cover (n + A.cutoff))) (d : ℝ)
      (hd : 0 < d) (hdt : d < C.period n)
      (hspec : ∀ a : unitDisc, C.coordinate n (δ.val.val a) = C.coordinate n a + (d : ℂ)) : False := by
    have hδne : δ ≠ 1 := by
      intro heq
      have h := hspec discZero
      rw [heq] at h
      change C.coordinate n 0 = C.coordinate n 0 + (d : ℂ) at h
      have hd0 : (d : ℂ) = 0 := by linear_combination -h
      exact hd.ne' (Complex.ofReal_eq_zero.mp hd0)
    have hδ0 : δ.val.val discZero = C.realLift n d := by
      apply C.coordinate_disc_injective n
      change C.coordinate n (δ.val.val discZero) = C.coordinate n (C.realLift n d)
      rw [hspec, realLift_coordinate]
      change C.coordinate n 0 + (d : ℂ) = (d : ℂ)
      rw [C.zero n, zero_add]
    have h := C.realLift_norm_strictMono_positive n d (C.period n) hd hdt
    rw [← hδ0, ← hγ0] at h
    exact (not_lt_of_ge (C.generator_minimum n δ hδne)) h
  intro δ d hspec
  by_cases hd : d = 0
  · exact Or.inl hd
  by_cases hbound : C.period n ≤ |d|
  · exact Or.inr hbound
  have habs : |d| < C.period n := lt_of_not_ge hbound
  rcases lt_or_gt_of_ne hd with hneg | hpositive
  · have hinv : ∀ a : unitDisc,
        C.coordinate n ((δ⁻¹).val.val a) = C.coordinate n a + ((-d : ℝ) : ℂ) := by
      intro a
      have h := hspec ((δ⁻¹).val.val a)
      change C.coordinate n (δ.val.val (δ.val.val.symm a)) =
        C.coordinate n ((δ⁻¹).val.val a) + (d : ℂ) at h
      rw [Homeomorph.apply_symm_apply] at h
      push_cast
      linear_combination -h
    exact False.elim (hpos δ⁻¹ (-d) (neg_pos.mpr hneg)
      (by simpa only [abs_of_neg hneg] using habs) hinv)
  · exact False.elim (hpos δ d hpositive
      (by simpa only [abs_of_pos hpositive] using habs) hspec)

/-- The real fundamental segment has no actual covering identifications
before its endpoint. Simplicity is derived from local commutation, three-point
rigidity and the source's minimizing generator; it is not an input. -/
theorem real_projection_injective_fundamental (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c) :
    ∀ᶠ n in atTop, InjOn (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s))
      (Ico (0 : ℝ) (C.period n)) := by
  filter_upwards [C.fundamental_corrections_are_real_translations hc,
    C.actual_real_deck_shift_lower_bound] with n hn hbound
  intro s hs r hr hsame
  obtain ⟨δ, hδ⟩ := exists_discDeckGroup_element (P.cover (n + A.cutoff))
    (C.realLift n s) (C.realLift n r) hsame
  have hspec := hn s ⟨hs.1, hs.2.le⟩ r ⟨hr.1, hr.2.le⟩ δ hδ
  rcases hbound δ (r - s) hspec with heq | hle
  · linarith
  · have hlt : |r - s| < C.period n := abs_lt.mpr ⟨by linarith [hs.2, hr.1], by linarith [hr.2, hs.1]⟩
    exact False.elim ((not_lt_of_ge hle) hlt)

/-- The same simplicity conclusion holds in the manuscript's actual plane
embedding, for the projected real axis in its positive period parameter. -/
theorem plane_projection_injective_fundamental (C : Prop52FullCoordinateData A)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) :
    ∀ᶠ n in atTop, InjOn (fun s : ℝ => C.projectedCoordinate N n (s : ℂ))
      (Ico (0 : ℝ) (C.period n)) := by
  filter_upwards [C.real_projection_injective_fundamental hc] with n hn
  have hpoint (s : ℝ) : C.projectedCoordinate N n (s : ℂ) =
      N.embedding (n + A.cutoff) ((P.cover (n + A.cutoff)).projection (C.realLift n s)) := by
    have h := C.projectedCoordinate_at_disc N n (C.realLift n s)
    rwa [realLift_coordinate] at h
  intro s hs r hr hsame
  apply hn hs hr
  apply (N.open_embedding (n + A.cutoff)).injective
  rwa [← hpoint s, ← hpoint r]

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

