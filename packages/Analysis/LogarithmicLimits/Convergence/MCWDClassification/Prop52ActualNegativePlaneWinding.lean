module
public import MCWDClassification.Prop52ActualPositivePeriodOrientation
public import MCWDClassification.Prop52WindingStabilityReuse

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces unitInterval
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The author's actual positively parametrised real fundamental loop has
NEGATIVE plane orientation. Its winding number is derived as-1 from the
SAME global negative-exponential lift and the proved positive primitive sign. -/
theorem actual_fundamental_loop_winding_negative_one
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ γ : C(I, ℂ),
      (∀ s, γ s = C.projectedCoordinate N n ((C.period n*(s : ℝ) : ℝ) : ℂ)) →
      RiemannDynamics.windingNumber γ 0 = -1 := by
  filter_upwards [B.data,B.eventually_multiplier_one hc hu hrec hnon hD] with n hn hj
  obtain ⟨ht,_,_,hd,_,_,he0,hfac,_,_,hper⟩ := hn
  intro γ hγ
  have het : B.cover n (C.period n : ℂ) = (C.period n : ℂ) := by
    have hp := hper 0 (C.real_axis_mem_domain n 0)
    simpa only [zero_add,he0,hj,one_zsmul] using hp
  have hη : Continuous (fun s : I => B.cover n ((C.period n*(s : ℝ) : ℝ) : ℂ)) :=
    hd.continuousOn.comp_continuous
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val))
      (fun s => C.real_axis_mem_domain n _)
  let L : C(I, ℂ) := ⟨fun s => -Complex.I*B.cover n ((C.period n*(s : ℝ) : ℝ) : ℂ)*
      ((2*Real.pi/C.period n : ℝ) : ℂ),
    (continuous_const.mul hη).mul continuous_const⟩
  have hγE (s : I) : γ s = translationExp (C.period n)
      (-B.cover n ((C.period n*(s : ℝ) : ℝ) : ℂ)) :=
    (hγ s).trans (hfac _ (C.real_axis_mem_domain n _)).symm
  have hEt : translationExp (C.period n) (-(C.period n : ℂ)) = translationExp (C.period n) 0 :=
    (translationExp_eq_iff _ ht.ne' _ _).mpr ⟨-1,by simp⟩
  have hcl : γ 0 = γ 1 := by
    rw [hγE,hγE]
    simpa only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,
      Complex.ofReal_zero,he0,het,neg_zero] using hEt.symm
  have hne (s : I) : γ s ≠ 0 := by rw [hγE]; exact translationExp_ne_zero _ _
  apply windingNumber_eq_integer_of_log_lift_increment γ L hcl hne ?_ (-1) ?_
  · intro s
    change Complex.exp (L s) = γ s-0
    rw [sub_zero]
    change Complex.exp (-Complex.I*B.cover n ((C.period n*(s : ℝ) : ℝ) : ℂ)*
      ((2*Real.pi/C.period n : ℝ) : ℂ)) = γ s
    rw [←prop52_negative_exponential_eq]
    exact (hγE s).symm
  · change (-Complex.I*B.cover n ((C.period n*(1 : ℝ) : ℝ) : ℂ)*
      ((2*Real.pi/C.period n : ℝ) : ℂ))-
      (-Complex.I*B.cover n ((C.period n*(0 : ℝ) : ℝ) : ℂ)*
      ((2*Real.pi/C.period n : ℝ) : ℂ)) = _
    rw [mul_one,mul_zero,Complex.ofReal_zero,he0,het]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring
/-- A continuous representative of the ACTUAL fundamental loop exists and
has winding-1. This makes the preceding orientation claim nonvacuous. -/
theorem exists_actual_negative_fundamental_loop
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∃ γ : C(I, ℂ),
      (∀ s, γ s = C.projectedCoordinate N n ((C.period n*(s : ℝ) : ℝ) : ℂ)) ∧
      RiemannDynamics.windingNumber γ 0 = -1 := by
  filter_upwards [B.actual_fundamental_loop_winding_negative_one hc hu hrec hnon hD] with n hn
  let γ : C(I, ℂ) := ⟨fun s => N.embedding (n+A.cutoff)
      ((P.cover (n+A.cutoff)).projection (C.realLift n (C.period n*(s : ℝ)))),
    (N.holomorphic _).continuous.comp ((P.cover _).continuous.comp
      ((C.realLift n).continuous.comp (continuous_const.mul continuous_subtype_val)))⟩
  have hγ (s : I) : γ s = C.projectedCoordinate N n ((C.period n*(s : ℝ) : ℝ) : ℂ) := by
    have h := C.projectedCoordinate_at_disc N n (C.realLift n (C.period n*(s : ℝ)))
    rw [realLift_coordinate] at h
    exact h.symm
  exact ⟨γ,hγ,hn γ hγ⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
