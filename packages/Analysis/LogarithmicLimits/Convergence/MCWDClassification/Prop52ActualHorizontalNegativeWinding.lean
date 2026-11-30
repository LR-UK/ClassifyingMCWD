module
public import MCWDClassification.Prop52ActualNegativePlaneWinding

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

/-- EVERY actual horizontal fundamental loop, including trimmed collar
boundaries, has negative winding. The exact global logarithmic lift yields
the same endpoint increment, so no new homotopy/orientation assumption is
introduced when the horizontal height changes. -/
theorem actual_horizontal_loop_winding_negative_one
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target, ∀ γ : C(I, ℂ),
      (∀ s, γ s = C.projectedCoordinate N n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))) →
      RiemannDynamics.windingNumber γ 0 = -1 := by
  filter_upwards [B.data,B.eventually_multiplier_one hc hu hrec hnon hD] with n hn hj
  obtain ⟨ht,_,_,hd,_,_,_,hfac,_,_,hper⟩ := hn
  intro ζ hζ γ hγ
  have he1 : B.cover n (ζ+(C.period n : ℂ)) = B.cover n ζ+(C.period n : ℂ) := by
    simpa only [hj,one_zsmul] using hper ζ hζ
  have hpath (s : I) : ζ+((C.period n*(s : ℝ) : ℝ) : ℂ) ∈ (C.planeChart n).target :=
    C.domain_add_real n (C.period n*(s : ℝ)) ζ hζ
  have hη : Continuous (fun s : I => B.cover n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))) :=
    hd.continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val))) hpath
  let L : C(I, ℂ) := ⟨fun s => -Complex.I*B.cover n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))*
      ((2*Real.pi/C.period n : ℝ) : ℂ),
    (continuous_const.mul hη).mul continuous_const⟩
  have hγE (s : I) : γ s = translationExp (C.period n)
      (-B.cover n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))) :=
    (hγ s).trans (hfac _ (hpath s)).symm
  have hEt : translationExp (C.period n) (-(B.cover n ζ+(C.period n : ℂ))) =
      translationExp (C.period n) (-B.cover n ζ) :=
    (translationExp_eq_iff _ ht.ne' _ _).mpr ⟨-1,by simp;ring⟩
  have hcl : γ 0 = γ 1 := by
    rw [hγE,hγE]
    simpa only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,
      Complex.ofReal_zero,add_zero,he1] using hEt.symm
  have hne (s : I) : γ s ≠ 0 := by rw [hγE]; exact translationExp_ne_zero _ _
  apply windingNumber_eq_integer_of_log_lift_increment γ L hcl hne ?_ (-1) ?_
  · intro s
    change Complex.exp (L s) = γ s-0
    rw [sub_zero]
    change Complex.exp (-Complex.I*B.cover n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))*
      ((2*Real.pi/C.period n : ℝ) : ℂ)) = γ s
    rw [←prop52_negative_exponential_eq]
    exact (hγE s).symm
  · change (-Complex.I*B.cover n (ζ+((C.period n*(1 : ℝ) : ℝ) : ℂ))*
      ((2*Real.pi/C.period n : ℝ) : ℂ))-
      (-Complex.I*B.cover n (ζ+((C.period n*(0 : ℝ) : ℝ) : ℂ))*
      ((2*Real.pi/C.period n : ℝ) : ℂ)) = _
    rw [mul_one,mul_zero,Complex.ofReal_zero,add_zero,he1]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
    ring

/-- Construct the actual negatively oriented continuous loop at EVERY
horizontal height, including heights that depend on the stage. -/
theorem exists_actual_negative_horizontal_loop
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target, ∃ γ : C(I, ℂ),
      (∀ s, γ s = C.projectedCoordinate N n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ))) ∧
      RiemannDynamics.windingNumber γ 0 = -1 := by
  filter_upwards [B.actual_horizontal_loop_winding_negative_one hc hu hrec hnon hD] with n hn
  intro ζ hζ
  have hpath (s : I) : ζ+((C.period n*(s : ℝ) : ℝ) : ℂ) ∈ (C.planeChart n).target :=
    C.domain_add_real n (C.period n*(s : ℝ)) ζ hζ
  let γ : C(I, ℂ) := ⟨fun s => C.projectedCoordinate N n (ζ+((C.period n*(s : ℝ) : ℝ) : ℂ)),
    (C.projectedCoordinate_mdifferentiableOn N n).continuousOn.comp_continuous
      (continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val))) hpath⟩
  exact ⟨γ,fun _ => rfl,hn ζ hζ γ (fun _ => rfl)⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
