module
public import MCWDClassification.Prop52ActualHorizontalNegativeWinding
public import MCWDClassification.Prop52PeriodicBandJordanCurves
public import MCWDClassification.Prop52WindingFilledHull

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

/-- Every actual horizontal periodic image encloses0 on its bounded side.
The actual negative-winding loop and its proved whole-image range identify
this side, including closed lower-collar boundary heights. -/
theorem eventually_horizontal_image_zero_boundedSide
    (B : ActualPrimitiveCoverFamily C N) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hnon : ¬ ∃ q : ℝ, ∀ x : F.U 0, u 0 x = q)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ᶠ n in atTop, ∀ ζ ∈ (C.planeChart n).target,
      (0 : ℂ) ∈ prop52BoundedSide
        (range (fun s : ℝ => C.projectedCoordinate N n (ζ+(s : ℂ)))) := by
  filter_upwards [B.exists_actual_negative_horizontal_loop hc hu hrec hnon hD,
    C.projectedCoordinate_periods N] with n hn hp
  intro ζ hζ
  let q : ℝ → ℂ := fun s => C.projectedCoordinate N n (ζ+(s : ℂ))
  have hq : Periodic q (C.period n) := by
    intro s
    change C.projectedCoordinate N n (ζ+((s+C.period n : ℝ) : ℂ)) = _
    rw [Complex.ofReal_add,←add_assoc]
    exact (hp.2 (ζ+(s : ℂ)) (C.domain_add_real n s ζ hζ)).2
  obtain ⟨γ,hγ,hw⟩ := hn ζ hζ
  have hfun : (γ : I → ℂ) = fun s : I => q (C.period n*(s : ℝ)) := funext hγ
  have hgrange : range γ = range q := by
    rw [hfun]
    exact prop52_periodic_unit_interval_range q (C.period n) hp.1 hq
  have hcl : γ 0 = γ 1 := by
    rw [hγ,hγ]
    simpa only [Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one,Complex.ofReal_zero,add_zero]
      using (hp.2 ζ hζ).2.symm
  have h0q : (0 : ℂ) ∉ range q := by
    rintro ⟨s,hs⟩
    exact C.projectedCoordinate_ne_zero N n _ hs
  have h0γ : (0 : ℂ) ∉ range γ := hgrange.symm ▸ h0q
  have hfill := prop52_mem_filledHull_of_winding_ne_zero γ hcl 0 h0γ (by rw [hw];norm_num)
  rw [hgrange] at hfill
  exact ⟨hfill,h0q⟩
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
