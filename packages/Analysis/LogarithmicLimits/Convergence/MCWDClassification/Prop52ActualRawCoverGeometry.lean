module
public import MCWDClassification.Prop52ActualPrimitiveCoverFamilies

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    {C : Prop52FullCoordinateData A} {N : Prop52NormalizedPlaneData F z u D}

/-- The actual ambient inverse-cover maps pulled back by the SAME full
coordinates to the fixed unit disc. -/
def raw (B : ActualPrimitiveCoverFamily C N) (n : ℕ) (a : ℂ) : ℂ :=
  B.cover n (C.coordinate n a)

/-- Actual pulled-back cover maps are eventually holomorphic on the whole
disc and fix0. No normality or local univalence is assumed. -/
theorem raw_eventually_holomorphic_and_zero (B : ActualPrimitiveCoverFamily C N) :
    ∀ᶠ n in atTop, DifferentiableOn ℂ (B.raw n) (ball (0 : ℂ) 1) ∧ B.raw n 0 = 0 := by
  filter_upwards [B.data] with n hn
  obtain ⟨_,_,_,hd,_,_,he0,_⟩ := hn
  have hmap : MapsTo (C.coordinate n) (ball (0 : ℂ) 1) (C.planeChart n).target := by
    intro a ha
    simpa only [planeChart_apply] using (C.planeChart n).map_source (by simpa only [planeChart_source] using ha)
  refine ⟨hd.comp (C.analytic n).differentiableOn hmap,?_⟩
  dsimp only [raw]
  rw [C.zero n,he0]

/-- Every closed subdisc is eventually in the actual univalent cover
component, by the previously proved moving maximal-round kernel geometry. -/
theorem raw_eventually_injective_on_closed_subdisc (B : ActualPrimitiveCoverFamily C N)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (r : ℝ) (hr : r < 1) :
    ∀ᶠ n in atTop, InjOn (B.raw n) (closedBall (0 : ℂ) r) := by
  have hKU : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    fun a ha => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp ha).trans_lt hr)
  have hmaps := C.eventually_compact_disc_coordinates_in_maximalRoundPreimage
    hc u hu D hD N (closedBall 0 r) (isCompact_closedBall 0 r) hKU
  filter_upwards [B.data,hmaps] with n hn hm
  have hs := hn.2.1
  intro a ha b hb hab
  have heq : C.coordinate n a = C.coordinate n b :=
    (B.cover n).injOn (hs.symm ▸ hm ha) (hs.symm ▸ hm hb) hab
  exact C.injective n (hKU ha) (hKU hb) heq

/-- The actual small-period anchors have image norm exactly that SAME
positive period. Primitive signs are proved by the actual deck-root theorem. -/
theorem raw_period_anchor_norm (B : ActualPrimitiveCoverFamily C N) :
    ∀ᶠ n in atTop, 0 < C.period n ∧
      ‖B.raw n (C.realLift n (C.period n))‖ = C.period n := by
  filter_upwards [B.data] with n hn
  obtain ⟨ht,_,_,_,_,_,he0,_,_,hj,hper⟩ := hn
  have h0 : (0 : ℂ) ∈ (C.planeChart n).target := C.real_axis_mem_domain n 0
  have hp := hper 0 h0
  rw [he0,zero_add,zero_add] at hp
  dsimp only [raw]
  rw [realLift_coordinate,hp]
  refine ⟨ht,?_⟩
  rcases hj with hj | hj
  · rw [hj,one_zsmul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  · rw [hj,neg_one_zsmul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ht]
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData.ActualPrimitiveCoverFamily
