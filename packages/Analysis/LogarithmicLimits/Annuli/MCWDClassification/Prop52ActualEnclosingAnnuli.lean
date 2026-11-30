module
public import MCWDClassification.Prop52RetainedCoordinateSeedControl

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- The EXISTING Section4.7 conformal annuli, with diverging intrinsic
modulus, enclose the SAME actual real fundamental curves. Small-disc seed
containment and connectedness are derived from the retained maps. S is an
arbitrary compact retained rectangle containing c(0); it is not an assumed
annulus or modulus conclusion. -/
theorem exists_enclosing_annuli_for_actual_fundamental_curves
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (S : Set ℂ) (hS : IsCompact S) (hSc : Convex ℝ S) (hSΩ : S ⊆ A.domain)
    (a b l r : ℝ) (hab : a < b)
    (hrect : interior S = {w : ℂ | a < w.re ∧ w.re < b ∧ l < w.im ∧ w.im < r})
    (hlr : l < r) (h0S : c discZero ∈ interior S) :
    ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)),
      (∀ᶠ n in atTop, IsConnected (B n : Set (F.U (n + A.cutoff))) ∧
        (∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasConformalRoundAnnulusModel (B n) ρ) ∧
        F.orbit z (n + A.cutoff) ∈ B n ∧
        range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ⊆ B n ∧
        (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
          ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) ∧
      Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨R, hR, hR1, V, q, B, hVR, hdata, hmod⟩ :=
    A.exists_annulus_modulus_sequence_with_bounded_seeds hc u hu S hS hSc hSΩ a b l r hab hrect hlr
  have himage : ∀ᶠ n in atTop, (fun x => c (G (n + A.cutoff) x)) '' V n = interior S :=
    hdata.mono fun _ hn => hn.2.1
  obtain ⟨ε, hε, hεV⟩ := A.prop52_small_disc_in_bounded_full_coordinate_seeds V R hR hR1
    (fun n x hx => hVR n hx) (interior S) isOpen_interior h0S himage
  have hci : Injective c := by
    intro x y hxy
    apply Subtype.ext
    have h := congrArg A.inverse hxy
    rw [← A.coordinate_eq x, ← A.coordinate_eq y,
      A.left_inverse x x.property, A.left_inverse y y.property] at h
    exact h
  have hG : TendstoLocallyUniformly (fun n => G (n + A.cutoff)) id atTop := by
    intro v hv x
    obtain ⟨s, hsx, hs⟩ := A.limit_identity v hv x
    exact ⟨s, hsx, (tendsto_add_atTop_nat A.cutoff).eventually hs⟩
  let K : Set unitDisc := {x | ‖(x : ℂ)‖ ≤ R}
  have hK : IsCompact K := isCompact_disc_norm_sublevel R hR1
  have hinj := eventually_disc_map_injOn_compact (fun n => G (n + A.cutoff))
    (fun n => A.holomorphic (n + A.cutoff)) hG K hK
  refine ⟨B, ?_, hmod⟩
  filter_upwards [hdata, hεV, hinj, C.realLift_fundamental_small hc ε hε,
    C.realLift_translation] with n hn hsmall hGn hreal hperiod
  obtain ⟨hq, him, hB, hconn, hmodel⟩ := hn
  let Q : unitDisc → ℂ := fun x => c (G (n + A.cutoff) x)
  have hQcont : Continuous Q := c.continuous.comp (A.holomorphic (n + A.cutoff)).continuous
  have hQi : InjOn Q K := fun x hx y hy hxy => hGn hx hy (hci hxy)
  have hVK : V n ⊆ K := by
    intro x hx
    change ‖(x : ℂ)‖ ≤ R
    exact (hVR n hx).le
  have hSK : interior S ⊆ Q '' K := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := him.symm.subset hw
    exact ⟨x, hVK hx, rfl⟩
  have hVeq : K ∩ Q ⁻¹' interior S = V n := by
    apply Subset.antisymm
    · rintro x ⟨hxK, hxS⟩
      obtain ⟨y, hy, hyx⟩ := him.symm.subset hxS
      have heq : y = x := hQi (hVK hy) hxK hyx
      exact heq ▸ hy
    · intro x hx
      exact ⟨hVK hx, him.subset ⟨x, hx, rfl⟩⟩
  have hVc : IsPreconnected (V n) := by
    rw [← hVeq]
    exact isPreconnected_compact_restricted_preimage Q K hK hQcont.continuousOn hQi
      (interior S) hSc.interior.isPreconnected hSK
  have hProj : (P.cover (n + A.cutoff)).projection '' V n ⊆ B n := by
    rw [hB]
    apply (hVc.image _ (P.cover (n + A.cutoff)).continuous.continuousOn).subset_connectedComponentIn
      ⟨q n, hq, rfl⟩
    rintro y ⟨x, hx, rfl⟩
    have hheight := him.subset ⟨x, hx, rfl⟩
    rw [hrect] at hheight
    change u (n + A.cutoff) ((P.cover (n + A.cutoff)).projection x) ∈ Ioo l r
    rw [hu]
    exact ⟨hheight.2.2.1, hheight.2.2.2⟩
  have hper : Periodic (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) (C.period n) := by
    intro s
    change (P.cover (n + A.cutoff)).projection (C.realLift n (s + C.period n)) = _
    rw [hperiod.2 s]
    exact (C.generator n).property (C.realLift n s)
  have hqr : (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ''
      Icc (0 : ℝ) (C.period n) =
      range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) := by
    simpa only [zero_add] using hper.image_Icc hperiod.1 0
  have hcurve : range (fun s : ℝ => (P.cover (n + A.cutoff)).projection (C.realLift n s)) ⊆ B n := by
    rw [← hqr]
    rintro y ⟨s, hs, rfl⟩
    exact hProj ⟨C.realLift n s, hsmall _ (hreal s hs), rfl⟩
  have hbase : F.orbit z (n + A.cutoff) ∈ B n := by
    have h := hcurve (mem_range_self 0)
    change F.orbit z (n + A.cutoff) ∈ (B n : Set (F.U (n + A.cutoff)))
    simpa only [realLift_zero, P.cover_zero] using h
  refine ⟨hconn, hmodel, hbase, hcurve, ?_⟩
  have hb := hbase
  change F.orbit z (n + A.cutoff) ∈ (B n : Set (F.U (n + A.cutoff))) at hb
  rw [hB] at hb
  exact hB.trans (connectedComponentIn_eq hb)

end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData





