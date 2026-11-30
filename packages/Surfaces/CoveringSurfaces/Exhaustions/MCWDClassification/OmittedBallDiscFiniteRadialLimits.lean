module
public import MCWDClassification.OmittedBallDiscExceptionalBoundaryNull
public import MCWDClassification.Section5BoundedFatou
@[expose] public section
noncomputable section
open Set Filter Metric Function Complex MeasureTheory
open scoped Topology Real ENNReal
namespace MCWDClassification

/-- An ACTUAL holomorphic disc map omitting a genuine plane ball has
FINITE plane radial limits almost everywhere. The bounded reciprocal's
Fatou limits exist, and the newly proved radial uniqueness excludes zero;
no boundary limit or exceptional-infinity nullity premise is imposed.
This is the single-point boundary ingredient for Tsuji's inner lift. -/
theorem omitted_ball_holomorphic_disc_finite_radial_limits_ae
    (p : ℂ → ℂ) (hp : DifferentiableOn ℂ p (ball 0 1))
    (a : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ ball (0 : ℂ) 1,δ ≤ ‖p z-a‖) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Ioc (0 : ℝ) (2*π)),∃ w : ℂ,
      Tendsto (fun r : ℝ => p (r*circleMap 0 1 θ)) (𝓝[<] 1) (𝓝 w) := by
  let g : ℂ → ℂ := fun z => (δ : ℂ)*(a-p z)⁻¹
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hne (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : a-p z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have hh : 0 < ‖a-p z‖ := by
      rw [norm_sub_rev]
      exact hδ.trans_le (hsep z hz)
    exact hh.ne'
  have hg : DifferentiableOn ℂ g (ball 0 1) := ((hp.const_sub a).inv hne).const_mul (δ : ℂ)
  have hg0 : ∀ z ∈ ball (0 : ℂ) 1,g z ≠ 0 :=
    fun z hz => mul_ne_zero hδc (inv_ne_zero (hne z hz))
  have hgb : ∀ z ∈ ball (0 : ℂ) 1,‖g z‖ ≤ 1 := by
    intro z hz
    change ‖(δ : ℂ)*(a-p z)⁻¹‖ ≤ 1
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ,norm_sub_rev,←div_eq_mul_inv]
    exact (div_le_one (hδ.trans_le (hsep z hz))).mpr (hsep z hz)
  have hFatou := ae_restrict_of_ae (s := Ioc (0 : ℝ) (2*π)) (bounded_holomorphic_radial_limits_ae g hg 1 (by norm_num) hgb)
  filter_upwards [hFatou,nonvanishing_unit_bounded_disc_radial_zero_null g hg hg0 hgb]
    with θ hθ hn
  obtain ⟨v,hvlim⟩ := hθ
  have hv : v ≠ 0 := fun he => hn (by simpa only [he] using hvlim)
  have hout : Tendsto (fun r : ℝ => a-(δ : ℂ)*(g (r*circleMap 0 1 θ))⁻¹)
      (𝓝[<] 1) (𝓝 (a-(δ : ℂ)*v⁻¹)) :=
    tendsto_const_nhds.sub ((hvlim.inv₀ hv).const_mul (δ : ℂ))
  have hval (z : ℂ) : a-(δ : ℂ)*(g z)⁻¹ = p z := by
    simp only [g,mul_inv_rev,inv_inv]
    field_simp [hδc]
    ring
  refine ⟨a-(δ : ℂ)*v⁻¹,?_⟩
  exact hout.congr' (.of_forall (fun r => hval _))

end MCWDClassification
