module
public import MCWDClassification.SurfacePerronMajorant
public import MCWDClassification.HarmonicSurfaceNoncompactness

@[expose] public section
open Set Topology InnerProductSpace
open scoped Manifold
namespace MCWDClassification
open RiemannDynamics

/-- A positive nonconstant harmonic function forces the exterior Perron
envelope to be strictly less than one somewhere. This supplies the strict
bound in the potential-theoretic Green-function existence argument. -/
theorem exists_compactSupportPerronEnvelope_lt_one
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [T2Space M] [ConnectedSpace M] [IsManifold 𝓘(ℂ) ω M]
    (u : M → ℝ) (hu : MHarmonicOn u univ)
    (hpos : ∀ x, 0 < u x) (hn : ∃ x y, u x ≠ u y)
    (K : Set M) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ y ∈ Kᶜ, compactSupportPerronEnvelope Kᶜ y < 1 := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr
    (fun x => (hu x (mem_univ x)).msubharmonicAt.continuousAt)
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hh : MHarmonicOn (fun x => u x / u a) univ := by
    intro x hx
    have hhx : HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := hu x hx
    have hscaled := hhx.const_smul (c := (u a)⁻¹)
    have heq : ((u a)⁻¹ • (u ∘ (chartAt ℂ x).symm)) =
        ((fun y => u y / u a) ∘ (chartAt ℂ x).symm) := by
      funext z
      simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq] at hscaled
    exact hscaled
  have hbound := compactSupportPerronEnvelope_le_harmonic K hne
    (fun x => u x / u a) hh (fun x => div_pos (hpos x) (hpos a))
    (fun x hx => (one_le_div (hpos a)).mpr (hmin hx))
  have hneg : MHarmonicOn (fun x => -u x) univ := fun x hx => (hu x hx).neg
  have hnneg : ∃ x y, -u x ≠ -u y := by
    obtain ⟨x, y, hxy⟩ := hn
    exact ⟨x, y, fun h => hxy (neg_injective h)⟩
  obtain ⟨y, hy⟩ := harmonic_no_global_maximum (fun x => -u x) hneg hnneg a
  have hya : u y < u a := neg_lt_neg_iff.mp hy
  have hyK : y ∈ Kᶜ := fun hyK => (not_lt_of_ge (hmin hyK)) hya
  exact ⟨y, hyK, (hbound y hyK).trans_lt ((div_lt_one (hpos a)).mpr hya)⟩

end MCWDClassification
