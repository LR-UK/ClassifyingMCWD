module
public import MCWDClassification.HarmonicUnionRange
public import MCWDClassification.PreferredLiftSystem
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The author's union-range argument applied to the actual descended
imaginary coordinates and limit maps approaching the identity. -/
theorem descended_imaginary_union_range
    (F : HyperbolicSystem) (p : ∀ n, DiscCover (F.U n))
    (G : ℕ → unitDisc → unitDisc) (hG : ∀ n, Continuous (G n))
    (ht : TendstoLocallyUniformly G id atTop)
    (φ : C(unitDisc, ℂ)) (ho : IsOpen (range (fun x => (φ x).im)))
    (u : ∀ n, F.U n → ℝ)
    (hu : ∀ n x, u n ((p n).projection x) = (φ (G n x)).im) :
    (⋃ n, range (u n)) = range (fun x => (φ x).im) := by
  let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
  rw [iUnion_range_eq_of_surjective_descent F.U unitDisc
    (fun n => (p n).projection) (fun n => (p n).surjective) u
    (fun n x => (φ (G n x)).im) hu]
  apply iUnion_range_eq_of_pointwise_limit_open_range
    (fun n x => (φ (G n x)).im) (fun x => (φ x).im)
    (fun n => Complex.continuous_im.comp (φ.continuous.comp (hG n))) ho
  · intro x
    exact (Complex.continuous_im.comp φ.continuous).continuousAt.tendsto.comp
      ((tendstoLocallyUniformlyOn_univ.mpr ht).tendsto_at (mem_univ x))
  · intro n y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨G n x, rfl⟩

/-- An onto half-plane coordinate has precisely the positive imaginary range. -/
theorem imaginary_range_halfPlane (φ : unitDisc → ℂ)
    (hφ : range φ = translationHalfPlane) :
    range (fun x => (φ x).im) = Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx := hφ ▸ mem_range_self (f := φ) x
    exact hx
  · intro hy
    have hz : (y : ℂ) * Complex.I ∈ translationHalfPlane := by
      simpa [translationHalfPlane] using hy
    obtain ⟨x, hx⟩ := hφ.symm ▸ hz
    exact ⟨x, by simp [hx]⟩

/-- An onto strip coordinate has precisely the open interval of imaginary values. -/
theorem imaginary_range_strip (φ : unitDisc → ℂ) (height : ℝ)
    (hφ : range φ = translationStrip height) :
    range (fun x => (φ x).im) = Ioo (0 : ℝ) height := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx := hφ ▸ mem_range_self (f := φ) x
    exact hx
  · intro hy
    have hz : (y : ℂ) * Complex.I ∈ translationStrip height := by
      simpa [translationStrip] using hy
    obtain ⟨x, hx⟩ := hφ.symm ▸ hz
    exact ⟨x, by simp [hx]⟩

end MCWDClassification
