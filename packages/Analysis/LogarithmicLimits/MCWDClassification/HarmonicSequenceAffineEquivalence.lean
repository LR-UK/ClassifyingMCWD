module
public import MCWDClassification.NonconstantAffineLevels
public import MCWDClassification.Systems

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Two affine maps agreeing on a nonconstant real-valued function have the
same coefficients. -/
theorem affine_coefficients_unique_of_nonconstant {X : Type*} (u : X → ℝ)
    (hn : ∃ x y, u x ≠ u y) (a b c d : ℝ)
    (h : ∀ x, a * u x + b = c * u x + d) : a = c ∧ b = d := by
  obtain ⟨x, y, hxy⟩ := hn
  have hx := h x
  have hy := h y
  have hm : (a - c) * (u x - u y) = 0 := by nlinarith
  have hac : a = c := sub_eq_zero.mp
    ((mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hxy))
  exact ⟨hac, by rw [hac] at hx; linarith⟩

/-- The recursion of two nonconstant sequences forces their per-time affine
coefficients to be independent of time. No surjectivity of the maps is assumed. -/
theorem affine_sequence_coefficients_constant
    (X : ℕ → Type*) (f : ∀ n, X n → X (n + 1))
    (u v : ∀ n, X n → ℝ) (a b : ℕ → ℝ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hu : ∀ n x, u n x = u (n + 1) (f n x))
    (hv : ∀ n x, v n x = v (n + 1) (f n x))
    (hab : ∀ n x, v n x = a n * u n x + b n) :
    ∀ n, a n = a 0 ∧ b n = b 0 := by
  have hs : ∀ n, a n = a (n + 1) ∧ b n = b (n + 1) := by
    intro n
    apply affine_coefficients_unique_of_nonconstant (u n) (hn n)
    intro x
    calc
      a n * u n x + b n = v n x := (hab n x).symm
      _ = v (n + 1) (f n x) := hv n x
      _ = a (n + 1) * u (n + 1) (f n x) + b (n + 1) := hab _ _
      _ = a (n + 1) * u n x + b (n + 1) := by rw [← hu n x]
  intro n
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => exact ⟨(hs n).1.symm.trans ih.1, (hs n).2.symm.trans ih.2⟩

/--Source: source/MCWD.pdf.                     
                                                                            
                                                                            
                                                  -/
theorem harmonic_sequence_levels_iff_common_nonzero_affine
    (F : HyperbolicSystem) (p : ∀ n, DiscCover (F.U n))
    (u v : ∀ n, F.U n → ℝ)
    (hu : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hv : ∀ n, RiemannDynamics.MHarmonicOn (v n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hur : ∀ n x, u n x = u (n + 1) (F.map n x))
    (hvr : ∀ n x, v n x = v (n + 1) (F.map n x)) :
    (∀ n x y, u n x = u n y ↔ v n x = v n y) ↔
      ∃ a b : ℝ, a ≠ 0 ∧ ∀ n x, v n x = a * u n x + b := by
  constructor
  · intro hl
    have hex : ∀ n, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x, v n x = a * u n x + b :=
      fun n => (surface_harmonic_levels_iff_nonzero_affine
        (p n) (u n) (v n) (hu n) (hv n) (hn n)).mp (hl n)
    choose a b ha hab using hex
    have hc := affine_sequence_coefficients_constant F.U F.map u v a b hn hur hvr hab
    refine ⟨a 0, b 0, ha 0, ?_⟩
    intro n x
    simpa only [(hc n).1, (hc n).2] using hab n x
  · rintro ⟨a, b, ha, hab⟩ n
    exact levels_iff_of_nonzero_affine (u n) (v n) a b ha (hab n)

end MCWDClassification
