module
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A genuine source parametrization and retained target inverse coordinate
identify parameter fibres with ACTUAL source-point fibres, by a constructed
image bijection. No fibre-cardinality correspondence is assumed. -/
theorem parameter_fibre_encard_eq_actual_source_fibre
    {X : Type*} (γ : ℝ → X) (F : X → ℂ) (h : ℝ → ℝ) (S : Set ℝ)
    (hγ : InjOn γ S) (e : OpenPartialHomeomorph ℂ ℂ)
    (hsource : ∀ t ∈ S, F (γ t) ∈ e.source)
    (hcoords : ∀ t ∈ S, e (F (γ t)) = (h t : ℂ)*Complex.I)
    (y : ℝ) (hy : (y : ℂ)*Complex.I ∈ e.target) :
    {t ∈ S | h t = y}.encard =
      {z ∈ γ '' S | F z = e.symm ((y : ℂ)*Complex.I)}.encard := by
  have heq : γ '' {t ∈ S | h t = y} =
      {z ∈ γ '' S | F z = e.symm ((y : ℂ)*Complex.I)} := by
    ext z
    constructor
    · rintro ⟨t, ⟨ht, hty⟩, rfl⟩
      refine ⟨mem_image_of_mem γ ht, ?_⟩
      rw [← hty, ← hcoords t ht, e.left_inv (hsource t ht)]
    · rintro ⟨⟨t, ht, rfl⟩, hFy⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      have hh : (h t : ℂ)*Complex.I = (y : ℂ)*Complex.I := by
        rw [← hcoords t ht, hFy, e.right_inv hy]
      simpa using congrArg Complex.im hh
  have hi : InjOn γ {t ∈ S | h t = y} := hγ.mono inter_subset_left
  exact hi.encard_image.symm.trans (congrArg Set.encard heq)

/-- On the ORIGINAL angular fundamental interval, parameter multiplicity
is exactly actual source-circle point multiplicity. Source injectivity is
Mathlib's actual circleMap theorem; target coordinates give the fibre
correspondence above. -/
theorem circle_parameter_fibre_encard_eq_actual_source_fibre
    (c : ℂ) {R : ℝ} (hR : 0 < R) (F : ℂ → ℂ) (S : Set ℝ)
    (hS : S ⊆ Ioo (-Real.pi) Real.pi)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hsource : ∀ t ∈ S, F (circleMap c R t) ∈ e.source)
    (haxis : ∀ t ∈ S, (e (F (circleMap c R t))).re = 0)
    (y : ℝ) (hy : (y : ℂ)*Complex.I ∈ e.target) :
    {t ∈ S | (e (F (circleMap c R t))).im = y}.encard =
      {z ∈ circleMap c R '' S | F z = e.symm ((y : ℂ)*Complex.I)}.encard := by
  have hi : InjOn (circleMap c R) (Ico (-Real.pi) Real.pi) :=
    injOn_circleMap_of_abs_sub_le' hR.ne' (by linarith)
  apply parameter_fibre_encard_eq_actual_source_fibre (circleMap c R) F
    (fun t => (e (F (circleMap c R t))).im) S
    (hi.mono (hS.trans Ioo_subset_Ico_self)) e hsource ?_ y hy
  intro t ht
  apply Complex.ext <;> simp [haxis t ht]

end MCWDClassification

