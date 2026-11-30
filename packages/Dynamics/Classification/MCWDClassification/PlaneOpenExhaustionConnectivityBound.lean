module
public import MCWDClassification.SphereConnectivity
public import MCWDClassification.CompactComponentCofinality

@[expose] public section
open Set Function Topology
open scoped OnePoint
noncomputable section
namespace MCWDClassification

/-- An increasing open planar exhaustion bounds the ACTUAL complementary
sphere-component count, without a regularity-witness assumption. The
compact-complement intersection inequality is reused unchanged. -/
theorem sphereConnectivity_le_iSup_of_open_exhaustion
    (U : Set ℂ) (Ω : ℕ → Set ℂ) (ho : ∀ n, IsOpen (Ω n))
    (hm : Monotone Ω) (hunion : (⋃ n, Ω n) = U) :
    sphereConnectivity U ≤ ⨆ n, sphereConnectivity (Ω n) := by
  let C : ℕ → Set (OnePoint ℂ) := fun n => sphereComplement (Ω n)
  have hCm : Antitone C := fun _ _ h => compl_subset_compl.mpr (image_mono (hm h))
  have hCk (n : ℕ) : IsCompact (C n) :=
    (OnePoint.isOpen_image_coe.mpr (ho n)).isClosed_compl.isCompact
  have hInter : (⋂ n, C n) = sphereComplement U := by
    change (⋂ n, (((↑) : ℂ → OnePoint ℂ) '' Ω n)ᶜ) = sphereComplement U
    rw [←compl_iUnion,←image_iUnion,hunion]
    rfl
  have hh := component_card_intersection_le_iSup_of_antitone_compact C hCm hCk
  rw [hInter] at hh
  exact hh
end MCWDClassification
