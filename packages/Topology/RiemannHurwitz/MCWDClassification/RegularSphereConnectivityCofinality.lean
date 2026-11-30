module
public import MCWDClassification.CompactComponentCofinality
public import MCWDClassification.JordanHoleSphereWitnesses

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped OnePoint
namespace MCWDClassification

/-- Connectivity cofinality for an actual increasing open planar
exhaustion with outside-domain complementary-component witnesses. This
covers both finite and infinite connectivity using the actual sphere
complements. Construction, boundary regularity and critical-value
avoidance of the exhaustion remain separate geometric obligations. -/
theorem sphereConnectivity_eq_iSup_of_regular_open_exhaustion
    {G : Set ℂ} (Ω : ℕ → Set ℂ) (hopen : ∀ n, IsOpen (Ω n))
    (hmono : Monotone Ω) (hunion : (⋃ n, Ω n) = G)
    (hregular : ∀ n x, x ∈ sphereComplement (Ω n) →
      ∃ y ∈ sphereComplement G, y ∈ connectedComponentIn (sphereComplement (Ω n)) x) :
    sphereConnectivity G = ⨆ n, sphereConnectivity (Ω n) := by
  let C : ℕ → Set (OnePoint ℂ) := fun n => sphereComplement (Ω n)
  have hCm : Antitone C := fun _ _ h => compl_subset_compl.mpr (image_mono (hmono h))
  have hCc (n : ℕ) : IsCompact (C n) :=
    (OnePoint.isOpen_image_coe.mpr (hopen n)).isClosed_compl.isCompact
  have hInter : (⋂ n, C n) = sphereComplement G := by
    change (⋂ n, (((↑) : ℂ → OnePoint ℂ) '' Ω n)ᶜ) = sphereComplement G
    rw [← compl_iUnion, ← image_iUnion, hunion]
    rfl
  have heq := component_card_intersection_eq_iSup_of_regular_compact C hCm hCc
    (fun n x hx => by
      obtain ⟨y, hy, hyC⟩ := hregular n x hx
      exact ⟨y, hInter.symm ▸ hy, hyC⟩)
  rw [hInter] at heq
  exact heq

end MCWDClassification
