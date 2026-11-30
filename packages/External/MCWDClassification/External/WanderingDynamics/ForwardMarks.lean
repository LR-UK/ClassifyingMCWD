module
public import MCWDClassification.External.WanderingDynamics.MarkedSystem

@[expose] public section

open Set Filter
open scoped Topology

namespace WanderingDynamics

set_option autoImplicit false

/-- Enlarge prescribed finite markings by their earlier forward images. -/
def forwardMarks {E : Type*} (f : ℕ → E → E) (D : ℕ → Set E) : ℕ → Set E
  | 0 => D 0
  | n + 1 => D (n + 1) ∪ f n '' forwardMarks f D n

theorem subset_forwardMarks {E : Type*} (f : ℕ → E → E) (D : ℕ → Set E) (n : ℕ) :
    D n ⊆ forwardMarks f D n := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => exact subset_union_left

theorem finite_forwardMarks {E : Type*} (f : ℕ → E → E) (D : ℕ → Set E)
    (hD : ∀ n, (D n).Finite) (n : ℕ) : (forwardMarks f D n).Finite := by
  induction n with
  | zero => exact hD 0
  | succ n ih => exact (hD (n + 1)).union (ih.image (f n))

theorem forwardMarks_subset {E : Type*} (f : ℕ → E → E) (D K : ℕ → Set E)
    (hDK : ∀ n, D n ⊆ K n)
    (hf : ∀ n, MapsTo (f n) (K n) (K (n + 1))) (n : ℕ) :
    forwardMarks f D n ⊆ K n := by
  induction n with
  | zero => exact hDK 0
  | succ n ih =>
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact hDK (n + 1) hz
    · exact hf n (ih ha)

theorem mapsTo_forwardMarks {E : Type*} (f : ℕ → E → E) (D : ℕ → Set E) (n : ℕ) :
    MapsTo (f n) (forwardMarks f D n) (forwardMarks f D (n + 1)) := by
  intro z hz
  exact Or.inr ⟨z, hz, rfl⟩

/-- Every system of open holomorphic maps can be marked as needed for the
triangle theorem, while retaining arbitrary originally prescribed finite
marked sets. No critical-point or forward-marking hypothesis is added to
the input. -/
noncomputable def MarkedHolomorphicSystem.ofOpenMaps
    (K U : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n)) (hU : ∀ n, IsOpen (U n))
    (hKU : ∀ n, K n ⊆ U n) (f : ∀ n, U n → ℂ)
    (hf : ∀ n, FunctionTheory.IsHolomorphicFunctionOn (U n) (f n))
    (ho : ∀ n, IsOpenMap (f n))
    (hmaps : ∀ n z (hz : z ∈ K n), f n ⟨z, hKU n hz⟩ ∈ K (n + 1))
    (C : ℕ → Set ℂ) (hC : ∀ n, (C n).Finite) (hCK : ∀ n, C n ⊆ K n) :
    MarkedHolomorphicSystem := by
  let F : ℕ → ℂ → ℂ := fun n => FunctionTheory.domainExtension (f n)
  let D : ℕ → Set ℂ := fun n => C n ∪ {a ∈ K n | deriv (F n) a = 0}
  have hF : ∀ n, AnalyticOnNhd ℂ (F n) (U n) := fun n =>
    ((hf n).differentiableOn_extension (hU n)).analyticOnNhd (hU n)
  have hnc : ∀ n a, a ∈ K n → ¬ ∀ᶠ z in 𝓝 a, F n z = F n a := by
    intro n a ha
    have H := ((hf n).isOpenMap_iff_locally_nonconstant (hU n)).mp (ho n)
      ⟨a, hKU n ha⟩
    simpa only [F, FunctionTheory.domainExtension_apply (f n) a (hKU n ha)] using H
  have hD : ∀ n, (D n).Finite := fun n =>
    (hC n).union (FunctionTheory.finite_critical_points_of_locally_nonconstant
      (hK n) ((hF n).mono (hKU n)) (hnc n))
  have hDK : ∀ n, D n ⊆ K n := fun n z hz => hz.elim (fun H => hCK n H) (fun H => H.1)
  have hFmap : ∀ n, MapsTo (F n) (K n) (K (n + 1)) := by
    intro n z hz
    rw [show F n z = f n ⟨z, hKU n hz⟩ from
      FunctionTheory.domainExtension_apply (f n) z (hKU n hz)]
    exact hmaps n z hz
  let marks := forwardMarks F D
  have hmarks : ∀ n, marks n ⊆ K n := forwardMarks_subset F D K hDK hFmap
  exact {
    compactSet := K
    domain := U
    marks := marks
    isCompact := hK
    isOpen := hU
    compact_subset_domain := hKU
    map := f
    holomorphic := hf
    openMap := ho
    maps_compact := hmaps
    finite_marks := finite_forwardMarks F D hD
    marks_subset_compact := hmarks
    critical_marked := fun n z hz hc => subset_forwardMarks F D n (Or.inr ⟨hz, hc⟩)
    maps_marks := fun n z hz => by
      have H := mapsTo_forwardMarks F D n hz
      simpa only [F, FunctionTheory.domainExtension_apply (f n) z (hKU n (hmarks n hz))] using H
  }

/-- The augmentation preserves every originally requested marked point. -/
theorem MarkedHolomorphicSystem.original_marks_subset_ofOpenMaps
    (K U : ℕ → Set ℂ) (hK : ∀ n, IsCompact (K n)) (hU : ∀ n, IsOpen (U n))
    (hKU : ∀ n, K n ⊆ U n) (f : ∀ n, U n → ℂ)
    (hf : ∀ n, FunctionTheory.IsHolomorphicFunctionOn (U n) (f n))
    (ho : ∀ n, IsOpenMap (f n))
    (hmaps : ∀ n z (hz : z ∈ K n), f n ⟨z, hKU n hz⟩ ∈ K (n + 1))
    (C : ℕ → Set ℂ) (hC : ∀ n, (C n).Finite) (hCK : ∀ n, C n ⊆ K n)
    (n : ℕ) :
    C n ⊆ (MarkedHolomorphicSystem.ofOpenMaps K U hK hU hKU f hf ho hmaps C hC hCK).marks n := by
  intro z hz
  exact subset_forwardMarks _ _ n (Or.inl hz)

end WanderingDynamics
