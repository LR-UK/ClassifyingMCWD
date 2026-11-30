module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Module.Cardinality
@[expose] public section
noncomputable section
open Set Function Filter Metric
open scoped Topology
namespace MCWDClassification
/-- Distinct actual local inverse sections stay distinct on ONE derived
neighbourhood. Their constructed source values inject into every inward
fibre. This is finite branch geometry, not a fibre-count premise. -/
theorem finite_local_sections_eventual_fibre_encard_lower
    {α : Type*} [Fintype α] {f : ℂ → ℂ} {D V : Set ℂ} {y : ℂ}
    (p : α → ℂ) (hp : Injective p) (g : α → ℂ → ℂ)
    (hbase : ∀ a,g a y = p a) (hg : ∀ a,ContinuousAt (g a) y)
    (hsection : ∀ a,∀ᶠ w in 𝓝 y,w ∈ V → g a w ∈ D ∧ f (g a w) = w) :
    ∀ᶠ w in 𝓝 y,w ∈ V → (Fintype.card α : ℕ∞) ≤ (D ∩ f ⁻¹' {w}).encard := by
  classical
  have hpair (a b : α) : ∀ᶠ w in 𝓝 y,a ≠ b → g a w ≠ g b w := by
    by_cases hab : a = b
    · exact Eventually.of_forall (fun _ h => False.elim (h hab))
    · have hpos : 0 < dist (p a) (p b) := dist_pos.mpr (hp.ne hab)
      have ht : Tendsto (fun w => dist (g a w) (g b w)) (𝓝 y) (𝓝 (dist (p a) (p b))) := by
        simpa only [hbase] using (hg a).dist (hg b)
      filter_upwards [ht.eventually (Ioi_mem_nhds hpos)] with w hw _hne
      exact dist_pos.mp hw
  have hallpair : ∀ᶠ w in 𝓝 y,∀ a b : α,a ≠ b → g a w ≠ g b w :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => hpair a b))
  filter_upwards [hallpair,eventually_all.mpr hsection] with w hwPair hwSection
  intro hwV
  let G : α → ↥(D ∩ f ⁻¹' {w}) := fun a => ⟨g a w,(hwSection a hwV).1,(hwSection a hwV).2⟩
  have hG : Injective G := by
    intro a b hab
    by_contra hne
    exact hwPair a b hne (congrArg Subtype.val hab)
  have hcard := ENat.card_le_card_of_injective hG
  simpa only [Set.encard,ENat.card_eq_coe_fintype_card] using hcard
end MCWDClassification
