module
public import MCWDClassification.AnalyticFibreZeroCounts
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology BigOperators
namespace MCWDClassification
/-- Enlarging the source increases the actual analytic fibre count,
retaining ramification and infinite valence. -/
theorem fibreMultiplicity_mono {f : ℂ → ℂ} {U V : Set ℂ} (hUV : U ⊆ V) (y : ℂ) :
    fibreMultiplicity f U y ≤ fibreMultiplicity f V y := by
  classical
  let j : ↥(U ∩ f ⁻¹' {y}) ↪ ↥(V ∩ f ⁻¹' {y}) :=
    ⟨fun z => ⟨z.val,hUV z.property.1,z.property.2⟩,fun a b h => by
      apply Subtype.ext
      exact congrArg (fun z : ↥(V ∩ f ⁻¹' {y}) => (z : ℂ)) h⟩
  apply iSup_le
  intro s
  have heq : (∑ z ∈ s,localMultiplicity f z) = ∑ z ∈ s.map j,localMultiplicity f z := by
    rw [Finset.sum_map]
    rfl
  rw [heq]
  exact sum_localMultiplicity_le_fibreMultiplicity (s.map j)

/-- Only the actual fibre set matters for its analytic multiplicity. -/
theorem fibreMultiplicity_eq_of_fibre_eq {f : ℂ → ℂ} {U V : Set ℂ} (y : ℂ)
    (h : U ∩ f ⁻¹' {y} = V ∩ f ⁻¹' {y}) : fibreMultiplicity f U y = fibreMultiplicity f V y := by
  unfold fibreMultiplicity
  rw [h]
end MCWDClassification

