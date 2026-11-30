module
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Instances.ENNReal.Lemmas
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- A finite positive family has one positive common lower bound; the
empty label type is handled without changing the original finite labels. -/
theorem finite_positive_family_common_lower_bound
    {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i,0 < r i) :
    ∃ η : ℝ,0 < η ∧ ∀ i,η ≤ r i := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · let := h
    exact ⟨1,zero_lt_one,fun i => isEmptyElim i⟩
  · let := h
    let η := Finset.univ.inf' Finset.univ_nonempty r
    have hη : 0 < η := by
      dsimp only [η]
      rw [Finset.lt_inf'_iff]
      exact fun i _ => hr i
    exact ⟨η,hη,fun i => Finset.inf'_le r (Finset.mem_univ i)⟩

/-- Actual pairwise-disjoint compact original trims admit ONE common
thickening radius. Mathlib's two-compact separation is reused, then a
finite minimum preserves the original labels and yields every pair. -/
theorem finite_compact_family_uniform_disjoint_thickenings
    {X ι : Type*} [MetricSpace X] [Fintype ι] (K : ι → Set X)
    (hK : ∀ i,IsCompact (K i)) (hdis : Pairwise (Disjoint on K)) :
    ∃ r : ℝ,0 < r ∧ Pairwise (Disjoint on fun i => thickening r (K i)) := by
  classical
  have hex (i j : ι) : ∃ r : ℝ,0 < r ∧
      (i ≠ j → Disjoint (thickening r (K i)) (thickening r (K j))) := by
    by_cases hij : i = j
    · exact ⟨1,zero_lt_one,fun h => False.elim (h hij)⟩
    · obtain ⟨r,hr,h⟩ := (hdis hij).exists_thickenings (hK i) (hK j).isClosed
      exact ⟨r,hr,fun _ => h⟩
  choose r hr hsep using hex
  obtain ⟨ρ,hρ,hle⟩ := finite_positive_family_common_lower_bound
    (fun p : ι × ι => r p.1 p.2) (fun p => hr p.1 p.2)
  refine ⟨ρ,hρ,?_⟩
  intro i j hij
  exact (hsep i j hij).mono (thickening_mono (hle (i,j)) _) (thickening_mono (hle (i,j)) _)
end MCWDClassification
