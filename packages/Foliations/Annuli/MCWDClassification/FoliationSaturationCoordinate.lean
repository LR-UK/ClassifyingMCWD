module
public import MCWDClassification.FoliationSaturation
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification.SingularAnalyticFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Taking the leaf union does not change a coordinate constant on leaves. -/
theorem image_saturation_eq (D : SingularAnalyticFoliation M)
    {Y : Type*} (u : M → Y) (K : Set M)
    (hu : ∀ x ∈ K, ∀ y, y ∈ D.leaf x → u y = u x) : u '' D.saturation K = u '' K := by
  apply Subset.antisymm
  · rintro v ⟨y, ⟨x, hx, hy⟩, rfl⟩
    exact ⟨x, hx, (hu x hx y hy).symm⟩
  · exact image_mono (D.subset_saturation K)

/-- The transverse values of the leaf union of a compact connected set
form the closed interval between its attained extrema. -/
theorem saturation_coordinate_interval (D : SingularAnalyticFoliation M)
    (u : M → ℝ) {K : Set M}
    (hu : ∀ x ∈ K, ∀ y, y ∈ D.leaf x → u y = u x) (hK : IsCompact K) (hc : IsConnected K) (hf : ContinuousOn u K) :
    u '' D.saturation K = Icc (sInf (u '' K)) (sSup (u '' K)) := by
  rw [D.image_saturation_eq u K hu]
  exact eq_Icc_of_connected_compact (hc.image u hf) (hK.image_of_continuousOn hf)

/-- For the actual connected-level foliation, the manuscript's hypothesis
that K is not contained in a leaf makes the transverse interval nondegenerate.
This supplies the two distinct extreme levels in original line 920, without
asserting annular topology or identifying boundary components yet. -/
theorem saturation_coordinate_interval_nondegenerate (D : SingularAnalyticFoliation M)
    (u : M → ℝ) {K : Set M}
    (hD : ∀ x ∈ K, D.leaf x = levelComponent u x) (hK : IsCompact K) (hc : IsConnected K) (hf : ContinuousOn u K)
    (hnot : ¬ ∃ x, K ⊆ D.leaf x) :
    ∃ a b : ℝ, a < b ∧ u '' D.saturation K = Icc a b ∧
      (∃ x ∈ K, u x = a) ∧ (∃ y ∈ K, u y = b) := by
  have hu : ∀ x ∈ K, ∀ y, y ∈ D.leaf x → u y = u x := by
    intro x hx y hy
    exact levelComponent_subset u x ((hD x hx) ▸ hy)
  have hcomp := hK.image_of_continuousOn hf
  have hne := hc.nonempty.image u
  obtain ⟨x, hx, hmin⟩ := hcomp.sInf_mem hne
  obtain ⟨y, hy, hmax⟩ := hcomp.sSup_mem hne
  have heq := eq_Icc_of_connected_compact (hc.image u hf) hcomp
  have hb (z : M) (hz : z ∈ K) :
      sInf (u '' K) ≤ u z ∧ u z ≤ sSup (u '' K) :=
    by
      have him : u z ∈ u '' K := ⟨z, hz, rfl⟩
      rw [heq] at him
      exact him
  have hle : sInf (u '' K) ≤ sSup (u '' K) := (hb x hx).1.trans (hb x hx).2
  have hlt : sInf (u '' K) < sSup (u '' K) := by
    apply lt_of_le_of_ne hle
    intro he
    apply hnot
    refine ⟨x, ?_⟩
    rw [hD x hx]
    apply hc.isPreconnected.subset_connectedComponentIn hx
    intro z hz
    change u z = u x
    have hz' := hb z hz
    linarith
  exact ⟨_, _, hlt, D.saturation_coordinate_interval u hu hK hc hf,
    ⟨x, hx, hmin⟩, ⟨y, hy, hmax⟩⟩

end MCWDClassification.SingularAnalyticFoliation

