module
/- Selected original CircleArcs; Apache-2.0.
Pinned qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original selected statements and proof bodies retained. -/
public import MCWDClassification.SurfacePLHomeomorphTopologyPort

@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPLHomeomorphOn.image_Ioo_eq_sdiff_endpoints {a b : ℝ} (hab : a < b)
    {γ : ℝ → E} {A : Set E} (hγ : IsPLHomeomorphOn γ (Icc a b) A) :
    γ '' Ioo a b = A \ {γ a, γ b} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨hγ.bijOn.mapsTo ⟨ht.1.le, ht.2.le⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hγ.bijOn.injOn ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, hab.le⟩ h)
    · exact ht.2.ne (hγ.bijOn.injOn ⟨ht.1.le, ht.2.le⟩ ⟨hab.le, le_rfl⟩ h)
  · rintro ⟨hx, hxends⟩
    obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hx
    have hta : t ≠ a := fun h => hxends (Or.inl (congrArg γ h))
    have htb : t ≠ b := fun h => hxends (Or.inr (congrArg γ h))
    exact ⟨t, ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩, rfl⟩

theorem IsPLHomeomorphOn.isConnected_sdiff_endpoints {a b : ℝ} (hab : a < b)
    {γ : ℝ → E} {A : Set E} (hγ : IsPLHomeomorphOn γ (Icc a b) A) :
    IsConnected (A \ {γ a, γ b}) := by
  rw [← hγ.image_Ioo_eq_sdiff_endpoints hab]
  exact (isConnected_Ioo hab).image γ (hγ.isPiecewiseAffineOn.continuousOn.mono Ioo_subset_Icc_self)

theorem IsPLHomeomorphOn.closure_sdiff_endpoints {a b : ℝ} (hab : a < b)
    {γ : ℝ → E} {A : Set E} (hγ : IsPLHomeomorphOn γ (Icc a b) A) :
    closure (A \ {γ a, γ b}) = A := by
  rw [← hγ.image_Ioo_eq_sdiff_endpoints hab,
    ← hγ.image_closure isCompact_Icc Ioo_subset_Icc_self, closure_Ioo hab.ne, hγ.image_eq]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.image_Ioo_eq_sdiff_endpoints
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.isConnected_sdiff_endpoints
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsPLHomeomorphOn.closure_sdiff_endpoints
