module
public import MCWDClassification.DiameterImageEndpoints

@[expose] public section
open Set Metric
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The two endpoints of an automorphic diameter are distinct circle points. -/
theorem diameter_image_two_circle_endpoints (r : DiscAut) :
    ∃ a b : Circle, a ≠ b ∧ discIdealEndpoints (r.val '' discRealDiameter) =
      {(⟨a, by simp⟩ : ClosedDisc), ⟨b, by simp⟩} := by
  let p : ClosedDisc := ⟨-1, by norm_num⟩
  let q : ClosedDisc := ⟨1, by norm_num⟩
  let a : Circle := ⟨discAutClosedMap r p,
    mem_sphere_zero_iff_norm.mpr (discAutClosedMap_norm_eq_one r p (by norm_num [p]))⟩
  let b : Circle := ⟨discAutClosedMap r q,
    mem_sphere_zero_iff_norm.mpr (discAutClosedMap_norm_eq_one r q (by norm_num [q]))⟩
  have hab : a ≠ b := by
    intro h
    have hval := congrArg (fun c : Circle => (c : ℂ)) h
    have heq : discAutClosedHomeomorph r p = discAutClosedHomeomorph r q := Subtype.ext hval
    have hpq := (discAutClosedHomeomorph r).injective heq
    have hv := congrArg (fun z : ClosedDisc => (z : ℂ)) hpq
    norm_num [p, q] at hv
  refine ⟨a, b, hab, ?_⟩
  exact diameter_image_idealEndpoints r

/-- Preservation of an automorphic diameter supplies the elementary boundary-pair data. -/
theorem elementaryData_of_preserved_diameter_image (H : Subgroup DiscAut) (r : DiscAut)
    (hS : ∀ e : H, MapsTo e.val.val (r.val '' discRealDiameter) (r.val '' discRealDiameter)) :
    DiscElementaryData H := by
  obtain ⟨a, b, hab, hends⟩ := diameter_image_two_circle_endpoints r
  exact elementaryData_of_preserved_set_two_idealEndpoints H _ a b hab hends hS

/-- The preserved-diameter-image case for any subgroup of a torsion-free Fuchsian group. -/
theorem fuchsian_subgroup_commute_of_preserved_diameter_image
    (H : ClosedSubgroup DiscAut) (hH : IsTorsionFreeFuchsian H)
    (K : Subgroup DiscAut) (hKH : K ≤ H.toSubgroup) (r : DiscAut)
    (hS : ∀ e : K, MapsTo e.val.val (r.val '' discRealDiameter) (r.val '' discRealDiameter)) :
    ∀ e f : K, Commute e.val f.val :=
  fuchsian_subgroup_elementaryData_commute H hH K hKH
    (elementaryData_of_preserved_diameter_image K r hS)

end MCWDClassification
