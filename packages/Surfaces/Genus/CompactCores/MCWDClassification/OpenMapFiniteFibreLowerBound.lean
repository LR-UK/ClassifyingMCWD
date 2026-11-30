module
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Order.Filter.Finite
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set Function Filter
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Finite fibres of an open map from a Hausdorff space have lower
semicontinuous cardinality. Disjoint source neighbourhoods give an actual
injection from the central fibre into every sufficiently nearby fibre. -/
theorem open_map_finite_fibre_eventually_nat_card_ge
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (f : X → Y) (ho : IsOpenMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) (y : Y) :
    ∀ᶠ z in 𝓝 y, Nat.card ↥(f ⁻¹' {y}) ≤ Nat.card ↥(f ⁻¹' {z}) := by
  classical
  let C := f ⁻¹' {y}
  let : Fintype C := (hfin y).fintype
  have hsep : Pairwise (Disjoint on fun a : C => 𝓝 a.val) :=
    fun a b hab => pairwise_disjoint_nhds (fun he => hab (Subtype.ext he))
  obtain ⟨U, hU, hdis⟩ := hsep.exists_mem_filter_of_disjoint
  have hchoice (a : C) : ∃ V : Set X, V ⊆ U a ∧ IsOpen V ∧ a.val ∈ V :=
    _root_.mem_nhds_iff.mp (hU a)
  choose V hVU hVo haV using hchoice
  have himage (a : C) : ∀ᶠ z in 𝓝 y, z ∈ f '' V a := by
    exact (ho (V a) (hVo a)).mem_nhds ⟨a.val, haV a, a.property⟩
  filter_upwards [eventually_all.mpr himage] with z hz
  choose v hv hfv using hz
  let g : C → ↥(f ⁻¹' {z}) := fun a => ⟨v a, hfv a⟩
  have hg : Injective g := by
    intro a b hab
    by_contra hne
    have hvab : v a = v b := congrArg Subtype.val hab
    exact Set.disjoint_left.mp (hdis hne) (hVU a (hv a)) (hvab ▸ hVU b (hv b))
  let : Fintype ↥(f ⁻¹' {z}) := (hfin z).fintype
  exact Nat.card_le_card_of_injective g hg

#print axioms open_map_finite_fibre_eventually_nat_card_ge
end MCWDClassification
