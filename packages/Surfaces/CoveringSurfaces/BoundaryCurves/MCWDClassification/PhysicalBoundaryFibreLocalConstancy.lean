module
public import MCWDClassification.NamedPhysicalBoundaryFibreTransport
public import Mathlib.Topology.LocallyConstant.Basic
@[expose] public section
noncomputable section
open Set Filter Function
open scoped Topology
namespace MCWDClassification
/-- Promote the constructed nearby named-fibre transport to relative
local constancy on the actual good physical image. All branch data are
geometric inverse charts and germs; no constant-count premise occurs. -/
theorem physical_boundary_fibre_encard_isLocallyConstant
    {F : ℂ → ℂ} {K Q : Set ℂ} (hK : IsCompact K) (hF : ContinuousOn F K)
    (hQ : Q ⊆ F '' K)
    (hbranches : ∀ y ∈ Q,∃ _hB : (K ∩ F ⁻¹' {y}).Finite,
      ∃ q : ↥(K ∩ F ⁻¹' {y}) → OpenPartialHomeomorph ℂ ℂ,
        (∀ p,(q p : ℂ → ℂ) = F) ∧
        (∀ p : ↥(K ∩ F ⁻¹' {y}),p.val ∈ (q p).source) ∧
        Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
        ∀ p,∀ᶠ w in 𝓝 y,w ∈ F '' (K ∩ (q p).source) ↔ w ∈ F '' K) :
    IsLocallyConstant (fun y : Q => (K ∩ F ⁻¹' {(y : ℂ)}).encard) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨hB,q,hq,hpq,hpair,hgerm⟩ := hbranches y y.property
  have hh := eventually_physical_boundary_fibre_encard_eq hK hF hB q hq hpq hpair hgerm
  filter_upwards [(continuous_subtype_val.tendsto y).eventually hh] with w hw
  simpa only [inter_def,mem_preimage,mem_singleton_iff] using hw (hQ w.property)

/-- Relative local constancy gives genuine constancy on EVERY preconnected
subset of the same carrier. In particular an actual open edge needs no
additional constant-valence hypothesis. -/
theorem locally_constant_restriction_eq_on_preconnected
    {X Y : Type*} [TopologicalSpace X] {k : X → Y} {Q D : Set X}
    (hk : IsLocallyConstant (fun y : Q => k y))
    (hD : IsPreconnected D) (hDQ : D ⊆ Q)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) : k x = k y := by
  let : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  let j : D → Q := fun p => ⟨p.val,hDQ p.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk (fun p => hDQ p.property)
  have hc := hk.comp_continuous hj
  exact hc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩
end MCWDClassification
