module
public import MCWDClassification.DiscDeckFundamentalGroup
public import MCWDClassification.CommutativeDiscDeckCyclicity
public import MCWDClassification.TwoConnectedPlaneLoopCommutation
public import MCWDClassification.ConditionalTheorem15ClassicalInputs

@[expose] public section
noncomputable section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
namespace MCWDClassification

/-- Commuting fundamental-group classes give commuting actual holomorphic
 deck maps through the existing quotient-cover monodromy equivalence. -/
theorem discDeckGroup_commute_of_fundamentalGroup_commute
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) 1 M] (p : DiscCover M)
    (hc : ∀ a b : FundamentalGroup M (p.projection discZero), Commute a b)
    (a b : discDeckGroup p) : Commute a.val b.val := by
  let e := discCoverFundamentalGroupEquiv p discZero
  have hh := congrArg MulOpposite.unop
    (congrArg e ((hc (e.symm (MulOpposite.op a)) (e.symm (MulOpposite.op b))).eq))
  simp only [map_mul, e.apply_symm_apply, MulOpposite.unop_mul,
    MulOpposite.unop_op] at hh
  exact congrArg Subtype.val hh.symm

/-- A disc-covered open plane domain with exactly two complementary sphere
 components has cyclic actual deck group. The compact-core topology, loop
 commutation and covering action are all constructed in checked modules. -/
theorem discDeckGroup_isCyclic_of_sphereConnectivity_eq_two
    (V : TopologicalSpace.Opens ℂ) (hV : sphereConnectivity (V : Set ℂ) = 2)
    (p : DiscCover V) : IsCyclic (discDeckGroup p) := by
  have hconn : IsConnected (V : Set ℂ) := by
    let : SimplyConnectedSpace unitDisc := unitDisc_simplyConnected
    have hr : range (fun z : unitDisc => (p.projection z : ℂ)) = (V : Set ℂ) := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        exact (p.projection a).property
      · intro hz
        obtain ⟨a, ha⟩ := p.surjective ⟨z, hz⟩
        exact ⟨a, congrArg Subtype.val ha⟩
    rw [← hr]
    exact isConnected_range (continuous_subtype_val.comp p.continuous)
  apply discDeckGroup_isCyclic_of_pairwise_commute p
  exact discDeckGroup_commute_of_fundamentalGroup_commute p
    (two_connected_plane_fundamentalGroup_commute V.isOpen hconn hV (p.projection discZero))

/-- Discharges the separately displayed classical annular deck-cyclicity interface. -/
theorem annularPlaneDeckCyclicity_proved : AnnularPlaneDeckCyclicity :=
  discDeckGroup_isCyclic_of_sphereConnectivity_eq_two

end MCWDClassification
