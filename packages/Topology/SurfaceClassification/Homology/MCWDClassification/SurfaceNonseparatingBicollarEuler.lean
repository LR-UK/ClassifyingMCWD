module
/- The cut from SurfaceAnnulusComplement:38-79 and the already checked
two-boundary Euler inequality, applied to given centered bicollar data.
The collar producer remains a separate obligation; this is not a proper
genus-preservation endpoint. Pinned upstream bodies retained except for
omitting unused orientation data and making the given nonseparation
hypothesis explicit. -/
public import MCWDClassification.SurfaceAnnulusComplementPort
public import MCWDClassification.SurfaceAnnulusEulerPort
public import MCWDClassification.SurfaceBicollarConnectedComplementPort
public import MCWDClassification.SurfaceTwoBoundaryEulerPort
@[expose] public section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem IsCombinatorialManifold.eulerChar_nonpos_of_nonseparating_bicollar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K)
    {J W : Set E} (hJ : IsPLSphere 1 J)
    (hnonsep : IsPreconnected (K.space \ J)) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hWK : W ⊆ K.space) (hzero : ∀ x ∈ J, ρ (x, 0) = x) :
    eulerChar K ≤ 0 := by
  classical
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAspace, hRspace, -, hRbd, hmeet, hcover⟩ :=
    hK.exists_annulus_complement K hJ (by norm_num : (-1 : ℝ) < 1) hρ hWK
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hmeetW : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by rwa [hAspace] at hmeet
  have hcoverW : W ∪ R.space = K.space := by rwa [hAspace] at hcover
  have hRc : IsConnected R.space :=
    Topology.isConnected_complement_of_bicollar
    hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm])
    hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hnonsep
  have hRχ : eulerChar R = eulerChar K :=
    eulerChar_eq_of_annulus_complement K A R hJ (by norm_num : (-1 : ℝ) < 1)
      (hAspace.symm ▸ hρ) hcover hmeet
  have hleft : J ×ˢ {(-1 : ℝ)} ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, by norm_num⟩⟩
  have hright : J ×ˢ {(1 : ℝ)} ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩
  have hJ₀ : IsPLSphere 1 (ρ '' (J ×ˢ {(-1 : ℝ)})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const (-1 : ℝ)).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron (-1 : ℝ)) hleft))
  have hJ₁ : IsPLSphere 1 (ρ '' (J ×ˢ {(1 : ℝ)})) := hJ.of_isPLHomeomorphOn
    ((hJ.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron (1 : ℝ)) hright))
  have hdis : Disjoint (ρ '' (J ×ˢ {(-1 : ℝ)})) (ρ '' (J ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
    have heq := hρ.bijOn.injOn (hleft hu) (hright hv) (hux.trans hvx.symm)
    have ht := hu.2.symm.trans ((congrArg Prod.snd heq).trans hv.2)
    norm_num at ht
  have hpair : ρ '' (J ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (J ×ˢ {(-1 : ℝ)}) ∪ ρ '' (J ×ˢ {(1 : ℝ)}) := by
    rw [← image_union, ← prod_union, singleton_union]
  have hle := hR.eulerChar_nonpos_of_boundary_eq_union R hRc hJ₀ hJ₁ hdis
    (hRbd.trans hpair)
  rwa [hRχ] at hle
end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifold.eulerChar_nonpos_of_nonseparating_bicollar
