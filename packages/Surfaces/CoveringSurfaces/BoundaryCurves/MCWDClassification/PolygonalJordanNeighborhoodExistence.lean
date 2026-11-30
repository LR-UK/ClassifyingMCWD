module
public import MCWDClassification.PlanarPolygonalCircleBoundaryNeighborhood
public import MCWDClassification.BoundaryPropertyPreservingTranslations
public import MCWDClassification.PolygonalAffineImages
public import MCWDClassification.ConnectedPlanarSeedNeighborhood
public import MCWDClassification.JordanFrontierHomeomorph
public import EremenkosConjecture.ComplexJordanNeighbourhood

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open LeanEval.Topology.ClassificationOfSurfaces.Moise
namespace MCWDClassification

/-- The fixed complex-plane coordinate identification respects addition. -/
theorem complexPlaneHomeomorph_add (z w : ℂ) :
    EremenkosConjecture.complexPlaneHomeomorph (z + w) =
      EremenkosConjecture.complexPlaneHomeomorph z +
        EremenkosConjecture.complexPlaneHomeomorph w := by
  ext i
  fin_cases i <;> rfl

/-- The countable-avoidance translation preserves polygonality in the
fixed linear plane coordinates, not merely the Jordan property. -/
theorem isPolygonal_complex_image_addRight {C : Set ℂ}
    (hC : Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' C))
    (a : ℂ) :
    Schoenflies.IsPolygonal
      (EremenkosConjecture.complexPlaneHomeomorph '' ((Homeomorph.addRight a) '' C)) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have him : e '' ((Homeomorph.addRight a) '' C) =
      (Homeomorph.addRight (e a)) '' (e '' C) := by
    rw [image_image, image_image]
    congr 1
    funext z
    exact complexPlaneHomeomorph_add z a
  rw [him]
  exact isPolygonal_image_addRight hC (e a)

/-- A translation preserves the actual polygonal-circle witness, including
its cyclic vertex list and segment incidence. -/
theorem exists_polygonalCircle_image_addRight {C : Set Schoenflies.Plane}
    (hC : ∃ J : PolygonalCircle, J.carrier = C) (a : Schoenflies.Plane) :
    ∃ J : PolygonalCircle, J.carrier = (Homeomorph.addRight a) '' C := by
  obtain ⟨J, rfl⟩ := hC
  let e := Homeomorph.addRight a
  let f := (AffineEquiv.constVAdd ℝ Schoenflies.Plane a).toAffineMap
  have heq : (f : Schoenflies.Plane → Schoenflies.Plane) = e := by
    funext z
    change a + z = z + a
    exact add_comm _ _
  have hedge (i : ZMod J.n) : e '' J.edgeSegment i =
      segment ℝ (e (J.vertex i)) (e (J.vertex (i + 1))) := by
    rw [PolygonalCircle.edgeSegment, ← heq]
    exact image_segment ℝ f (J.vertex i) (J.vertex (i + 1))
  exact ⟨J.mapEmbedding e e.injective.injOn hedge,
    J.mapEmbedding_carrier e e.injective.injOn hedge⟩

/-- The same actual-circle witness survives a complex translation in the
fixed linear complex-plane coordinates. -/
theorem exists_polygonalCircle_complex_image_addRight {C : Set ℂ}
    (hC : ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) (a : ℂ) :
    ∃ J : PolygonalCircle,
      J.carrier = EremenkosConjecture.complexPlaneHomeomorph ''
        ((Homeomorph.addRight a) '' C) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  have him : e '' ((Homeomorph.addRight a) '' C) =
      (Homeomorph.addRight (e a)) '' (e '' C) := by
    rw [image_image, image_image]
    congr 1
    funext z
    exact complexPlaneHomeomorph_add z a
  rw [him]
  exact exists_polygonalCircle_image_addRight hC (e a)

/-- An actual connected relatively compact Jordan-bordered neighbourhood
of a compact connected complex-plane seed, with frontier avoiding ANY
specified countable set. The finite neighbourhood, connected component,
whole polygonal boundary curves and avoiding translation are all constructed.
There is no initial-neighbourhood or boundary-avoidance hypothesis. -/
theorem exists_connected_polygonal_jordan_neighbourhood_avoiding_countable
    {K G N : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hG : IsOpen G) (hKG : K ⊆ G) (hN : N.Countable) :
    ∃ U : Set ℂ, ∃ s : Finset (Set ℂ), IsOpen U ∧ IsConnected U ∧
      IsCompact (closure U) ∧ K ⊆ U ∧ closure U ⊆ G ∧
      (∀ C ∈ s, TauCeti.IsJordanCurve C) ∧
      (∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D) ∧
      frontier U = ⋃ C ∈ s, C ∧ Disjoint (frontier U) N ∧
      (∀ C ∈ s, Schoenflies.IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' C) ∧
        ∃ J : PolygonalCircle, J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C) := by
  let e := EremenkosConjecture.complexPlaneHomeomorph
  obtain ⟨S, s, hS, hKe, hSeG, hJ, hpoly, hd, hfront, hcircle⟩ :=
    exists_compact_planar_polygonal_circle_boundary_neighbourhood (hK.image e.continuous)
      (e.isOpenMap G hG) (image_mono hKG)
  let S₀ := e.symm '' S
  have hS₀ : IsCompact S₀ := hS.image e.symm.continuous
  have hKS₀ : K ⊆ interior S₀ := by
    change K ⊆ interior (e.symm '' S)
    rw [← e.symm.image_interior]
    intro x hx
    exact ⟨e x, hKe (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  have hS₀G : S₀ ⊆ G := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hSeG hy
    simpa only [e.symm_apply_apply] using hz
  obtain ⟨t, ht, hJt, hdt, hFt⟩ := exists_finite_jordan_frontier_homeomorph e.symm S s hJ hd hfront
  obtain ⟨A, u, hut, hAo, hAc, hAk, hKA, hclAS, hFA⟩ :=
    exists_connected_jordan_seed_component hKc hS₀ hKS₀ t hJt hdt hFt
  have hpolyt : ∀ C ∈ t, Schoenflies.IsPolygonal (e '' C) ∧
      ∃ J : PolygonalCircle, J.carrier = e '' C := by
    intro C hCt
    rw [ht] at hCt
    obtain ⟨D, hDs, rfl⟩ := Finset.mem_image.mp hCt
    have heq : e '' (e.symm '' D) = D := by simp only [image_image, e.apply_symm_apply, image_id']
    rw [heq]
    exact ⟨hpoly D hDs, hcircle D hDs⟩
  exact exists_jordan_neighbourhood_avoiding_countable_preserving_boundary
    (fun C => Schoenflies.IsPolygonal (e '' C) ∧ ∃ J : PolygonalCircle, J.carrier = e '' C)
    (fun C hC a => ⟨isPolygonal_complex_image_addRight hC.1 a,
      exists_polygonalCircle_complex_image_addRight hC.2 a⟩)
    hK hAo hAc hAk hKA hG (hclAS.trans hS₀G) hN u
      (fun C h => hJt C (hut h))
      (fun C hC D hD hne => hdt C (hut hC) D (hut hD) hne) hFA
      (fun C h => hpolyt C (hut h))

end MCWDClassification
