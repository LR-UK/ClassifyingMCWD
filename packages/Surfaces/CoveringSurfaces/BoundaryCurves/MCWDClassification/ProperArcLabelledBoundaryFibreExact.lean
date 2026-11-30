module
public import MCWDClassification.ProperArcIncidenceBoundaryPoint
public import MCWDClassification.ProperNetworkFreeBoundaryPartition
public import Mathlib.Data.Set.Card
@[expose] public section
noncomputable section
open Set Function Schoenflies
open scoped Topology Graph
namespace MCWDClassification

/-- Exact ORIGINAL incident-edge coverage count for the actual boundary
fibre of ANY source piece, off the finite original endpoint image. Whole
incidence and source pairwise disjointness give the reverse correspondence;
arc injectivity gives uniqueness. Edge images are the actual images, not
an assumed full-cut or side-trace conclusion. -/
theorem proper_arc_network_labelled_boundary_fibre_exact
    {ι : Type*} (H : ℂ ≃ₜ Plane) {C K : Set ℂ}
    (hC : IsOpen C) (hK : IsClosed K) (f : ℂ → ℂ) (A : ι → Set ℂ)
    (hKdef : K = closure C ∩ f ⁻¹' (⋃ i,A i))
    (T : ι → Finset (Set Plane)) (F : Finset (Set Plane))
    (hTi : ∀ i,(⋃ B ∈ T i,B) = H '' (closure C ∩ f ⁻¹' A i))
    (hF : (⋃ B ∈ F,B) = H '' K)
    (hlabels : ∀ B ∈ F,∃ i,B ∈ T i)
    (hproper : ∀ B ∈ F,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ H '' frontier C ∧ q ∈ H '' frontier C ∧ B \ {p,q} ⊆ H '' C)
    (hFpair : ∀ B ∈ F,∀ B' ∈ F,B ≠ B' → Disjoint B B')
    (hpair : Pairwise (Disjoint on A))
    (hBinj : ∀ B ∈ F,InjOn f (H.symm '' B))
    (haxis : ∀ p ∈ K,p ∈ C → ∃ e : OpenPartialHomeomorph ℂ ℂ,
      p ∈ e.source ∧ e p = 0 ∧ ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0)
    (Q : Graph (Set C) (Set Plane))
    (hQV : V(Q) = connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ ''
      ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ)
    (hQInc : ∀ B S,Q.Inc B S ↔ B ∈ F ∧ S ∈ V(Q) ∧
      (Subtype.val : C → ℂ) ⁻¹' (H.symm '' B) ⊆ frontier S) :
    (f '' (K ∩ frontier C)).Finite ∧
      ∀ (x : ℂ) (hx : x ∈ C \ K),
        let D := connectedComponentIn (C \ K) x
        let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
        ∀ i,∀ y ∈ A i,y ∉ f '' (K ∩ frontier C) →
          (closure D ∩ f ⁻¹' {y}).encard =
            ((Q.incidenceSet S ∩ (T i : Set (Set Plane)) ∩
              {B | y ∈ f '' (H.symm '' B)}).ncard : ℕ∞) := by
  classical
  have hfinite := proper_arc_network_frontier_inter_finite H hC F hF hproper
  refine ⟨hfinite.image f,?_⟩
  intro x hx
  dsimp only
  intro i y hy hyE
  let D := connectedComponentIn (C \ K) x
  let S := connectedComponentIn ((Subtype.val : C → ℂ) ⁻¹' K)ᶜ (⟨x,hx.1⟩ : C)
  let P := closure D ∩ f ⁻¹' {y}
  have hDsub : D ⊆ C := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpdata (u : ℂ) (hu : u ∈ P) : u ∈ K ∧ u ∈ C ∧ u ∈ frontier D := by
    have huC : u ∈ closure C := closure_mono hDsub hu.1
    have huK : u ∈ K := by
      rw [hKdef]
      exact ⟨huC,mem_iUnion.mpr ⟨i,hu.2 ▸ hy⟩⟩
    have huin : u ∈ C := by
      by_contra huout
      apply hyE
      have hfront : u ∈ frontier C := by rw [hC.frontier_eq];exact ⟨huC,huout⟩
      exact ⟨u,⟨huK,hfront⟩,hu.2⟩
    have hnotD : u ∉ D := fun h => (connectedComponentIn_subset _ _ h).2 huK
    exact ⟨huK,huin,⟨hu.1,fun h => hnotD (interior_subset h)⟩⟩
  have hex (u : ℂ) (hu : u ∈ P) :
      ∃ B,B ∈ F ∧ B ∈ T i ∧ H u ∈ B ∧ Q.Inc B S := by
    obtain ⟨B,hBF,huB⟩ := mem_iUnion₂.mp (hF.symm ▸ mem_image_of_mem H (hpdata u hu).1)
    obtain ⟨j,hBj⟩ := hlabels B hBF
    have huimage : H u ∈ H '' (closure C ∩ f ⁻¹' A j) :=
      hTi j ▸ mem_iUnion₂.mpr ⟨B,hBj,huB⟩
    obtain ⟨v,hv,hvu⟩ := huimage
    have hfy : y ∈ A j := by
      have he : v = u := H.injective hvu
      have hfv : f v ∈ A j := hv.2
      rw [he,hu.2] at hfv
      exact hfv
    have hji : j = i := by
      by_contra hne
      exact disjoint_left.mp (hpair hne) hfy hy
    have hinc : Q.Inc B S := proper_arc_dual_inc_of_boundary_point H hC hK F hF hproper haxis Q hQV hQInc
      hBF hx (hpdata u hu).2.1 huB (hpdata u hu).2.2
    exact ⟨B,hBF,hji ▸ hBj,huB,hinc⟩
  let b : ℂ → Set Plane := fun u => if hu : u ∈ P then Classical.choose (hex u hu) else ∅
  have hb (u : ℂ) (hu : u ∈ P) : b u ∈ F ∧ b u ∈ T i ∧ H u ∈ b u ∧ Q.Inc (b u) S := by
    simpa only [b,dite_eq_left hu] using Classical.choose_spec (hex u hu)
  let E_y := Q.incidenceSet S ∩ (T i : Set (Set Plane)) ∩ {B | y ∈ f '' (H.symm '' B)}
  have hmap : MapsTo b P E_y := by
    intro u hu
    exact ⟨⟨(hb u hu).2.2.2,(hb u hu).2.1⟩,
      ⟨u,⟨H u,(hb u hu).2.2.1,H.symm_apply_apply u⟩,hu.2⟩⟩
  have hinj : InjOn b P := by
    intro u hu v hv heq
    exact hBinj (b u) (hb u hu).1
      ⟨H u,(hb u hu).2.2.1,H.symm_apply_apply u⟩
      ⟨H v,heq.symm ▸ (hb v hv).2.2.1,H.symm_apply_apply v⟩ (hu.2.trans hv.2.symm)
  have hupper := Set.encard_le_encard_of_injOn hmap hinj
  have hBF (B : Set Plane) (hB : B ∈ E_y) : B ∈ F := ((hQInc B S).mp hB.1.1).1
  have hexLower (B : Set Plane) (hB : B ∈ E_y) : ∃ u,u ∈ P ∧ H u ∈ B := by
    obtain ⟨u,huB,huy⟩ := hB.2
    have hHu : H u ∈ B := by
      obtain ⟨v,hv,rfl⟩ := huB
      simpa only [H.apply_symm_apply] using hv
    have huimage : H u ∈ H '' K := hF ▸ mem_iUnion₂.mpr ⟨B,hBF B hB,hHu⟩
    obtain ⟨v,hv,hvu⟩ := huimage
    have huK : u ∈ K := H.injective hvu ▸ hv
    have huCl : u ∈ closure C := (hKdef ▸ huK).1
    have huC : u ∈ C := by
      by_contra huout
      apply hyE
      have hf : u ∈ frontier C := by rw [hC.frontier_eq];exact ⟨huCl,huout⟩
      exact ⟨u,⟨huK,hf⟩,huy⟩
    have huFront : u ∈ frontier D := proper_arc_dual_boundary_point_of_inc H hC F Q hQInc hx huC hHu hB.1.1
    exact ⟨u,⟨frontier_subset_closure huFront,huy⟩,hHu⟩
  let g : Set Plane → ℂ := fun B => if hB : B ∈ E_y then Classical.choose (hexLower B hB) else 0
  have hg (B : Set Plane) (hB : B ∈ E_y) : g B ∈ P ∧ H (g B) ∈ B := by
    simpa only [g,dite_eq_left hB] using Classical.choose_spec (hexLower B hB)
  have hgmap : MapsTo g E_y P := fun B hB => (hg B hB).1
  have hginj : InjOn g E_y := by
    intro B hB B' hB' heq
    by_contra hne
    exact disjoint_left.mp (hFpair B (hBF B hB) B' (hBF B' hB') hne)
      (hg B hB).2 (heq.symm ▸ (hg B' hB').2)
  have hlower := Set.encard_le_encard_of_injOn hgmap hginj
  have heq : P.encard = E_y.encard := le_antisymm hupper hlower
  have hfiniteEdges : E_y.Finite := (T i).finite_toSet.subset (fun _ hB => hB.1.2)
  rw [←hfiniteEdges.cast_ncard_eq] at heq
  exact heq
end MCWDClassification
