module
public import MCWDClassification.OriginalBoundaryConnectorForest
@[expose] public section
noncomputable section
open Set Function Schoenflies
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification

/-- The constructed original-labelled forest has EXACTLY q-1 distinct
physical polygonal cuts. All cut carriers are pairwise disjoint and the
SAME remaining domain is connected. Cardinality and finite root hits are
conclusions, not inputs. -/
theorem exists_full_original_boundary_connector_forest
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hΩk : IsCompact (closure Ω))
    (s : Finset (Set Plane)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = C)
    (hdis : ∀ C ∈ s,∀ E ∈ s,C ≠ E → Disjoint C E)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    {D : Set Plane} (hD : D ∈ s) :
    ∃ (F : Set Plane → Set Plane) (T : Finset (Set Plane)),
      T = (s.erase D).image F ∧ T.card + 1 = s.card ∧
      InjOn F (s.erase D : Set (Set Plane)) ∧
      (∀ C ∈ s.erase D,∃ p ∈ C,∃ q ∈ D,p ≠ q ∧ IsPolygonal (F C) ∧ IsArcBetween (F C) p q ∧
        F C \ {p,q} ⊆ Ω ∧ F C ∩ frontier Ω = {p,q} ∧
        C ∩ F C = {p} ∧ D ∩ F C = {q} ∧ F C ⊆ closure Ω) ∧
      (∀ P ∈ T,∀ Q ∈ T,P ≠ Q → Disjoint P Q) ∧
      IsClosed (⋃ P ∈ T,P) ∧ IsConnected (Ω \ ⋃ P ∈ T,P) ∧
      (D ∩ ⋃ P ∈ T,P).Finite ∧
      (⋃ P ∈ T,P) = ⋃ C ∈ s.erase D,F C := by
  classical
  obtain ⟨F,hgeom,hpair,hconn,hroot,_⟩ :=
    exists_partial_original_boundary_connector_forest hΩ hΩc hΩk s hJ hPoly hdis hfront
      hD (s.erase D) (Finset.erase_subset D s) (Finset.notMem_erase D s)
  have hInj : InjOn F (s.erase D : Set (Set Plane)) := by
    intro C hC E hE hCE
    by_contra hne
    obtain ⟨p,_,q,_,_,_,ha,_⟩ := hgeom C hC
    exact disjoint_left.mp (hpair C hC E hE hne) ha.left_mem (hCE ▸ ha.left_mem)
  let T := (s.erase D).image F
  have hUnion : (⋃ P ∈ T,P) = ⋃ C ∈ s.erase D,F C := by
    ext z
    constructor
    · intro hz
      obtain ⟨P,hP,hzP⟩ := mem_iUnion₂.mp hz
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hP
      exact mem_iUnion₂.mpr ⟨C,hC,hzP⟩
    · intro hz
      obtain ⟨C,hC,hzC⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨F C,Finset.mem_image.mpr ⟨C,hC,rfl⟩,hzC⟩
  refine ⟨F,T,rfl,?_,hInj,hgeom,?_,?_,?_,?_,hUnion⟩
  · change ((s.erase D).image F).card + 1 = s.card
    rw [Finset.card_image_of_injOn hInj]
    exact Finset.card_erase_add_one hD
  · intro P hP Q hQ hPQ
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨E,hE,rfl⟩ := Finset.mem_image.mp hQ
    exact hpair C hC E hE (fun h => hPQ (congrArg F h))
  · apply isClosed_biUnion_finset
    intro P hP
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨p,_,q,_,_,_,ha,_⟩ := hgeom C hC
    exact ha.isArc.isClosed
  · rw [hUnion]
    exact hconn
  · rw [hUnion]
    exact hroot

end MCWDClassification
