module
public import MCWDClassification.ClosedTopologicalDiscs
public import MCWDClassification.BlaschkeModelRegularCovering
public import MCWDClassification.BlaschkeModelOldHoleComponents
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
open Set Metric Function
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A closed topological disc avoiding the critical value has two disjoint
closed-disc sheets under an earlier model map. The section is obtained by
Mathlib's simply connected covering-lift theorem, following the unbranched
pullback step in Proposition 7.1. -/
theorem exists_model_regular_hole_sheet
    {a ρ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hρ : 0 < ρ)
    {A : Set ℂ} (e : closedBall (0 : ℂ) ρ ≃ₜ A)
    (hAD : A ⊆ ball (0 : ℂ) 1)
    (havoid : modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ∉ A) :
    ∃ P : Set ℂ, IsCompact P ∧ IsConnected P ∧ P ⊆ ball (0 : ℂ) 1 ∧
      Nonempty (A ≃ₜ P) ∧ InjOn (modelBlaschkeEval a) P ∧
      modelBlaschkeEval a '' P = A ∧ Disjoint P (modelBlaschkePartner a '' P) ∧
      ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' A =
        P ∪ modelBlaschkePartner a '' P := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  let K := closedBall (0 : ℂ) ρ
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : ContractibleSpace K := (convex_closedBall (0 : ℂ) ρ).contractibleSpace
    ⟨0, mem_closedBall_self hρ.le⟩
  let : LocallyPathConnectedSpace K := (convex_closedBall (0 : ℂ) ρ).locallyPathConnectedSpace
  let F := (modelBlaschke a haa).discMap
  let t : C(K, ball (0 : ℂ) 1) :=
    ⟨fun x => ⟨e x, hAD (e x).property⟩,
      (continuous_subtype_val.comp e.continuous).subtype_mk _⟩
  let k0 : K := ⟨0, mem_closedBall_self hρ.le⟩
  obtain ⟨x0, hx0⟩ := (modelBlaschke a haa).surjective_discMap (t k0)
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    (modelBlaschke_disc_coveringOn_regular_values ha ha1).existsUnique_continuousMap_lifts
      t (a₀ := k0) (e₀ := x0) hx0 (by
        intro x
        change (e x : ℂ) ≠ modelBlaschkeEval a (modelBlaschkeCritical a : ℂ)
        intro h
        exact havoid (h ▸ (e x).property))
  let G : C(K, ℂ) := ⟨fun x => (g x : ℂ), continuous_subtype_val.comp g.continuous⟩
  have hrec : ∀ x, modelBlaschkeEval a (G x) = (e x : ℂ) := by
    intro x
    change modelBlaschkeEval a (g x : ℂ) = (e x : ℂ)
    have h := congrArg Subtype.val (congrFun hg x)
    change (modelBlaschke a haa).eval (g x) = (e x : ℂ) at h
    simpa only [modelBlaschke_eval] using h
  have hiG : Injective G := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    exact (hrec x).symm.trans ((congrArg (modelBlaschkeEval a) h).trans (hrec y))
  let P := range G
  have hPD : P ⊆ ball (0 : ℂ) 1 := by
    rintro z ⟨x, rfl⟩
    exact (g x).property
  have hP : IsCompact P := isCompact_range G.continuous
  have hPc : IsConnected P := isConnected_range G.continuous
  have hhomeo : Nonempty (A ≃ₜ P) :=
    ⟨e.symm.trans (G.continuous.isClosedEmbedding hiG).isEmbedding.toHomeomorph⟩
  have him : modelBlaschkeEval a '' P = A := by
    ext z
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      rw [hrec x]
      exact (e x).property
    · intro hz
      obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
      exact ⟨G x, mem_range_self x, (hrec x).trans (congrArg Subtype.val hx)⟩
  have hiP : InjOn (modelBlaschkeEval a) P := by
    rintro x ⟨u, rfl⟩ y ⟨v, rfl⟩ h
    have huv : u = v := e.injective (Subtype.ext ((hrec u).symm.trans (h.trans (hrec v))))
    exact congrArg G huv
  have hdis : Disjoint P (modelBlaschkePartner a '' P) := by
    apply disjoint_left.mpr
    rintro z hz ⟨w, hw, hJ⟩
    have hzw : z = w := hiP hz hw (hJ ▸ modelBlaschkeEval_partner haa
      (mem_ball_zero_iff.mp (hPD hw)))
    have hfix := (modelBlaschkePartner_fixed_iff ha ha1
      (mem_ball_zero_iff.mp (hPD hw)).le).mp (hJ.trans hzw)
    apply havoid
    rw [← him, ← hfix]
    exact mem_image_of_mem _ hw
  refine ⟨P, hP, hPc, hPD, hhomeo, hiP, him, hdis, ?_⟩
  rw [← him, modelBlaschke_preimage_image_eq haa hPD]

/-- The two inverse branches, packaged with the source's closed-disc and
mapping data so the result can be applied to every member of a finite family. -/
theorem exists_model_regular_hole_pair
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {A : Set ℂ}
    (hA : IsClosedTopologicalDisc A) (hAD : A ⊆ ball (0 : ℂ) 1)
    (havoid : modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) ∉ A) :
    ∃ P Q : Set ℂ, IsClosedTopologicalDisc P ∧ IsClosedTopologicalDisc Q ∧
      P ⊆ ball (0 : ℂ) 1 ∧ Q ⊆ ball (0 : ℂ) 1 ∧
      MapsTo (modelBlaschkeEval a) P A ∧ MapsTo (modelBlaschkeEval a) Q A ∧
      Disjoint P Q ∧ ball (0 : ℂ) 1 ∩ (modelBlaschkeEval a) ⁻¹' A = P ∪ Q := by
  have haa : |a| < 1 := by simpa only [abs_of_pos ha] using ha1
  obtain ⟨ρ, hρ, ⟨e⟩⟩ := hA
  obtain ⟨P, hP, _, hPD, ⟨hAP⟩, _, him, hdis, hpre⟩ :=
    exists_model_regular_hole_sheet ha ha1 hρ e hAD havoid
  have hAt : IsClosedTopologicalDisc A := ⟨ρ, hρ, ⟨e⟩⟩
  have hPt := hAt.homeomorphic hAP
  have hQt := hPt.homeomorphic (modelBlaschke_partner_hole_homeomorph haa hP hPD).some
  have hPmap : MapsTo (modelBlaschkeEval a) P A := image_subset_iff.mp him.subset
  refine ⟨P, modelBlaschkePartner a '' P, hPt, hQt, hPD, ?_, hPmap, ?_, hdis, hpre⟩
  · rintro z ⟨w, hw, rfl⟩
    exact modelBlaschkePartner_mapsTo_disc haa (hPD hw)
  · rintro z ⟨w, hw, rfl⟩
    rw [modelBlaschkeEval_partner haa (mem_ball_zero_iff.mp (hPD hw))]
    exact hPmap hw

end MCWDClassification
