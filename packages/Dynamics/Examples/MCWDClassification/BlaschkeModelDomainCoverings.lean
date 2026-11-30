module
public import MCWDClassification.BlaschkeModelInfiniteDomains
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
open Set Metric Function
noncomputable section
namespace MCWDClassification.ModelInfiniteHoleData

/-- The actual restriction U_n to U_(n+1) is a covering, transported from
the regular-value disc covering using the exact final preimage identity. -/
theorem isCoveringMap_domainMap (D : ModelInfiniteHoleData) (n : ℕ) :
    IsCoveringMap (D.domainMap n) := by
  let a := D.parameter n
  have haa : |a| < 1 := by
    change |D.parameter n| < 1
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  let f := (modelBlaschke a haa).discMap
  let S : Set (ball (0 : ℂ) 1) := {y | (y : ℂ) ∈ D.domain (n + 1)}
  let A := f ⁻¹' S
  let p := S.restrictPreimage f
  have emb : Topology.IsEmbedding (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    Topology.IsEmbedding.subtypeVal
  have hU : D.domain n ⊆ range (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    fun z hz => ⟨⟨z, D.domain_subset_disc n hz⟩, rfl⟩
  have hV : D.domain (n + 1) ⊆ range (Subtype.val : ball (0 : ℂ) 1 → ℂ) :=
    fun z hz => ⟨⟨z, D.domain_subset_disc (n + 1) hz⟩, rfl⟩
  have hA : A = (Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D.domain n := by
    ext x
    change ((modelBlaschke a haa).eval x ∈ D.domain (n + 1)) ↔ (x : ℂ) ∈ D.domain n
    rw [modelBlaschke_eval]
    constructor
    · intro hx
      exact (D.domain_preimage n).subset ⟨x.property, hx⟩
    · intro hx
      exact ((D.domain_preimage n).symm.subset hx).2
  let e : A ≃ₜ D.domain n := (Homeomorph.setCongr hA).trans (emb.homeomorphOfSubsetRange hU)
  let d : S ≃ₜ D.domain (n + 1) := emb.homeomorphOfSubsetRange hV
  have heval : ∀ x : A, (e x : ℂ) = (x.val : ℂ) := by
    intro x
    change ((emb.homeomorphOfSubsetRange hU) ((Homeomorph.setCongr hA) x) : ℂ) = _
    rw [Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe]
    rfl
  have hdval : ∀ y : S, (d y : ℂ) = (y.val : ℂ) := by
    intro y
    exact Topology.IsEmbedding.homeomorphOfSubsetRange_apply_coe emb hV y
  have heinv : ∀ x : D.domain n, ((e.symm x).val : ℂ) = (x : ℂ) := by
    intro x
    calc
      ((e.symm x).val : ℂ) = (e (e.symm x) : ℂ) := (heval _).symm
      _ = (x : ℂ) := congrArg Subtype.val (e.apply_symm_apply x)
  have hp : IsCoveringMap p := (D.coveringOn_next_domain n).isCoveringMap_restrictPreimage
  have hconj : D.domainMap n = d ∘ p ∘ e.symm := by
    funext x
    apply Subtype.ext
    change modelBlaschkeEval a x = (d (p (e.symm x)) : ℂ)
    rw [hdval]
    change modelBlaschkeEval a x = (modelBlaschke a haa).eval ((e.symm x).val : ℂ)
    rw [modelBlaschke_eval, heinv]
  rw [hconj]
  exact (hp.comp_homeomorph e.symm).homeomorph_comp d

/-- Every fibre of the actual restricted covering has two points. All disc
preimages lie in U_n by the exact preimage identity, so none is lost on restriction. -/
theorem domainMap_fibre_ncard (D : ModelInfiniteHoleData) (n : ℕ) (y : D.domain (n + 1)) :
    ((D.domainMap n) ⁻¹' {y}).ncard = 2 := by
  let a := D.parameter n
  have haa : |a| < 1 := by
    change |D.parameter n| < 1
    simpa only [abs_of_pos (D.parameter_mem n).1] using (D.parameter_mem n).2
  let f := (modelBlaschke a haa).discMap
  let yD : ball (0 : ℂ) 1 := ⟨y, D.domain_subset_disc (n + 1) y.property⟩
  let X := (D.domainMap n) ⁻¹' {y}
  let Y := f ⁻¹' {yD}
  let P : Set ℂ := {z | modelBlaschkeEval a z = (y : ℂ)}
  have hX : (Subtype.val : D.domain n → ℂ) '' X = D.domain n ∩ P := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have he : D.domainMap n x = y := hx
      have hv := congrArg Subtype.val he
      change modelBlaschkeEval a x = (y : ℂ) at hv
      exact ⟨x.property, hv⟩
    · rintro ⟨hzU, hzP⟩
      refine ⟨⟨z, hzU⟩, ?_, rfl⟩
      change D.domainMap n ⟨z, hzU⟩ = y
      exact Subtype.ext hzP
  have hY : (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' Y = ball (0 : ℂ) 1 ∩ P := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have he : f x = yD := hx
      have hv := congrArg Subtype.val he
      change (modelBlaschke a haa).eval x = (y : ℂ) at hv
      rw [modelBlaschke_eval] at hv
      exact ⟨x.property, hv⟩
    · rintro ⟨hzD, hzP⟩
      refine ⟨⟨z, hzD⟩, ?_, rfl⟩
      change f ⟨z, hzD⟩ = yD
      apply Subtype.ext
      change (modelBlaschke a haa).eval z = (y : ℂ)
      rw [modelBlaschke_eval]
      exact hzP
  have hplane : ball (0 : ℂ) 1 ∩ P = D.domain n ∩ P := by
    ext z
    constructor
    · rintro ⟨hzD, hzP⟩
      refine ⟨(D.domain_preimage n).subset ⟨hzD, ?_⟩, hzP⟩
      change modelBlaschkeEval a z ∈ D.domain (n + 1)
      change modelBlaschkeEval a z = (y : ℂ) at hzP
      rw [hzP]
      exact y.property
    · rintro ⟨hzU, hzP⟩
      exact ⟨D.domain_subset_disc n hzU, hzP⟩
  have hreg : (yD : ℂ) ≠ modelBlaschkeEval a (modelBlaschkeCritical a : ℂ) := by
    intro h
    exact D.critical_value_notMem_next_domain n (h ▸ y.property)
  calc
    X.ncard = ((Subtype.val : D.domain n → ℂ) '' X).ncard :=
      (ncard_image_of_injective X Subtype.val_injective).symm
    _ = (D.domain n ∩ P).ncard := congrArg Set.ncard hX
    _ = (ball (0 : ℂ) 1 ∩ P).ncard := congrArg Set.ncard hplane.symm
    _ = ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' Y).ncard := congrArg Set.ncard hY.symm
    _ = Y.ncard := ncard_image_of_injective Y Subtype.val_injective
    _ = 2 := modelBlaschke_disc_regular_fibre_ncard (D.parameter_mem n).1 (D.parameter_mem n).2 yD hreg

end MCWDClassification.ModelInfiniteHoleData
