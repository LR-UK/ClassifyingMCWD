module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license; original attribution retained.
Selected original source: qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Original file: DifferentialGeometry/Topology/PiecewiseLinear/Orientation.lean.
Only module/public exposure and local import paths are changed.
-/
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import MCWDClassification.External.DifferentialGeometry.Topology.SimplicialComplex.Incidence

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*}

noncomputable def faceCofaces
    [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (s : Finset E) (n : ℕ) : Finset (Finset E) := by
  classical
  exact SimplicialComplex.cofaces K.toPreAbstractSimplicialComplex s n

@[simp]
theorem mem_faceCofaces
    [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s t : Finset E} {n : ℕ} :
    t ∈ faceCofaces K s n ↔ t ∈ K.faces ∧ t.card = n ∧ s ⊆ t := by
  classical
  exact SimplicialComplex.mem_cofaces K.toPreAbstractSimplicialComplex

open Classical in
theorem cofaces_eq_pair_of_cofaceVertices_eq_pair
    [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {s : Finset E} {a b : E}
    (hvertices : {w | w ∉ s ∧ insert w s ∈ K.faces} = {a, b}) :
    faceCofaces K s (s.card + 1) = {insert a s, insert b s} := by
  ext t
  rw [mem_faceCofaces]
  constructor
  · rintro ⟨ht, htcard, hst⟩
    obtain ⟨w, hws, hwt⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, htcard.symm⟩
    have hw : w ∈ {x | x ∉ s ∧ insert x s ∈ K.faces} := ⟨hws, hwt ▸ ht⟩
    rw [hvertices] at hw
    have hw' : w = a ∨ w = b := by simpa using hw
    rcases hw' with hwa | hwb
    · rw [Finset.mem_insert]
      exact Or.inl (hwt.symm.trans (congrArg (fun x => insert x s) hwa))
    · rw [Finset.mem_insert]
      exact Or.inr (Finset.mem_singleton.mpr
        (hwt.symm.trans (congrArg (fun x => insert x s) hwb)))
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have ha : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by
        rw [hvertices]
        simp
      exact ⟨ha.2, Finset.card_insert_of_notMem ha.1, Finset.subset_insert a s⟩
    · rw [Finset.mem_singleton] at ht
      subst t
      have hb : b ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by
        rw [hvertices]
        simp
      exact ⟨hb.2, Finset.card_insert_of_notMem hb.1, Finset.subset_insert b s⟩

open Classical in
theorem IsCombinatorialManifold.card_faceCofaces_eq_two
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {n : ℕ} (hK : IsCombinatorialManifold (n + 1) K)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = n + 1) :
    (faceCofaces K s (n + 2)).card = 2 := by
  obtain ⟨a, b, hab, habset⟩ := hK.codimension_one_cofaces K hs hscard
  have haV : a ∈ {w | w ∉ s ∧ insert w s ∈ K.faces} := by
    rw [habset]
    simp
  have hinsert : insert a s ≠ insert b s := by
    intro heq
    apply hab
    have hamem : a ∈ insert b s := heq ▸ Finset.mem_insert_self a s
    exact (Finset.mem_insert.mp hamem).resolve_right haV.1
  have hcofaces := cofaces_eq_pair_of_cofaceVertices_eq_pair K habset
  rw [show n + 2 = s.card + 1 by omega, hcofaces]
  simp [hinsert]

end DifferentialGeometry.Topology.PiecewiseLinear

#print axioms DifferentialGeometry.Topology.PiecewiseLinear.faceCofaces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.mem_faceCofaces
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.cofaces_eq_pair_of_cofaceVertices_eq_pair
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.IsCombinatorialManifold.card_faceCofaces_eq_two
