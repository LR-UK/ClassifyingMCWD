module
public import MCWDClassification.MappedBoundarySideAlignment
public import MCWDClassification.NamedAlignedBranchSideMass
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ENNReal
namespace MCWDClassification
/-- Actual branch-germ alignment in the RETAINED coordinate axis derives
both signed sheet counts and their exact canonical missing-bank charge.
The negative and positive coordinate banks remain distinct. -/
theorem exists_coordinate_signed_branch_mass {β : Type*} [Fintype β]
    {f : ℂ → ℂ} {C S : Set ℂ} (hC : IsOpen C)
    (q t : β → OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hq : ∀ i,(q i : ℂ → ℂ) = f)
    (ha : ∀ i,AnalyticOnNhd ℂ (q i) (q i).source)
    (hts : ∀ i,(t i).source = (q i).target)
    (O : Set ℂ) (hOo : IsOpen O) (hpO : p ∈ O) (hOsub : ∀ i,O ⊆ (q i).target)
    (hcount : ∀ i,∀ y ∈ O,fibreMultiplicity f (C ∩ (q i).source) y =
      if (t i y).re < 0 then 1 else 0) (ht0 : ∀ i,t i p = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source) (he0 : e p = 0)
    (hS : ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0)
    (hgerm : ∀ i,∀ᶠ w in 𝓝 p,w ∈ f '' (frontier C ∩ (q i).source) ↔ w ∈ S)
    (v : ℂ → ℕ∞) (N : ℕ) (hN : ∀ y,v y ≤ (N : ℕ∞))
    (hfull : ∀ y ∈ O,v y = v p + ∑ i : β,if (t i y).re < 0 then 1 else 0) :
    ∃ (V : Set ℂ) (σ : β → Bool),IsOpen V ∧ p ∈ V ∧ V ⊆ O ∩ e.source ∧
      (∀ l ∈ V,(e l).re < 0 →
        v l = v p + ((Finset.univ.filter (fun i => σ i = true)).card : ℕ∞)) ∧
      (∀ r ∈ V,0 < (e r).re →
        v r = v p + ((Finset.univ.filter (fun i => σ i = false)).card : ℕ∞)) ∧
      (∀ y ∈ V,(e y).re = 0 → v y = v p) ∧
      ∀ l ∈ V,(e l).re < 0 → ∀ r ∈ V,0 < (e r).re → ∀ w : ℝ≥0∞,
        (∑ j ∈ Finset.range N,
          ((if ¬ (j+1 : ℕ∞) ≤ v p ∧ (j+1 : ℕ∞) ≤ v l then w else 0) +
           (if ¬ (j+1 : ℕ∞) ≤ v p ∧ (j+1 : ℕ∞) ≤ v r then w else 0))) =
          (Fintype.card β : ℝ≥0∞)*w := by
  classical
  obtain ⟨V₀,σ,hVo,hpV,hVe,hVt,halign⟩ :=
    exists_finite_side_alignment_of_mapped_boundary_germs hC q t p hq ha hts O hOo hpO
      hOsub hcount ht0 e hpe he0 hS hgerm
  let V := V₀ ∩ O
  have hleft (l : ℂ) (hl : l ∈ V) (hneg : (e l).re < 0) :
      v l = v p + ((Finset.univ.filter (fun i => σ i = true)).card : ℕ∞) := by
    rw [hfull l hl.2]
    congr 1
    have hi (i : β) : (t i l).re < 0 ↔ σ i = true := by
      have hh := halign i l hl.1
      cases hs : σ i <;> simpa [hs,hneg,not_lt_of_gt hneg] using hh
    simp_rw [hi]
    exact Finset.sum_boole _ _
  have hright (r : ℂ) (hr : r ∈ V) (hpos : 0 < (e r).re) :
      v r = v p + ((Finset.univ.filter (fun i => σ i = false)).card : ℕ∞) := by
    rw [hfull r hr.2]
    congr 1
    have hi (i : β) : (t i r).re < 0 ↔ σ i = false := by
      have hh := halign i r hr.1
      cases hs : σ i <;> simpa [hs,hpos,not_lt_of_gt hpos] using hh
    simp_rw [hi]
    exact Finset.sum_boole _ _
  refine ⟨V,σ,hVo.inter hOo,⟨hpV,hpO⟩,(fun y hy => ⟨hy.2,hVe hy.1⟩),hleft,hright,?_,?_⟩
  · intro y hy hzero
    rw [hfull y hy.2]
    have hi (i : β) : ¬ (t i y).re < 0 := by
      have hh := halign i y hy.1
      cases hs : σ i <;> simpa [hs,hzero] using not_congr hh
    simp [hi]
  · intro l hl hneg r hr hpos w
    exact canonical_two_side_mass_of_named_branches σ (v p) (v l) (v r) N
      (hN p) (hN l) (hN r) (hleft l hl hneg) (hright r hr hpos) w
end MCWDClassification
