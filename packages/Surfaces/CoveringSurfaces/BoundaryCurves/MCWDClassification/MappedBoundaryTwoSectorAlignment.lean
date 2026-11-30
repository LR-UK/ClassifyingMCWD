module
public import MCWDClassification.MappedBoundarySideAlignment
public import MCWDClassification.OrientedRealAxisSectors
@[expose] public section
noncomputable section
open Set Function Filter
open scoped Topology
namespace MCWDClassification
/-- Actual named boundary branches sharing a regular target-edge germ
align with ONE genuine two-sided plaque. Each occupied branch side is either
the lower sector or the upper sector; the labels and sectors are outputs. -/
theorem exists_mapped_boundary_two_sector_alignment {β : Type*} [Fintype β]
    {f : ℂ → ℂ} {C S : Set ℂ} (hC : IsOpen C)
    (q t : β → OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
    (hq : ∀ i,(q i : ℂ → ℂ) = f)
    (ha : ∀ i,AnalyticOnNhd ℂ (q i) (q i).source)
    (hts : ∀ i,(t i).source = (q i).target)
    (O : Set ℂ) (hOo : IsOpen O) (hpO : p ∈ O) (hOsub : ∀ i,O ⊆ (q i).target)
    (hcount : ∀ i,∀ y ∈ O,fibreMultiplicity f (C ∩ (q i).source) y =
      if (t i y).re < 0 then 1 else 0)
    (ht0 : ∀ i,t i p = 0)
    (e : OpenPartialHomeomorph ℂ ℂ) (hpe : p ∈ e.source) (he0 : e p = 0)
    (hS : ∀ w ∈ e.source,w ∈ S ↔ (e w).re = 0)
    (hgerm : ∀ i,∀ᶠ w in 𝓝 p,w ∈ f '' (frontier C ∩ (q i).source) ↔ w ∈ S)
    (A : Set ℂ) (hAo : IsOpen A) (hpA : p ∈ A) :
    ∃ (σ : β → Bool) (P : TwoSidedCurvePlaque S p),
      P.neighborhood ⊆ A ∩ e.source ∧ (∀ i,P.neighborhood ⊆ (q i).target) ∧
      IsConnected P.lower ∧ IsConnected P.upper ∧
      ∀ i,∀ w ∈ P.neighborhood,(t i w).re < 0 ↔
        if σ i then w ∈ P.lower else w ∈ P.upper := by
  obtain ⟨V,σ,hVo,hpV,hVe,hVt,halign⟩ :=
    exists_finite_side_alignment_of_mapped_boundary_germs hC q t p hq ha hts O hOo hpO hOsub hcount ht0 e hpe he0 hS hgerm
  obtain ⟨P,hPV,hside⟩ := exists_oriented_twoSidedCurvePlaque_of_real_axis e S p hpe he0 hS
    (A ∩ V) (hAo.inter hVo) ⟨hpA,hpV⟩
  have hpS : p ∈ S := (hS p hpe).mpr (by rw [he0]; rfl)
  have happroach := P.approaches ⟨hpS,P.mem_neighborhood⟩
  have hLn : P.lower.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    simpa only [he,closure_empty,mem_empty_iff_false] using happroach.1
  have hRn : P.upper.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    simpa only [he,closure_empty,mem_empty_iff_false] using happroach.2
  refine ⟨σ,P,(fun w hw => ⟨(hPV hw).1.1,(hPV hw).2⟩),
    (fun i w hw => (hts i) ▸ hVt i (hPV hw).1.2),
    ⟨hLn,P.lower_connected⟩,⟨hRn,P.upper_connected⟩,?_⟩
  intro i w hw
  have hh := halign i w (hPV hw).1.2
  cases hs : σ i
  · have hh' : (t i w).re < 0 ↔ 0 < (e w).re := by simpa [hs] using hh
    simpa [hs] using hh'.trans ((hside w hw).2.symm)
  · have hh' : (t i w).re < 0 ↔ (e w).re < 0 := by simpa [hs] using hh
    simpa [hs] using hh'.trans ((hside w hw).1.symm)
end MCWDClassification


