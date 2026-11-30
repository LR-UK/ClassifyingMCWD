module
public import MCWDClassification.RegularLeafPlaques
public import MCWDClassification.CoordinateFibreRealChart

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/--Source: source/MCWD.pdf.                  
                                                       -/
theorem exists_regular_leaf_real_chart
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hz : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      IsPreconnected (levelComponent (fun y => (q y).im) z ∩ V) ∧
      ∃ W : Set ℝ, IsOpen W ∧
        Nonempty (↥(levelComponent (fun y => (q y).im) z ∩ V) ≃ₜ W) := by
  have hstrict := hq.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hstrict.toOpenPartialHomeomorph q
  have hze : z ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨V, hVo, hzV, hVs, hplaques⟩ :=
    exists_regular_potential_leaf_plaques q z hq hd (U ∩ e.source)
      (hU.inter e.open_source) ⟨hz, hze⟩
  let eV := e.restr V
  have hsource : eV.source = V := by
    rw [e.restr_source' V hVo]
    exact inter_eq_right.mpr (fun x hx => (hVs hx).2)
  have hfibre : {x | (eV x).im = (q z).im} ∩ eV.source =
      levelComponent (fun y => (q y).im) z ∩ V := by
    rw [hsource, (hplaques z hzV).1]
    rfl
  refine ⟨V, hVo, hzV, (fun x hx => (hVs hx).1), (hplaques z hzV).2,
    {s : ℝ | (⟨s, (q z).im⟩ : ℂ) ∈ eV.target},
    isOpen_coordinate_real_target eV (q z).im, ?_⟩
  exact ⟨(Homeomorph.setCongr hfibre.symm).trans
    (coordinateFibreRealHomeomorph eV (q z).im)⟩

end MCWDClassification
