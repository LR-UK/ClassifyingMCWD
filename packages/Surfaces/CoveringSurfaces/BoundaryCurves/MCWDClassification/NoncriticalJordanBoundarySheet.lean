module
public import MCWDClassification.AnalyticBranchSheetIndicator
public import MCWDClassification.JordanDomainOpenHalfPlaneCharts
public import FunctionTheory.Conformal.CompactConformalInverse
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- At an actual noncritical boundary point, construct an analytic inverse
branch and its mapped one-sided coordinate. The branch contribution to every
canonical weighted layer is proved to be its occupied-side 0/1 indicator. -/
theorem exists_noncritical_jordan_boundary_sheet_coordinate
    {f : ℂ → ℂ} {C : Set ℂ} (hC : IsOpen C) (hCc : IsConnected C)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ B ∈ J,A ≠ B → Disjoint A B)
    (hfront : frontier C = ⋃ A ∈ J,A) {p : ℂ} (hp : p ∈ frontier C)
    (hf : AnalyticAt ℂ f p) (hd : deriv f p ≠ 0)
    (A : Set ℂ) (hA : IsOpen A) (hpA : p ∈ A) :
    ∃ q t : OpenPartialHomeomorph ℂ ℂ,
      q.source ⊆ A ∧ p ∈ q.source ∧ (q : ℂ → ℂ) = f ∧
      AnalyticOnNhd ℂ q q.source ∧ AnalyticOnNhd ℂ q.symm q.target ∧
      t.source = q.target ∧ t (f p) = 0 ∧
      ∀ y ∈ q.target,fibreMultiplicity f (C ∩ q.source) y = if (t y).re < 0 then 1 else 0 := by
  classical
  obtain ⟨s,hps,hszero,hside⟩ := exists_jordan_domain_open_halfplane_chart hC hCc J hJ hdis hfront hp
  have hfa : AnalyticOnNhd ℂ f {p} := by intro z hz; simpa only [mem_singleton_iff.mp hz] using hf
  have hi : InjOn f {p} := by intro z hz w hw _; exact (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hw).symm
  have hda : ∀ z ∈ ({p} : Set ℂ),deriv f z ≠ 0 := by intro z hz; simpa only [mem_singleton_iff.mp hz] using hd
  obtain ⟨q0,hpq0,hq0,hqa0,hqi0⟩ := FunctionTheory.exists_conformal_neighbourhood_of_compact_injective
    isCompact_singleton hfa hi hda
  let q := q0.restr (s.source ∩ A)
  have hqs : q.source = q0.source ∩ (s.source ∩ A) := q0.restr_source' _ (s.open_source.inter hA)
  have hpq : p ∈ q.source := hqs.symm ▸ ⟨hpq0 (mem_singleton p),hps,hpA⟩
  have hq : (q : ℂ → ℂ) = f := hq0
  have hqa : AnalyticOnNhd ℂ q q.source := hqa0.mono (hqs ▸ inter_subset_left)
  have hqt : q.target ⊆ q0.target := by
    intro y hy
    have hh := q0.map_source (show q.symm y ∈ q0.source from (hqs ▸ q.map_target hy).1)
    change q (q.symm y) ∈ q0.target at hh
    rw [q.right_inv hy] at hh
    exact hh
  have hqi : AnalyticOnNhd ℂ q.symm q.target := hqi0.mono hqt
  let t := q.symm.trans s
  have hts : t.source = q.target := by
    ext y
    constructor
    · intro hy; exact hy.1
    · intro hy; exact ⟨hy,(hqs ▸ q.map_target hy).2.1⟩
  have hzero : t (f p) = 0 := by
    change s (q.symm (f p)) = 0
    rw [← hq,q.left_inv hpq,hszero]
  refine ⟨q,t,(fun _ hx => (hqs ▸ hx).2.2),hpq,hq,hqa,hqi,hts,hzero,?_⟩
  intro y hy
  have hfa' : AnalyticOnNhd ℂ f q.source := by simpa only [hq] using hqa
  have hfi' : InjOn f q.source := by simpa only [hq] using q.injOn
  rw [fibreMultiplicity_eq_indicator_of_injective_source q.open_source hfa' hfi' inter_subset_right]
  have hiiff : y ∈ f '' (C ∩ q.source) ↔ (t y).re < 0 := by
    have hqin : q.symm y ∈ q.source := q.map_target hy
    have hqinS : q.symm y ∈ s.source := (hqs ▸ hqin).2.1
    constructor
    · rintro ⟨z,⟨hzC,hzq⟩,hzy⟩
      have hleft : q.symm y = z := by rw [← hzy,← hq,q.left_inv hzq]
      change (s (q.symm y)).re < 0
      rw [hleft]
      exact (hside z (hqs ▸ hzq).2.1).mp hzC
    · intro hty
      refine ⟨q.symm y,⟨(hside _ hqinS).mpr hty,hqin⟩,?_⟩
      rw [← hq,q.right_inv hy]
  rw [hiiff]
end MCWDClassification

