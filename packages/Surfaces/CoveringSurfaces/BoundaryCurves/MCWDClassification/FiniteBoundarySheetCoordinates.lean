module
public import MCWDClassification.NoncriticalJordanBoundarySheet
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification
/-- Separate all actual noncritical boundary branches of a finite fibre.
Every named branch keeps its own occupied target side and exact analytic
0/1 sheet contribution; no target graph or length partition is assumed. -/
theorem exists_finite_boundary_sheet_coordinates {f : ℂ → ℂ} {C B : Set ℂ}
    (hC : IsOpen C) (hCc : IsConnected C)
    (J : Finset (Set ℂ)) (hJ : ∀ A ∈ J,TauCeti.IsJordanCurve A)
    (hdis : ∀ A ∈ J,∀ D ∈ J,A ≠ D → Disjoint A D)
    (hfront : frontier C = ⋃ A ∈ J,A) (hB : B.Finite)
    (hBfront : B ⊆ frontier C) (hf : AnalyticOnNhd ℂ f B)
    (hd : ∀ p ∈ B,deriv f p ≠ 0) (y₀ : ℂ) (hval : ∀ p ∈ B,f p = y₀) :
    ∃ (O : Set ℂ) (q t : B → OpenPartialHomeomorph ℂ ℂ),
      IsOpen O ∧ y₀ ∈ O ∧ Pairwise (fun p j => Disjoint (q p).source (q j).source) ∧
      ∀ p : B,p.val ∈ (q p).source ∧ (q p : ℂ → ℂ) = f ∧
        AnalyticOnNhd ℂ (q p) (q p).source ∧ AnalyticOnNhd ℂ (q p).symm (q p).target ∧
        (t p).source = (q p).target ∧ t p y₀ = 0 ∧ O ⊆ (q p).target ∧
        ∀ y ∈ O,fibreMultiplicity f (C ∩ (q p).source) y = if (t p y).re < 0 then 1 else 0 := by
  classical
  let := hB.fintype
  obtain ⟨A,hA,hsep⟩ := hB.t2_separation
  choose q t hsub hpq hq hqa hqi hts hzero hcount using fun p : B =>
    exists_noncritical_jordan_boundary_sheet_coordinate hC hCc J hJ hdis hfront
      (hBfront p.property) (hf p p.property) (hd p p.property) (A p) (hA p).2 (hA p).1
  let O : Set ℂ := ⋂ p : B,(q p).target
  refine ⟨O,q,t,isOpen_iInter_of_finite (fun p => (q p).open_target),?_,?_,?_⟩
  · apply mem_iInter.mpr
    intro p
    have hh := (q p).map_source (hpq p)
    simpa only [hq p,hval p p.property] using hh
  · intro p j hpj
    exact (hsep p.property j.property (Subtype.coe_injective.ne hpj)).mono (hsub p) (hsub j)
  · intro p
    refine ⟨hpq p,hq p,hqa p,hqi p,hts p,?_,?_,?_⟩
    · rw [← hval p p.property]
      exact hzero p
    · intro y hy
      exact mem_iInter.mp hy p
    · intro y hy
      exact hcount p y (mem_iInter.mp hy p)
end MCWDClassification
