module
public import MCWDClassification.AnalyticPlaquesWithinOpen
@[expose] public section
noncomputable section
open Set Function Filter Topology
open scoped Topology
namespace MCWDClassification
/-- The SAME carrier with an actual ambient axis chart has an actual two-sided plaque
inside any prescribed open neighbourhood. Restrict the existing ambient
coordinate before applying the existing coordinate-plaque constructor. -/
theorem exists_twoSidedCurvePlaque_axis_within_open
    {K V : Set ℂ} {p : ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hp : p ∈ e.source) (hzero : e p = 0)
    (haxis : ∀ w ∈ e.source,w ∈ K ↔ (e w).re = 0)
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ P : TwoSidedCurvePlaque K p,P.neighborhood ⊆ V := by
  let f := e.restr V
  have hfp : p ∈ f.source := by
    rw [e.restr_source' V hV]
    exact ⟨hp,hpV⟩
  let R := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
  let q := f.trans R.toOpenPartialHomeomorph
  have hpq : p ∈ q.source := ⟨hfp,mem_univ _⟩
  have hcoord : ∀ w ∈ q.source,w ∈ K ↔ (q w).im = (q p).im := by
    intro w hw
    have hwf : w ∈ f.source := hw.1
    rw [e.restr_source' V hV] at hwf
    have hws : w ∈ e.source := hwf.1
    change w ∈ K ↔ (Complex.I * e w).im = (Complex.I * e p).im
    simpa [Complex.mul_im,hzero] using haxis w hws
  obtain ⟨P,hP⟩ := exists_twoSidedCurvePlaque_of_coordinate q K p hpq hcoord
  refine ⟨P,hP.trans ?_⟩
  intro w hw
  have hwf : w ∈ f.source := hw.1
  rw [e.restr_source' V hV] at hwf
  exact hwf.2

end MCWDClassification
