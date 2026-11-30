module
public import MCWDClassification.SingularAnalyticFoliations
public import MCWDClassification.OrbitDistanceLimits
public import MCWDClassification.Definitions

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace MCWDClassification.HyperbolicSystem

/-- The contracting condition from source/MCWD.pdf, Definition 1.7,
applied to analytic construction records in the system setting. -/
def IsContractingFoliation (F : HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∀ a x y, x ∈ C.leaf a → y ∈ C.leaf a →
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0)

/--Source: source/MCWD.pdf.                     
                                                                         
                                                                     -/
def IsEventuallyIsometricFoliationFrom (F : HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) (n₀ : ℕ) : Prop :=
  ∀ a x, x ∈ C.leaf a → ∀ y, y ∈ C.leaf a → x ≠ y →
    F.orbit x n₀ ≠ F.orbit y n₀ →
      ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, F.orbitDistance n x y = c

/-- Pair-dependent eventual distance stabilisation, with a shared time for
excluding early coalescence. This broader analytic competitor condition is
used in uniqueness proofs. The public eventual-isometry definition additionally
requires distance constancy from one common time for every leaf and pair. -/
def IsEventuallyIsometricFoliation (F : HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) : Prop :=
  ∃ n₀ : ℕ, F.IsEventuallyIsometricFoliationFrom C n₀

/-- Existence version of the contracting analytic-foliation condition. -/
def AdmitsContractingAnalyticFoliation (F : HyperbolicSystem) : Prop :=
  ∃ C : SingularAnalyticFoliation (F.U 0), F.IsContractingFoliation C

/-- Existence version of the eventually-isometric analytic-foliation condition. -/
def AdmitsEventuallyIsometricAnalyticFoliation (F : HyperbolicSystem) : Prop :=
  ∃ C : SingularAnalyticFoliation (F.U 0), F.IsEventuallyIsometricFoliation C

/-- Contracting leaves are exactly leaves on which all pairwise distance
limits vanish. -/
theorem isContractingFoliation_iff_distanceLimit_zero (F : HyperbolicSystem)
    (C : SingularAnalyticFoliation (F.U 0)) :
    F.IsContractingFoliation C ↔
      ∀ a x y, x ∈ C.leaf a → y ∈ C.leaf a → F.orbitDistanceLimit x y = 0 := by
  constructor
  · intro h a x y hx hy
    exact (F.orbitDistanceLimit_eq_zero_iff x y).mpr (h a x y hx hy)
  · intro h a x y hx hy
    exact (F.orbitDistanceLimit_eq_zero_iff x y).mp (h a x y hx hy)

/-- Pairs distinct at the common cutoff cannot subsequently coincide. -/
theorem IsEventuallyIsometricFoliationFrom.not_eventuallyCoincident
    {F : HyperbolicSystem} {C : SingularAnalyticFoliation (F.U 0)}
    {n₀ : ℕ} (hC : F.IsEventuallyIsometricFoliationFrom C n₀) {a x y : F.U 0}
    (hx : x ∈ C.leaf a) (hy : y ∈ C.leaf a)
    (hne : F.orbit x n₀ ≠ F.orbit y n₀) :
    ¬ F.EventuallyCoincident x y := by
  intro h
  obtain ⟨c, hc, N, hN⟩ := hC a x hx y hy (fun h => hne (congrArg (fun z => F.orbit z n₀) h)) hne
  obtain ⟨M, hM⟩ := eventually_atTop.mp h.eventually_distance_zero
  have he := hN (max N M) (le_max_left N M)
  rw [hM (max N M) (le_max_right N M)] at he
  exact (ne_of_gt hc) he.symm

end MCWDClassification.HyperbolicSystem
