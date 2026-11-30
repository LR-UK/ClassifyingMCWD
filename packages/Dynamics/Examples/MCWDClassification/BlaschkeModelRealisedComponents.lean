module
public import MCWDClassification.BlaschkeModelRealisation
public import MCWDClassification.InteriorComponentSeparation
public import MCWDClassification.MeromorphicWanderingComponents

@[expose] public section
open Set Metric Filter Function
open scoped Topology
noncomputable section
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The actual open plane domains in the Theorem 1.6 realisation. -/
def domain (R : BlaschkeModelRealisation D) (n : ℕ) : Set ℂ :=
  R.coordinate '' D.translatedDomain n

def compact (R : BlaschkeModelRealisation D) (n : ℕ) : Set ℂ :=
  R.coordinate '' D.translatedCompact n

/-- The marked orbit is the image of the source zeros under the same
translations and global coordinate. -/
def basePoint (R : BlaschkeModelRealisation D) (n : ℕ) : ℂ :=
  R.coordinate (modelTranslation n 0)

theorem interior_compact (R : BlaschkeModelRealisation D) (n : ℕ) :
    interior (R.compact n) = R.domain n := by
  change interior (R.coordinate '' D.translatedCompact n) = R.coordinate '' D.translatedDomain n
  rw [← R.coordinate.image_interior, D.interior_translatedCompact n]

theorem isCompact_compact (R : BlaschkeModelRealisation D) (n : ℕ) :
    IsCompact (R.compact n) := (D.isCompact_translatedCompact n).image R.coordinate.continuous

theorem isConnected_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    IsConnected (R.domain n) :=
  (D.isConnected_translatedDomain n).image _ R.coordinate.continuous.continuousOn

theorem isOpen_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    IsOpen (R.domain n) := R.coordinate.isOpenMap _ (D.isOpen_translatedDomain n)

theorem domain_subset_compact (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.domain n ⊆ R.compact n := by
  rw [← R.interior_compact n]
  exact interior_subset

theorem basePoint_mem_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.basePoint n ∈ R.domain n :=
  ⟨modelTranslation n 0, ⟨0, D.zero_mem_domain n, rfl⟩, rfl⟩

theorem domain_subset_fatouSet (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.domain n ⊆ R.map.fatouSet := by
  rw [← R.interior_compact n]
  exact R.fatou_interior n

/-- The source's claimed realised Fatou components are the entire actual
normality components, as follows from connected Fatou interiors and Julia
compact boundaries. -/
theorem domain_eq_fatouComponent (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.domain n = R.map.fatouComponent (R.basePoint n) := by
  have hz : R.basePoint n ∈ interior (R.compact n) := by
    rw [R.interior_compact n]
    exact R.basePoint_mem_domain n
  have H := connectedComponentIn_interior_eq_of_frontier_compl
    (R.isCompact_compact n).isClosed (R.fatou_interior n) (R.julia_boundary n) hz
  rw [R.interior_compact n,
    (R.isConnected_domain n).isPreconnected.connectedComponentIn (R.basePoint_mem_domain n)] at H
  exact H

theorem isFatouComponent_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.map.IsFatouComponent (R.domain n) :=
  ⟨R.basePoint n, R.domain_subset_fatouSet n (R.basePoint_mem_domain n), R.domain_eq_fatouComponent n⟩

theorem mapsTo_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    MapsTo R.map.representative (R.domain n) (R.domain (n + 1)) := by
  rintro z ⟨a, ⟨w, hw, rfl⟩, rfl⟩
  have hwK : modelTranslation n w ∈ D.translatedCompact n :=
    ⟨w, subset_closure hw, rfl⟩
  rw [R.conjugacy n _ hwK, D.translatedBlaschke_apply_translation]
  exact ⟨modelTranslation (n + 1) (modelBlaschkeEval (D.parameter n) w),
    ⟨_, D.mapsTo_domain n hw, rfl⟩, rfl⟩

theorem iterate_mem_domain (R : BlaschkeModelRealisation D) (n k : ℕ) {z : ℂ}
    (hz : z ∈ R.domain n) : (R.map.representative^[k]) z ∈ R.domain (n + k) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', Nat.add_assoc] using R.mapsTo_domain (n + k) ih

theorem domains_disjoint (R : BlaschkeModelRealisation D) :
    Pairwise (fun i j => Disjoint (R.domain i) (R.domain j)) := by
  intro i j hij
  have H := (D.translatedCompacts_disjoint hij).image R.coordinate.injective.injOn
    (subset_univ _) (subset_univ _)
  exact H.mono (R.domain_subset_compact i) (R.domain_subset_compact j)

/-- Every realised open model is an actual wandering Fatou domain, with
all forward orbit components identified using the same disjoint family. -/
theorem isWanderingDomain_domain (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.map.IsWanderingDomain (R.domain n) := by
  refine ⟨R.isFatouComponent_domain n, ?_⟩
  intro z hz i j hij heq
  have hi := R.iterate_mem_domain n i hz
  have hj := R.iterate_mem_domain n j hz
  have hci : R.map.fatouComponent ((R.map.representative^[i]) z) = R.domain (n + i) := by
    rw [R.domain_eq_fatouComponent (n + i)] at hi ⊢
    exact (connectedComponentIn_eq hi).symm
  have hcj : R.map.fatouComponent ((R.map.representative^[j]) z) = R.domain (n + j) := by
    rw [R.domain_eq_fatouComponent (n + j)] at hj ⊢
    exact (connectedComponentIn_eq hj).symm
  have hdom : R.domain (n + i) = R.domain (n + j) := hci.symm.trans (heq.trans hcj)
  exact disjoint_left.mp (R.domains_disjoint
    (show n + i ≠ n + j from fun h => hij (Nat.add_left_cancel h))) hi (hdom ▸ hi)

end MCWDClassification.BlaschkeModelRealisation
