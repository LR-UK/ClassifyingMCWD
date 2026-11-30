module
public import MCWDClassification.BothCellTargetOriginalAffineTests
public import MCWDClassification.AffineFiniteCoverageTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies
open scoped Topology ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- ONE ORIGINAL affine segment and normalization per cut, chosen BEFORE
the two target cells and all source data. The common positive radius is
derived by shrinking the two genuine interior rectangles. This ensures
BOTH endpoints of every native edge use exactly the SAME coverage weight;
only inward normals vary with the cell. -/
theorem both_target_cells_common_original_affine_tests
    {ι : Type*} [Fintype ι] {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω)
    (hΩk : IsCompact (closure Ω))
    (s : Finset (Set ℂ)) (hJ : ∀ C ∈ s,TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s,∀ D ∈ s,C ≠ D → Disjoint C D)
    (hfront : frontier Ω = ⋃ C ∈ s,C)
    (hPoly : ∀ C ∈ s,∃ J : PolygonalCircle,J.carrier = EremenkosConjecture.complexPlaneHomeomorph '' C)
    (A : ι → Set ℂ) (p q : ι → ℂ) (hAΩ : ∀ i,A i ⊆ closure Ω)
    (hpoly : ∀ i,IsPolygonal (EremenkosConjecture.complexPlaneHomeomorph '' A i))
    (harc : ∀ i,IsArcBetween (EremenkosConjecture.complexPlaneHomeomorph '' A i)
      (EremenkosConjecture.complexPlaneHomeomorph (p i)) (EremenkosConjecture.complexPlaneHomeomorph (q i)))
    (hinterior : ∀ i,A i \ {p i,q i} ⊆ Ω)
    (hends : ∀ i,p i ∈ frontier Ω ∧ q i ∈ frontier Ω)
    (hpair : Pairwise (Disjoint on A))
    (l u : ℂ) (hl : l ∈ Ω \ ⋃ i,A i) (hu : u ∈ Ω \ ⋃ i,A i)
    (hne : connectedComponentIn (Ω \ ⋃ i,A i) l ≠ connectedComponentIn (Ω \ ⋃ i,A i) u)
    (htraces : ∀ i,A i ⊆ frontier (connectedComponentIn (Ω \ ⋃ i,A i) l) ∩
      frontier (connectedComponentIn (Ω \ ⋃ i,A i) u)) 
    {E : Set ℂ} (hE : E.Finite) :
    ∀ i : ι,∃ z ∈ A i \ {p i,q i},z ∉ E ∧ ∃ d : ℂ,d ≠ 0 ∧
      ∃ r : ℝ,0 < r ∧
        (∀ s ∈ Icc (-r) r,z+s • d ∈ A i \ (E ∪ {p i,q i})) ∧
        0 < affineSphericalTrace z d (Icc (-r) r) univ ∧
        affineSphericalTrace z d (Icc (-r) r) univ ≠ ∞ ∧
        ∀ x ∈ ({l,u} : Set ℂ),
          let Δ := connectedComponentIn (Ω \ ⋃ j,A j) x
          ∃ ν : ℂ,(ν = Complex.I*d ∨ ν = -(Complex.I*d)) ∧ ν ≠ 0 ∧
            (∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • ν+s • d ∈ Δ) ∧
            (∀ t ∈ Ioo (0 : ℝ) r,affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ =
              affineSphericalTrace (z+t • ν) d (Icc (-r) r) univ) ∧
            ∃ c : ℝ,0 < c ∧ ∀ t ∈ Ioo (0 : ℝ) r,
              ENNReal.ofReal c ≤ affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ ∧
              c ≤ (affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ).toReal := by
  classical
  have htests := both_target_cells_original_cut_affine_interior_tests hΩ hΩc hΩk s hJ hdis hfront hPoly
    A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces hE
  intro i
  obtain ⟨z,hz,hzE,d,hd,hcell⟩ := htests i
  obtain ⟨rL,hrL,νL,hνL,hνL0,hbaseL,hshiftL,_hposL,_hcL,_huL,_hdL⟩ := hcell l (by simp)
  obtain ⟨rR,hrR,νR,hνR,hνR0,_hbaseR,hshiftR,_hposR,_hcR,_huR,_hdR⟩ := hcell u (by simp)
  let r := min rL rR
  have hr : 0 < r := lt_min hrL hrR
  have hrL' : r ≤ rL := min_le_left _ _
  have hrR' : r ≤ rR := min_le_right _ _
  have hbase : ∀ s ∈ Icc (-r) r,z+s • d ∈ A i \ (E ∪ {p i,q i}) := by
    intro s hs
    exact hbaseL s ⟨(neg_le_neg hrL').trans hs.1,hs.2.trans hrL'⟩
  obtain ⟨hpos,hfin⟩ := affine_full_interval_trace_pos_finite z d hd hr
  refine ⟨z,hz,hzE,d,hd,r,hr,hbase,hpos,hfin,?_⟩
  have hsmall (Δ : Set ℂ) (r₀ : ℝ) (hrr : r ≤ r₀) (ν : ℂ)
      (hν : ν = Complex.I*d ∨ ν = -(Complex.I*d)) (hν0 : ν ≠ 0)
      (hshift : ∀ t ∈ Ioo (0 : ℝ) r₀,∀ s ∈ Icc (-r₀) r₀,z+t • ν+s • d ∈ Δ) :
      ∃ ν : ℂ,(ν = Complex.I*d ∨ ν = -(Complex.I*d)) ∧ ν ≠ 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • ν+s • d ∈ Δ) ∧
        (∀ t ∈ Ioo (0 : ℝ) r,affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ =
          affineSphericalTrace (z+t • ν) d (Icc (-r) r) univ) ∧
        ∃ c : ℝ,0 < c ∧ ∀ t ∈ Ioo (0 : ℝ) r,
          ENNReal.ofReal c ≤ affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ ∧
          c ≤ (affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ).toReal := by
    have hin : ∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • ν+s • d ∈ Δ := by
      intro t ht s hs
      exact hshift t ⟨ht.1,ht.2.trans_le hrr⟩ s ⟨(neg_le_neg hrr).trans hs.1,hs.2.trans hrr⟩
    have heq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) r) :
        affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ =
          affineSphericalTrace (z+t • ν) d (Icc (-r) r) univ := by
      unfold affineSphericalTrace
      have hset : Icc (-r) r ∩ {s : ℝ | z+t • ν+s • d ∈ Δ} = Icc (-r) r :=
        inter_eq_left.mpr (fun s hs => hin t ht s hs)
      rw [hset]
      simp only [mem_univ,ofPred_true,inter_univ]
    obtain ⟨c,hc,hcp⟩ := affine_interior_test_segment_uniform_trace_pos z d ν hd hr hin
    refine ⟨ν,hν,hν0,hin,heq,c,hc,?_⟩
    intro t ht
    have hfinite : affineSphericalTrace (z+t • ν) d (Icc (-r) r) Δ ≠ ∞ := by
      rw [heq t ht]
      exact (affine_full_interval_trace_pos_finite (z+t • ν) d hd hr).2
    refine ⟨hcp t ht,?_⟩
    have h := ENNReal.toReal_mono hfinite (hcp t ht)
    rwa [ENNReal.toReal_ofReal hc.le] at h
  intro x hx
  rcases (show x = l ∨ x = u by simpa only [mem_insert_iff,mem_singleton_iff] using hx) with rfl | rfl
  · exact hsmall _ rL hrL' νL hνL hνL0 hshiftL
  · exact hsmall _ rR hrR' νR hνR hνR0 hshiftR
end MCWDClassification
