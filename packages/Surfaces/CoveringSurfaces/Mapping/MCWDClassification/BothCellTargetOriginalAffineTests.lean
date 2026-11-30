module
public import MCWDClassification.BothCellTargetCompleteFrontierCharts
public import MCWDClassification.TargetCellOriginalCutGerms
public import MCWDClassification.AffineOneSidedTestRectangles
public import MCWDClassification.UniformPositiveAffineTestTrace
public import MCWDClassification.AffineTestUniformConvergence
public import MCWDClassification.AhlforsAffineBallTrace
@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory Schoenflies Bornology
open scoped Topology ENNReal NNReal
open LeanEval.Topology.ClassificationOfSurfaces.Moise (PolygonalCircle)
namespace MCWDClassification
/-- For EACH ORIGINAL polygonal cut choose ONE straight physical affine
germ away from arbitrary finite target exceptions and endpoints. In EACH
adjacent ACTUAL cell derive one-sided affine interior test segments with
uniformly positive ORIGINAL spherical trace and the SAME boundary limit.
No interior-test/positive-trace/boundary-mean certificate is an input. -/
theorem both_target_cells_original_cut_affine_interior_tests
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
      ∀ x ∈ ({l,u} : Set ℂ),
        let Δ := connectedComponentIn (Ω \ ⋃ j,A j) x
        ∃ r : ℝ,0 < r ∧ ∃ n : ℂ,(n = Complex.I*d ∨ n = -(Complex.I*d)) ∧ n ≠ 0 ∧
          (∀ s ∈ Icc (-r) r,z+s • d ∈ A i \ (E ∪ {p i,q i})) ∧
          (∀ t ∈ Ioo (0 : ℝ) r,∀ s ∈ Icc (-r) r,z+t • n+s • d ∈ Δ) ∧
          (∃ c : ℝ,0 < c ∧ ∀ t ∈ Ioo (0 : ℝ) r,
            ENNReal.ofReal c ≤ affineSphericalTrace (z+t • n) d (Icc (-r) r) Δ ∧
            c ≤ (affineSphericalTrace (z+t • n) d (Icc (-r) r) Δ).toReal) ∧
          Tendsto (fun t : ℝ => z+t • n) (𝓝 0) (𝓝 z) ∧
          TendstoUniformly (fun t s : ℝ => z+t • n+s • d) (fun s : ℝ => z+s • d) (𝓝 0) ∧
          ∀ s t : ℝ,dist (z+t • n+s • d) (z+s • d) = |t| * ‖n‖ := by
  classical
  have hAc (i : ι) : IsClosed (A i) := by
    let H := EremenkosConjecture.complexPlaneHomeomorph
    have him : H.symm '' (H '' A i) = A i := by simp only [image_image,H.symm_apply_apply,image_id']
    rw [←him]
    exact ((harc i).isArc.isCompact.image H.symm.continuous).isClosed
  intro i
  obtain ⟨z,hz,hzE,d,e,V,hd,he,hV,hzV,hbad,haxis⟩ :=
    polygonal_arc_exists_explicit_affine_straight_germ_avoiding_finite (hpoly i) (harc i) hE
  refine ⟨z,hz,hzE,d,hd,?_⟩
  intro x hx
  dsimp only
  let Δ := connectedComponentIn (Ω \ ⋃ j,A j) x
  obtain ⟨hΔ,hΔc,hΔk,_hcharts,b,hb,hbJ,hbd⟩ :=
    both_target_cells_complete_frontier_charts_and_jordan_families hΩ hΩc hΩk s hJ hdis hfront hPoly
      A p q hAΩ hpoly harc hinterior hends hpair l u hl hu hne htraces x hx
  have htrace : A i ⊆ frontier Δ := by
    rcases (show x = l ∨ x = u by simpa only [mem_insert_iff,mem_singleton_iff] using hx) with rfl | rfl
    · exact fun _ hw => (htraces i hw).1
    · exact fun _ hw => (htraces i hw).2
  have hg := target_cell_frontier_eq_original_cut_germ hΩ A hAc hpair i x z hz.1 (hinterior i hz) htrace
  have hgaxis : ∀ᶠ w in 𝓝 z,w ∈ frontier Δ ↔ (e w).im = 0 := by
    filter_upwards [hg,hV.mem_nhds hzV] with w hw hwV
    exact hw.trans (haxis w hwV)
  have he0 : e z = 0 := by rw [he];simp
  obtain ⟨O,hO,hzO,hside⟩ := finite_jordan_frontier_side_in_prescribed_im_axis
    hΔ hΔc b hbJ hbd hb.symm (htrace hz.1) e he0 hgaxis
  have hside' : (∀ w ∈ V ∩ O,w ∈ Δ ↔ (e w).im < 0) ∨
      (∀ w ∈ V ∩ O,w ∈ Δ ↔ 0 < (e w).im) := by
    rcases hside with hn | hp
    · exact Or.inl (fun w hw => hn w hw.2)
    · exact Or.inr (fun w hw => hp w hw.2)
  obtain ⟨r,hr,n,hn,hn0,hbase,hshift⟩ := explicit_affine_axis_one_sided_test_rectangle hd e he
    (hV.inter hO) ⟨hzV,hzO⟩ (fun w hw => haxis w hw.1) hside'
  obtain ⟨c,hc,hpos⟩ := affine_interior_test_segment_uniform_trace_pos z d n hd hr
    (fun t ht s hs => (hshift t ht s hs).1)
  obtain ⟨M,hM,hbound⟩ := (hΔk.isBounded.subset subset_closure).exists_pos_norm_le
  have hΔball : Δ ⊆ closedBall (0 : ℂ) M := by
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using hbound w hw
  refine ⟨r,hr,n,hn,hn0,?_,(fun t ht s hs => (hshift t ht s hs).1),⟨c,hc,?_⟩,?_,?_,?_⟩
  · intro s hs
    have hh := hbase s hs
    exact ⟨hh.1,fun h => disjoint_left.mp hbad hh.2.1 h⟩
  · intro t ht
    have hfinite : affineSphericalTrace (z+t • n) d (Icc (-r) r) Δ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (ball_subset_affine_spherical_trace_bound hM.le hΔball (z+t • n) d hd (Icc (-r) r))
    refine ⟨hpos t ht,?_⟩
    have hh := ENNReal.toReal_mono hfinite (hpos t ht)
    rwa [ENNReal.toReal_ofReal hc.le] at hh
  · have hcont : Continuous (fun t : ℝ => z+t • n) := by fun_prop
    simpa only [zero_smul,add_zero] using hcont.tendsto 0
  · exact affine_test_shift_tendsto_uniformly z d n
  · exact affine_test_shift_distance z d n
end MCWDClassification
