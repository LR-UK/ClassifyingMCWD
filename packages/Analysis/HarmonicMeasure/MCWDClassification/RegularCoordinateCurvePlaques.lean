module
public import MCWDClassification.TwoSidedCurveFrontier
public import MCWDClassification.RegularLeafPlaques
public import MCWDClassification.RegularHarmonicPotential
public import RiemannDynamics.Uniformization.Perron.SurfaceHarmonic
public import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Intersecting with an open neighbourhood preserves approach to a set. -/
theorem mem_closure_inter_of_open_neighborhood
    {X : Type*} [TopologicalSpace X] {s V : Set X} {x : X}
    (hV : IsOpen V) (hxV : x ∈ V) (hx : x ∈ closure s) : x ∈ closure (V ∩ s) := by
  apply _root_.mem_closure_iff.mpr
  intro W hW hxW
  obtain ⟨y, hy, hys⟩ := _root_.mem_closure_iff.mp hx (W ∩ V) (hW.inter hV) ⟨hxW, hxV⟩
  exact ⟨y, hy.1, hy.2, hys⟩

/-- An actual local complex coordinate that straightens a curve gives its
local two-sided plaques. No global separation property is required. -/
theorem exists_twoSidedCurvePlaque_of_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (C : Set X) (a : X) (ha : a ∈ e.source)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ (e x).im = (e a).im) :
    ∃ P : TwoSidedCurvePlaque C a, P.neighborhood ⊆ e.source := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e a) (e.map_source ha)
  let V := e.source ∩ e ⁻¹' ball (e a) r
  let L : Set ℂ := ball (e a) r ∩ {w | w.im < (e a).im}
  let R : Set ℂ := ball (e a) r ∩ {w | (e a).im < w.im}
  have hLopen : IsOpen L := isOpen_ball.inter (isOpen_lt continuous_im continuous_const)
  have hRopen : IsOpen R := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hLt : L ⊆ e.target := fun w hw => hball hw.1
  have hRt : R ⊆ e.target := fun w hw => hball hw.1
  have hLconn : IsPreconnected L :=
    ((convex_ball (e a) r).inter (convex_halfSpace_im_lt (e a).im)).isPreconnected
  have hRconn : IsPreconnected R :=
    ((convex_ball (e a) r).inter (convex_halfSpace_im_gt (e a).im)).isPreconnected
  refine ⟨{
    neighborhood := V
    lower := e.symm '' L
    upper := e.symm '' R
    neighborhood_open := e.isOpen_inter_preimage isOpen_ball
    mem_neighborhood := ⟨ha, mem_ball_self hr⟩
    lower_open := e.isOpen_image_symm_of_subset_target hLopen hLt
    upper_open := e.isOpen_image_symm_of_subset_target hRopen hRt
    lower_connected := hLconn.image e.symm (e.continuousOn_symm.mono hLt)
    upper_connected := hRconn.image e.symm (e.continuousOn_symm.mono hRt)
    disjoint := ?_
    union_eq := ?_
    approaches := ?_
  }, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨v, hv, rfl⟩ ⟨w, hw, hwe⟩
    have hvw : w = v := e.symm.injOn (hRt hw) (hLt hv) hwe
    have hwr : (e a).im < w.im := hw.2
    rw [hvw] at hwr
    exact (not_lt_of_gt hv.2) hwr
  · ext x
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hwt := hLt hw
        refine ⟨⟨e.map_target hwt, ?_⟩, ?_⟩
        · simpa only [mem_preimage, e.right_inv hwt] using hw.1
        · intro hxC
          have heq := (hC _ (e.map_target hwt)).mp hxC
          rw [e.right_inv hwt] at heq
          exact (ne_of_lt hw.2) heq
      · have hwt := hRt hw
        refine ⟨⟨e.map_target hwt, ?_⟩, ?_⟩
        · simpa only [mem_preimage, e.right_inv hwt] using hw.1
        · intro hxC
          have heq := (hC _ (e.map_target hwt)).mp hxC
          rw [e.right_inv hwt] at heq
          exact (ne_of_gt hw.2) heq
    · rintro ⟨⟨hxs, hxball⟩, hxC⟩
      have hne : (e x).im ≠ (e a).im := fun heq => hxC ((hC x hxs).mpr heq)
      rcases lt_or_gt_of_ne hne with hl | hr
      · exact Or.inl ⟨e x, ⟨hxball, hl⟩, e.left_inv hxs⟩
      · exact Or.inr ⟨e x, ⟨hxball, hr⟩, e.left_inv hxs⟩
  · rintro x ⟨hxC, hxs, hxball⟩
    have him := (hC x hxs).mp hxC
    have hxt : e x ∈ e.target := e.map_source hxs
    have hcont : ContinuousAt e.symm (e x) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hxt)
    have hclL : e x ∈ closure {w : ℂ | w.im < (e a).im} := by
      rw [Complex.closure_setOfPred_im_lt]
      exact him.le
    have hclR : e x ∈ closure {w : ℂ | (e a).im < w.im} := by
      rw [Complex.closure_setOfPred_lt_im]
      exact him.ge
    have hl := mem_closure_image hcont (mem_closure_inter_of_open_neighborhood isOpen_ball hxball hclL)
    have hr := mem_closure_image hcont (mem_closure_inter_of_open_neighborhood isOpen_ball hxball hclR)
    rw [e.left_inv hxs] at hl hr
    exact ⟨hl, hr⟩
  · exact inter_subset_left

/-- The coordinate plaque, with the neighbourhood bound omitted. -/
theorem nonempty_twoSidedCurvePlaque_of_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (C : Set X) (a : X) (ha : a ∈ e.source)
    (hC : ∀ x ∈ e.source, x ∈ C ↔ (e x).im = (e a).im) :
    Nonempty (TwoSidedCurvePlaque C a) := by
  obtain ⟨P, _⟩ := exists_twoSidedCurvePlaque_of_coordinate e C a ha hC
  exact ⟨P⟩

/-- Noncritical holomorphic potentials provide the actual local two-sided
plaques of each connected imaginary-level leaf. -/
theorem nonempty_twoSidedCurvePlaque_regular_potential
    (q : ℂ → ℂ) (z : ℂ) (hq : AnalyticAt ℂ q z) (hd : deriv q z ≠ 0) :
    Nonempty (TwoSidedCurvePlaque (levelComponent (fun w => (q w).im) z) z) := by
  have hstrict := hq.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := hstrict.toOpenPartialHomeomorph q
  have hze : z ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  obtain ⟨V, hV, hzV, hVs, hplaques⟩ :=
    exists_regular_potential_leaf_plaques q z hq hd e.source e.open_source hze
  let f := e.restr V
  have hfs : f.source = V := by
    rw [e.restr_source' V hV]
    exact inter_eq_right.mpr hVs
  apply nonempty_twoSidedCurvePlaque_of_coordinate f _ z (hfs.symm ▸ hzV)
  intro x hx
  have hxV := hfs ▸ hx
  have heq := (hplaques z hzV).1
  have hxiff : x ∈ levelComponent (fun w => (q w).im) z ↔ (q x).im = (q z).im := by
    constructor
    · intro hxL
      exact (heq ▸ (show x ∈ levelComponent (fun w => (q w).im) z ∩ V from ⟨hxL, hxV⟩)).1
    · intro him
      exact (heq.symm ▸ (show x ∈ {w | (q w).im = (q z).im} ∩ V from ⟨him, hxV⟩)).1
  exact hxiff

/-- A local imaginary coordinate gives the plaques of the actual connected
level leaf; connected coordinate slices establish the leaf identification. -/
theorem nonempty_twoSidedCurvePlaque_of_imaginary_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (u : X → ℝ) (a : X) (ha : a ∈ e.source)
    (hu : ∀ x ∈ e.source, u x = (e x).im) :
    Nonempty (TwoSidedCurvePlaque (levelComponent u a) a) := by
  obtain ⟨V, hV, haV, hVs, hconn⟩ := exists_coordinate_neighbourhood_connected_fibres e a ha
  have hconnU : IsPreconnected ({x | u x = u a} ∩ V) := by
    have heq : {x | u x = u a} ∩ V = {x | (e x).im = (e a).im} ∩ V := by
      ext x
      constructor <;> rintro ⟨h, hx⟩
      · refine ⟨?_, hx⟩
        change u x = u a at h
        change (e x).im = (e a).im
        rw [← hu x (hVs hx), ← hu a ha]
        exact h
      · refine ⟨?_, hx⟩
        change (e x).im = (e a).im at h
        change u x = u a
        rw [hu x (hVs hx), hu a ha]
        exact h
    rw [heq]
    exact hconn a
  have heq := levelComponent_inter_eq_connected_fibre u V a haV hconnU
  let f := e.restr V
  have hfs : f.source = V := by
    rw [e.restr_source' V hV]
    exact inter_eq_right.mpr hVs
  apply nonempty_twoSidedCurvePlaque_of_coordinate f _ a (hfs.symm ▸ haV)
  intro x hx
  have hxV : x ∈ V := hfs ▸ hx
  change x ∈ levelComponent u a ↔ (e x).im = (e a).im
  rw [← hu x (hVs hxV), ← hu a ha]
  constructor
  · intro hL
    exact (heq ▸ (show x ∈ levelComponent u a ∩ V from ⟨hL, hxV⟩)).1
  · intro h
    exact (heq.symm ▸ (show x ∈ {x | u x = u a} ∩ V from ⟨h, hxV⟩)).1

/-- Retain the source bound of the actual imaginary-coordinate plaque. -/
theorem exists_twoSidedCurvePlaque_of_imaginary_coordinate
    {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ)
    (u : X → ℝ) (a : X) (ha : a ∈ e.source)
    (hu : ∀ x ∈ e.source, u x = (e x).im) :
    ∃ P : TwoSidedCurvePlaque (levelComponent u a) a, P.neighborhood ⊆ e.source := by
  obtain ⟨V, hV, haV, hVs, hconn⟩ := exists_coordinate_neighbourhood_connected_fibres e a ha
  have hconnU : IsPreconnected ({x | u x = u a} ∩ V) := by
    have heq : {x | u x = u a} ∩ V = {x | (e x).im = (e a).im} ∩ V := by
      ext x
      constructor <;> rintro ⟨h, hx⟩
      · refine ⟨?_, hx⟩
        change u x = u a at h
        change (e x).im = (e a).im
        rw [← hu x (hVs hx), ← hu a ha]
        exact h
      · refine ⟨?_, hx⟩
        change (e x).im = (e a).im at h
        change u x = u a
        rw [hu x (hVs hx), hu a ha]
        exact h
    rw [heq]
    exact hconn a
  have heq := levelComponent_inter_eq_connected_fibre u V a haV hconnU
  let f := e.restr V
  have hfs : f.source = V := by
    rw [e.restr_source' V hV]
    exact inter_eq_right.mpr hVs
  have hcurve : ∀ x ∈ f.source, x ∈ levelComponent u a ↔ (f x).im = (f a).im := by
    intro x hx
    have hxV : x ∈ V := hfs ▸ hx
    change x ∈ levelComponent u a ↔ (e x).im = (e a).im
    rw [← hu x (hVs hxV), ← hu a ha]
    constructor
    · intro hL
      exact (heq ▸ (show x ∈ levelComponent u a ∩ V from ⟨hL, hxV⟩)).1
    · intro h
      exact (heq.symm ▸ (show x ∈ {x | u x = u a} ∩ V from ⟨h, hxV⟩)).1
  obtain ⟨P, hP⟩ := exists_twoSidedCurvePlaque_of_coordinate f _ a (hfs.symm ▸ haV) hcurve
  refine ⟨P, ?_⟩
  intro x hx
  exact hVs (hfs ▸ hP hx)

/-- Every noncritical harmonic point on an actual surface supplies the
required two-sided plaques of its connected level leaf. The coordinate is
constructed from the existing local holomorphic-potential theorem. -/
theorem nonempty_twoSidedCurvePlaque_regular_surface_harmonic
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (a : M) (hu : RiemannDynamics.MHarmonicAt u a)
    (hreg : fderiv ℝ (u ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0) :
    Nonempty (TwoSidedCurvePlaque (levelComponent u a) a) := by
  let E := chartAt ℂ a
  have haE : a ∈ E.source := mem_chart_source ℂ a
  have hEa : E a ∈ E.target := E.map_source haE
  obtain ⟨v, hv⟩ : ∃ v : ℂ, fderiv ℝ (u ∘ E.symm) (E a) v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hreg
    ext v
    exact hn v
  obtain ⟨r, q, hr, hb, hq, hd, hread⟩ :=
    exists_regular_harmonic_imaginary_potential (u ∘ E.symm) (E a) v hu hv
      E.target (E.open_target.mem_nhds hEa)
  have hstrict := (hq (E a) (mem_ball_self hr)).hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let Q := hstrict.toOpenPartialHomeomorph q
  let f := Q.restr (ball (E a) r)
  let e := E.trans f
  have haQ : E a ∈ Q.source := hstrict.mem_toOpenPartialHomeomorph_source
  have haf : E a ∈ f.source := by
    rw [Q.restr_source' _ isOpen_ball]
    exact ⟨haQ, mem_ball_self hr⟩
  have hae : a ∈ e.source := ⟨haE, haf⟩
  apply nonempty_twoSidedCurvePlaque_of_imaginary_coordinate e u a hae
  intro x hx
  have hxf : E x ∈ f.source := hx.2
  rw [Q.restr_source' _ isOpen_ball] at hxf
  have h := hread (E x) hxf.2
  change u (E.symm (E x)) = (q (E x)).im at h
  rw [E.left_inv hx.1] at h
  exact h

/-- The actual harmonic plaque can be chosen inside any prescribed open
neighbourhood. This locality permits restriction to components of complements. -/
theorem exists_twoSidedCurvePlaque_regular_surface_harmonic_within
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (u : M → ℝ) (a : M) (hu : RiemannDynamics.MHarmonicAt u a)
    (hreg : fderiv ℝ (u ∘ (chartAt ℂ a).symm) (chartAt ℂ a a) ≠ 0)
    (U : Set M) (hU : IsOpen U) (haU : a ∈ U) :
    ∃ P : TwoSidedCurvePlaque (levelComponent u a) a, P.neighborhood ⊆ U := by
  let E := (chartAt ℂ a).restr U
  have haE : a ∈ E.source := by
    rw [OpenPartialHomeomorph.restr_source' _ U hU]
    exact ⟨mem_chart_source ℂ a, haU⟩
  have hEa : E a ∈ E.target := E.map_source haE
  obtain ⟨v, hv⟩ : ∃ v : ℂ, fderiv ℝ (u ∘ E.symm) (E a) v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hreg
    ext v
    exact hn v
  obtain ⟨r, q, hr, hb, hq, hd, hread⟩ :=
    exists_regular_harmonic_imaginary_potential (u ∘ E.symm) (E a) v hu hv
      E.target (E.open_target.mem_nhds hEa)
  have hstrict := (hq (E a) (mem_ball_self hr)).hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let Q := hstrict.toOpenPartialHomeomorph q
  let f := Q.restr (ball (E a) r)
  let e := E.trans f
  have haQ : E a ∈ Q.source := hstrict.mem_toOpenPartialHomeomorph_source
  have haf : E a ∈ f.source := by
    rw [Q.restr_source' _ isOpen_ball]
    exact ⟨haQ, mem_ball_self hr⟩
  have hae : a ∈ e.source := ⟨haE, haf⟩
  have hcoord : ∀ x ∈ e.source, u x = (e x).im := by
    intro x hx
    have hxf : E x ∈ f.source := hx.2
    rw [Q.restr_source' _ isOpen_ball] at hxf
    have h := hread (E x) hxf.2
    change u (E.symm (E x)) = (q (E x)).im at h
    rw [E.left_inv hx.1] at h
    exact h
  obtain ⟨P, hP⟩ := exists_twoSidedCurvePlaque_of_imaginary_coordinate e u a hae hcoord
  refine ⟨P, ?_⟩
  intro x hx
  have hxE : x ∈ E.source := (hP hx).1
  rw [OpenPartialHomeomorph.restr_source' _ U hU] at hxE
  exact hxE.2

end MCWDClassification


