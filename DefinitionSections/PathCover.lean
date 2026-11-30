module
public import Mathlib
public import DefinitionSections.Geometry

@[expose] public section
noncomputable section
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators OnePoint unitInterval
universe u v w

/-! Statement data for PathCover. Source: source/MCWD.pdf. -/
open Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace RiemannDynamics

variable {M : Type*} [TopologicalSpace M]

                                                                             
                                           
structure PathCover (x₀ : M) where
                                          
  pt : M
                                                                        
  cls : Path.Homotopic.Quotient x₀ pt

variable (x₀ : M)

                                                                     
def pathCoverProj (pc : PathCover x₀) : M := pc.pt

                                                                             
                                                 
def pathCoverSheet (pc : PathCover x₀) (U : Set M) : Set (PathCover x₀) :=
  {qc | ∃ η : Path pc.pt qc.pt, (∀ t, η t ∈ U) ∧
    qc.cls = pc.cls.trans (Path.Homotopic.Quotient.mk η)}

                                                                          
                           
instance : TopologicalSpace (PathCover x₀) :=
  TopologicalSpace.generateFrom
    {s | ∃ (pc : PathCover x₀) (U : Set M), IsOpen U ∧ pc.pt ∈ U ∧
      s = pathCoverSheet x₀ pc U}

                                                                        
        
def pathCoverBase : PathCover x₀ := ⟨x₀, Path.Homotopic.Quotient.mk (Path.refl x₀)⟩

                                                                            
                                             
noncomputable def pathCoverDeck (γ : Path.Homotopic.Quotient x₀ x₀) (pc : PathCover x₀) :
    PathCover x₀ :=
  ⟨pc.pt, γ.trans pc.cls⟩

                                                                                      
                                                                      
theorem pathCoverProj_deck (γ : Path.Homotopic.Quotient x₀ x₀)
    (pc : PathCover x₀) :
    pathCoverProj x₀ (pathCoverDeck x₀ γ pc) = pathCoverProj x₀ pc := rfl

variable [ChartedSpace ℂ M]

                                                                           
                                  
theorem pathCoverProj_isCoveringMap : IsCoveringMap (pathCoverProj x₀) := by
  classical
                                                                                       
                                                                                       
  have hdisc : ∀ (y : M) (W : Set M), IsOpen W → y ∈ W →
      ∃ V : Set M, V ⊆ W ∧ IsOpen V ∧ y ∈ V ∧
        (∀ z, z ∈ V → ∀ w, w ∈ V → ∃ η : Path z w, ∀ t, η t ∈ V) ∧
        (∀ (a b : M) (η₁ η₂ : Path a b), (∀ t, η₁ t ∈ V) → (∀ t, η₂ t ∈ V) →
          Path.Homotopic.Quotient.mk η₁ = Path.Homotopic.Quotient.mk η₂) := by
    intro y W hW hyW
    set φ := chartAt ℂ y
    have hy : y ∈ φ.source := mem_chart_source ℂ y
    have hOopen : IsOpen (φ.target ∩ φ.symm ⁻¹' (W ∩ φ.source)) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (hW.inter φ.open_source)
    have hyO : φ y ∈ φ.target ∩ φ.symm ⁻¹' (W ∩ φ.source) := by
      refine ⟨φ.map_source hy, ?_⟩
      rw [Set.mem_preimage, φ.left_inv hy]
      exact ⟨hyW, hy⟩
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hOopen (φ y) hyO
    have hmemV : ∀ c ∈ Metric.ball (φ y) r,
        φ.symm c ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ y) r := by
      intro c hc
      refine ⟨φ.map_target (hball hc).1, ?_⟩
      rw [Set.mem_preimage, φ.right_inv (hball hc).1]
      exact hc
    refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ y) r, ?_, ?_, ⟨hy, ?_⟩, ?_, ?_⟩
    · intro z hz
      have h3 : φ.symm (φ z) ∈ W ∩ φ.source := (hball hz.2).2
      rw [φ.left_inv hz.1] at h3
      exact h3.1
    · exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    · exact Metric.mem_ball_self hr0
    · intro z hz w hw
      have hcm : ∀ t : I, (1 - (t : ℝ)) • φ z + (t : ℝ) • φ w ∈ Metric.ball (φ y) r := by
        intro t
        have h1 : (0 : ℝ) ≤ 1 - (t : ℝ) := by
          have := t.2.2
          linarith
        exact (convex_ball (φ y) r) hz.2 hw.2 h1 t.2.1 (by ring)
      have hcombo : Continuous fun t : I => (1 - (t : ℝ)) • φ z + (t : ℝ) • φ w := by
        have hcoe : Continuous fun t : I => (t : ℝ) := continuous_subtype_val
        have h2 : Continuous fun t : I =>
            ((1 - (t : ℝ) : ℝ) : ℂ) * φ z + ((t : ℝ) : ℂ) * φ w :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub hcoe)).mul
            continuous_const).add ((Complex.continuous_ofReal.comp hcoe).mul continuous_const)
        refine h2.congr fun t => ?_
        rw [Complex.real_smul, Complex.real_smul]
      refine ⟨⟨⟨fun t => φ.symm ((1 - (t : ℝ)) • φ z + (t : ℝ) • φ w), ?_⟩, ?_, ?_⟩, ?_⟩
      · exact φ.continuousOn_symm.comp_continuous hcombo fun t => (hball (hcm t)).1
      · change φ.symm ((1 - ((0 : I) : ℝ)) • φ z + ((0 : I) : ℝ) • φ w) = z
        norm_num
        exact φ.left_inv hz.1
      · change φ.symm ((1 - ((1 : I) : ℝ)) • φ z + ((1 : I) : ℝ) • φ w) = w
        norm_num
        exact φ.left_inv hw.1
      · intro t
        exact hmemV _ (hcm t)
    · intro a b η₁ η₂ hη₁ hη₂
      have hcm : ∀ st : I × I,
          (1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2) ∈
            Metric.ball (φ y) r := by
        intro st
        have h1 : (0 : ℝ) ≤ 1 - (st.1 : ℝ) := by
          have := st.1.2.2
          linarith
        exact (convex_ball (φ y) r) (hη₁ st.2).2 (hη₂ st.2).2 h1 st.1.2.1 (by ring)
      have hc1 : Continuous fun st : I × I => φ (η₁ st.2) :=
        φ.continuousOn.comp_continuous (η₁.continuous.comp continuous_snd)
          fun st => (hη₁ st.2).1
      have hc2 : Continuous fun st : I × I => φ (η₂ st.2) :=
        φ.continuousOn.comp_continuous (η₂.continuous.comp continuous_snd)
          fun st => (hη₂ st.2).1
      have hcombo : Continuous fun st : I × I =>
          (1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2) := by
        have hcoe : Continuous fun st : I × I => (st.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun st : I × I =>
            ((1 - (st.1 : ℝ) : ℝ) : ℂ) * φ (η₁ st.2) + ((st.1 : ℝ) : ℂ) * φ (η₂ st.2) :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub hcoe)).mul hc1).add
            ((Complex.continuous_ofReal.comp hcoe).mul hc2)
        refine h2.congr fun st => ?_
        rw [Complex.real_smul, Complex.real_smul]
      refine Quotient.sound ⟨⟨⟨⟨fun st =>
        φ.symm ((1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2)), ?_⟩, ?_, ?_⟩, ?_⟩⟩
      · exact φ.continuousOn_symm.comp_continuous hcombo fun st => (hball (hcm st)).1
      · intro t
        change φ.symm ((1 - ((0 : I) : ℝ)) • φ (η₁ t) + ((0 : I) : ℝ) • φ (η₂ t)) = η₁ t
        norm_num
        exact φ.left_inv (hη₁ t).1
      · intro t
        change φ.symm ((1 - ((1 : I) : ℝ)) • φ (η₁ t) + ((1 : I) : ℝ) • φ (η₂ t)) = η₂ t
        norm_num
        exact φ.left_inv (hη₂ t).1
      · intro s t ht
        have hcoinc : η₁ t = η₂ t := by
          rcases ht with h0 | h1
          · rw [h0, η₁.source, η₂.source]
          · rw [Set.mem_singleton_iff] at h1
            rw [h1, η₁.target, η₂.target]
        have hmemsrc : η₁ t ∈ φ.source := (hη₁ t).1
        change φ.symm ((1 - (s : ℝ)) • φ (η₁ t) + (s : ℝ) • φ (η₂ t)) = η₁ t
        rw [← hcoinc]
        have hone : (1 - (s : ℝ)) • φ (η₁ t) + (s : ℝ) • φ (η₁ t) = φ (η₁ t) := by
          module
        rw [hone]
        exact φ.left_inv hmemsrc
                                                              
  have htmem : ∀ (S : Set M) {a b c : M} (p : Path a b) (q : Path b c),
      (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → ∀ t, (p.trans q) t ∈ S := by
    intro S a b c p q hp hq t
    have h := Set.mem_range_self (f := ⇑(p.trans q)) t
    rw [Path.trans_range] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ hp s
    · exact hs ▸ hq s
                                                
  have hq1 : ∀ {a b c : M} (p : Path a b) (q : Path b c),
      Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk q) = Path.Homotopic.Quotient.mk (p.trans q) := by
    intros
    rfl
                                                           
  have hsheet_open : ∀ (qc : PathCover x₀) (U : Set M), IsOpen U → qc.pt ∈ U →
      IsOpen (pathCoverSheet x₀ qc U) := fun qc U hU hqU =>
    isOpen_generateFrom_of_mem ⟨qc, U, hU, hqU, rfl⟩
                                       
  have hsheet_self : ∀ (qc : PathCover x₀) (U : Set M), qc.pt ∈ U →
      qc ∈ pathCoverSheet x₀ qc U := fun qc U hqU =>
    ⟨Path.refl qc.pt, fun _ => hqU, (Path.Homotopic.Quotient.trans_refl qc.cls).symm⟩
                                                           
  have hsheet_pt : ∀ (qc rc : PathCover x₀) (U : Set M), rc ∈ pathCoverSheet x₀ qc U →
      rc.pt ∈ U := by
    intro qc rc U h
    obtain ⟨η, hη, -⟩ := h
    exact η.target ▸ hη 1
                                  
  have hproj_cont : Continuous (pathCoverProj x₀) := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_iff_forall_mem_open]
    intro qc hqc
    obtain ⟨V, hVsub, hVopen, hqV, -, -⟩ := hdisc qc.pt W hW hqc
    exact ⟨pathCoverSheet x₀ qc V, fun rc hrc => hVsub (hsheet_pt qc rc V hrc),
      hsheet_open qc V hVopen hqV, hsheet_self qc V hqV⟩
                                                                        
  have hslice : ∀ (rc : PathCover x₀) (V : Set M), IsOpen V → ∀ hrcV : rc.pt ∈ V,
      ∀ lin : ∀ z, z ∈ V → ∀ w, w ∈ V → Path z w,
      (∀ z hz w hw t, lin z hz w hw t ∈ V) →
      (∀ (a b : M) (η₁ η₂ : Path a b), (∀ t, η₁ t ∈ V) → (∀ t, η₂ t ∈ V) →
        Path.Homotopic.Quotient.mk η₁ = Path.Homotopic.Quotient.mk η₂) →
      Continuous fun y : ↥V =>
        (⟨y.val, rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV y.val y.2))⟩ :
          PathCover x₀) := by
    intro rc V hVopen hrcV lin hlin hhomo
    refine continuous_generateFrom_iff.mpr ?_
    rintro s ⟨pc, U, hUopen, -, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨η₀, hη₀, hcls₀⟩ := hy
    have hcls₀' : rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV y.val y.2)) =
        pc.cls.trans (Path.Homotopic.Quotient.mk η₀) := hcls₀
    have hyU : (y : M) ∈ U := by
      have h := hη₀ 1
      rw [η₀.target] at h
      exact h
    obtain ⟨V', hV'sub, hV'open, hyV', hlin', hhomo'⟩ :=
      hdisc y.val (U ∩ V) (hUopen.inter hVopen) ⟨hyU, y.2⟩
    choose lin' hlin' using hlin'
    refine ⟨Subtype.val ⁻¹' V', fun w hw => ?_, hV'open.preimage continuous_subtype_val, hyV'⟩
    refine ⟨η₀.trans (lin' y.val hyV' w.val hw),
      htmem U η₀ (lin' y.val hyV' w.val hw) hη₀ (fun t => (hV'sub (hlin' _ _ _ _ t)).1), ?_⟩
    have hstep : Path.Homotopic.Quotient.mk (lin rc.pt hrcV w.val w.2) =
        Path.Homotopic.Quotient.mk ((lin rc.pt hrcV y.val y.2).trans (lin' y.val hyV' w.val hw)) :=
      hhomo _ _ _ _ (fun t => hlin _ _ _ _ t)
        (htmem V _ _ (fun t => hlin _ _ _ _ t) fun t => (hV'sub (hlin' _ _ _ _ t)).2)
    have hfin : rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV w.val w.2)) =
        pc.cls.trans (Path.Homotopic.Quotient.mk (η₀.trans (lin' y.val hyV' w.val hw))) := by
      rw [hstep, ← hq1 (lin rc.pt hrcV y.val y.2) (lin' y.val hyV' w.val hw),
        ← Path.Homotopic.Quotient.trans_assoc, hcls₀', Path.Homotopic.Quotient.trans_assoc,
        hq1]
    exact hfin
                                                
  intro x
  obtain ⟨V, -, hVopen, hxV, hlinE, hhomo⟩ := hdisc x Set.univ isOpen_univ (Set.mem_univ x)
  choose lin hlin using hlinE
  let this : TopologicalSpace (Path.Homotopic.Quotient x₀ x) := ⊥
  have : DiscreteTopology (Path.Homotopic.Quotient x₀ x) := ⟨rfl⟩
                                                             
  have hret : ∀ (qc : PathCover x₀) (hq : qc.pt ∈ V) (rc : PathCover x₀),
      rc ∈ pathCoverSheet x₀ qc V → ∀ hr : rc.pt ∈ V,
      rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hr x hxV)) =
        qc.cls.trans (Path.Homotopic.Quotient.mk (lin qc.pt hq x hxV)) := by
    intro qc hq rc hrc hr
    obtain ⟨η, hη, hcls⟩ := hrc
    have hcls' : rc.cls = qc.cls.trans (Path.Homotopic.Quotient.mk η) := hcls
    rw [hcls', Path.Homotopic.Quotient.trans_assoc, hq1 η (lin rc.pt hr x hxV),
      hhomo _ _ (η.trans (lin rc.pt hr x hxV)) (lin qc.pt hq x hxV)
        (htmem V η (lin rc.pt hr x hxV) hη fun t => hlin _ _ _ _ t)
        fun t => hlin _ _ _ _ t]
                                                        
  have hpreV : IsOpen (pathCoverProj x₀ ⁻¹' V) := by
    rw [isOpen_iff_forall_mem_open]
    intro qc hqc
    exact ⟨pathCoverSheet x₀ qc V, fun rc hrc => hsheet_pt qc rc V hrc,
      hsheet_open qc V hVopen hqc, hsheet_self qc V hqc⟩
  suffices hev : IsEvenlyCovered (pathCoverProj x₀) x (Path.Homotopic.Quotient x₀ x) from
    hev.to_isEvenlyCovered_preimage
  refine ⟨inferInstance, V, hxV, hVopen, hpreV, ?_⟩
  refine ⟨{ toFun := fun qc =>
              (⟨pathCoverProj x₀ qc.val, qc.2⟩,
                qc.val.cls.trans (Path.Homotopic.Quotient.mk (lin qc.val.pt qc.2 x hxV)))
            invFun := fun p =>
              ⟨⟨p.1.val, p.2.trans (Path.Homotopic.Quotient.mk (lin x hxV p.1.val p.1.2))⟩, p.1.2⟩
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · rintro ⟨⟨pt, cls⟩, hq⟩
    have hloop : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (lin pt hq x hxV))
        (Path.Homotopic.Quotient.mk (lin x hxV pt hq)) = Path.Homotopic.Quotient.refl pt := by
      rw [hq1]
      exact hhomo _ _ _ _
        (htmem V (lin pt hq x hxV) (lin x hxV pt hq) (fun t => hlin _ _ _ _ t)
          fun t => hlin _ _ _ _ t)
        fun _ => hq
    have hC : (cls.trans (Path.Homotopic.Quotient.mk (lin pt hq x hxV))).trans
        (Path.Homotopic.Quotient.mk (lin x hxV pt hq)) = cls := by
      rw [Path.Homotopic.Quotient.trans_assoc, hloop, Path.Homotopic.Quotient.trans_refl]
    exact Subtype.ext (congrArg (PathCover.mk pt) hC)
  · rintro ⟨⟨y, hy⟩, c⟩
    have hloop : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (lin x hxV y hy))
        (Path.Homotopic.Quotient.mk (lin y hy x hxV)) = Path.Homotopic.Quotient.refl x := by
      rw [hq1]
      exact hhomo _ _ _ _
        (htmem V (lin x hxV y hy) (lin y hy x hxV) (fun t => hlin _ _ _ _ t)
          fun t => hlin _ _ _ _ t)
        fun _ => hxV
    have hC : (c.trans (Path.Homotopic.Quotient.mk (lin x hxV y hy))).trans
        (Path.Homotopic.Quotient.mk (lin y hy x hxV)) = c := by
      rw [Path.Homotopic.Quotient.trans_assoc, hloop, Path.Homotopic.Quotient.trans_refl]
    exact Prod.ext (Subtype.ext rfl) hC
  · refine Continuous.prodMk
      ((hproj_cont.comp continuous_subtype_val).subtype_mk fun qc => qc.2) ?_
    rw [continuous_discrete_rng]
    intro b
    rw [isOpen_iff_forall_mem_open]
    intro qc hqc
    refine ⟨Subtype.val ⁻¹' pathCoverSheet x₀ qc.val V, fun rc hrc => ?_,
      (hsheet_open qc.val V hVopen qc.2).preimage continuous_subtype_val,
      hsheet_self qc.val V qc.2⟩
    have h1 : rc.val.cls.trans (Path.Homotopic.Quotient.mk (lin rc.val.pt rc.2 x hxV)) =
        qc.val.cls.trans (Path.Homotopic.Quotient.mk (lin qc.val.pt qc.2 x hxV)) :=
      hret qc.val qc.2 rc.val hrc rc.2
    have h2 : qc.val.cls.trans (Path.Homotopic.Quotient.mk (lin qc.val.pt qc.2 x hxV)) = b := hqc
    exact h1.trans h2
  · rw [continuous_prod_of_discrete_right]
    intro c
    exact (hslice ⟨x, c⟩ V hVopen hxV lin hlin hhomo).subtype_mk fun y => y.2

                                                                         
                                                                             
                   
theorem exists_pathCover_openPartialHomeomorph (pc : PathCover x₀) :
    ∃ e : OpenPartialHomeomorph (PathCover x₀) M, pc ∈ e.source ∧
      (∀ qc ∈ e.source, e qc = pathCoverProj x₀ qc) ∧
      e.target ⊆ (chartAt ℂ (pathCoverProj x₀ pc)).source := by
  classical
                                                                                       
                                                                                       
  have hdisc : ∀ (y : M) (W : Set M), IsOpen W → y ∈ W →
      ∃ V : Set M, V ⊆ W ∧ IsOpen V ∧ y ∈ V ∧
        (∀ z, z ∈ V → ∀ w, w ∈ V → ∃ η : Path z w, ∀ t, η t ∈ V) ∧
        (∀ (a b : M) (η₁ η₂ : Path a b), (∀ t, η₁ t ∈ V) → (∀ t, η₂ t ∈ V) →
          Path.Homotopic.Quotient.mk η₁ = Path.Homotopic.Quotient.mk η₂) := by
    intro y W hW hyW
    set φ := chartAt ℂ y
    have hy : y ∈ φ.source := mem_chart_source ℂ y
    have hOopen : IsOpen (φ.target ∩ φ.symm ⁻¹' (W ∩ φ.source)) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (hW.inter φ.open_source)
    have hyO : φ y ∈ φ.target ∩ φ.symm ⁻¹' (W ∩ φ.source) := by
      refine ⟨φ.map_source hy, ?_⟩
      rw [Set.mem_preimage, φ.left_inv hy]
      exact ⟨hyW, hy⟩
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hOopen (φ y) hyO
    have hmemV : ∀ c ∈ Metric.ball (φ y) r,
        φ.symm c ∈ φ.source ∩ φ ⁻¹' Metric.ball (φ y) r := by
      intro c hc
      refine ⟨φ.map_target (hball hc).1, ?_⟩
      rw [Set.mem_preimage, φ.right_inv (hball hc).1]
      exact hc
    refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ y) r, ?_, ?_, ⟨hy, ?_⟩, ?_, ?_⟩
    · intro z hz
      have h3 : φ.symm (φ z) ∈ W ∩ φ.source := (hball hz.2).2
      rw [φ.left_inv hz.1] at h3
      exact h3.1
    · exact φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    · exact Metric.mem_ball_self hr0
    · intro z hz w hw
      have hcm : ∀ t : I, (1 - (t : ℝ)) • φ z + (t : ℝ) • φ w ∈ Metric.ball (φ y) r := by
        intro t
        have h1 : (0 : ℝ) ≤ 1 - (t : ℝ) := by
          have := t.2.2
          linarith
        exact (convex_ball (φ y) r) hz.2 hw.2 h1 t.2.1 (by ring)
      have hcombo : Continuous fun t : I => (1 - (t : ℝ)) • φ z + (t : ℝ) • φ w := by
        have hcoe : Continuous fun t : I => (t : ℝ) := continuous_subtype_val
        have h2 : Continuous fun t : I =>
            ((1 - (t : ℝ) : ℝ) : ℂ) * φ z + ((t : ℝ) : ℂ) * φ w :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub hcoe)).mul
            continuous_const).add ((Complex.continuous_ofReal.comp hcoe).mul continuous_const)
        refine h2.congr fun t => ?_
        rw [Complex.real_smul, Complex.real_smul]
      refine ⟨⟨⟨fun t => φ.symm ((1 - (t : ℝ)) • φ z + (t : ℝ) • φ w), ?_⟩, ?_, ?_⟩, ?_⟩
      · exact φ.continuousOn_symm.comp_continuous hcombo fun t => (hball (hcm t)).1
      · change φ.symm ((1 - ((0 : I) : ℝ)) • φ z + ((0 : I) : ℝ) • φ w) = z
        norm_num
        exact φ.left_inv hz.1
      · change φ.symm ((1 - ((1 : I) : ℝ)) • φ z + ((1 : I) : ℝ) • φ w) = w
        norm_num
        exact φ.left_inv hw.1
      · intro t
        exact hmemV _ (hcm t)
    · intro a b η₁ η₂ hη₁ hη₂
      have hcm : ∀ st : I × I,
          (1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2) ∈
            Metric.ball (φ y) r := by
        intro st
        have h1 : (0 : ℝ) ≤ 1 - (st.1 : ℝ) := by
          have := st.1.2.2
          linarith
        exact (convex_ball (φ y) r) (hη₁ st.2).2 (hη₂ st.2).2 h1 st.1.2.1 (by ring)
      have hc1 : Continuous fun st : I × I => φ (η₁ st.2) :=
        φ.continuousOn.comp_continuous (η₁.continuous.comp continuous_snd)
          fun st => (hη₁ st.2).1
      have hc2 : Continuous fun st : I × I => φ (η₂ st.2) :=
        φ.continuousOn.comp_continuous (η₂.continuous.comp continuous_snd)
          fun st => (hη₂ st.2).1
      have hcombo : Continuous fun st : I × I =>
          (1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2) := by
        have hcoe : Continuous fun st : I × I => (st.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun st : I × I =>
            ((1 - (st.1 : ℝ) : ℝ) : ℂ) * φ (η₁ st.2) + ((st.1 : ℝ) : ℂ) * φ (η₂ st.2) :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub hcoe)).mul hc1).add
            ((Complex.continuous_ofReal.comp hcoe).mul hc2)
        refine h2.congr fun st => ?_
        rw [Complex.real_smul, Complex.real_smul]
      refine Quotient.sound ⟨⟨⟨⟨fun st =>
        φ.symm ((1 - (st.1 : ℝ)) • φ (η₁ st.2) + (st.1 : ℝ) • φ (η₂ st.2)), ?_⟩, ?_, ?_⟩, ?_⟩⟩
      · exact φ.continuousOn_symm.comp_continuous hcombo fun st => (hball (hcm st)).1
      · intro t
        change φ.symm ((1 - ((0 : I) : ℝ)) • φ (η₁ t) + ((0 : I) : ℝ) • φ (η₂ t)) = η₁ t
        norm_num
        exact φ.left_inv (hη₁ t).1
      · intro t
        change φ.symm ((1 - ((1 : I) : ℝ)) • φ (η₁ t) + ((1 : I) : ℝ) • φ (η₂ t)) = η₂ t
        norm_num
        exact φ.left_inv (hη₂ t).1
      · intro s t ht
        have hcoinc : η₁ t = η₂ t := by
          rcases ht with h0 | h1
          · rw [h0, η₁.source, η₂.source]
          · rw [Set.mem_singleton_iff] at h1
            rw [h1, η₁.target, η₂.target]
        have hmemsrc : η₁ t ∈ φ.source := (hη₁ t).1
        change φ.symm ((1 - (s : ℝ)) • φ (η₁ t) + (s : ℝ) • φ (η₂ t)) = η₁ t
        rw [← hcoinc]
        have hone : (1 - (s : ℝ)) • φ (η₁ t) + (s : ℝ) • φ (η₁ t) = φ (η₁ t) := by
          module
        rw [hone]
        exact φ.left_inv hmemsrc
                                                              
  have htmem : ∀ (S : Set M) {a b c : M} (p : Path a b) (q : Path b c),
      (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → ∀ t, (p.trans q) t ∈ S := by
    intro S a b c p q hp hq t
    have h := Set.mem_range_self (f := ⇑(p.trans q)) t
    rw [Path.trans_range] at h
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ hp s
    · exact hs ▸ hq s
                                                
  have hq1 : ∀ {a b c : M} (p : Path a b) (q : Path b c),
      Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk q) = Path.Homotopic.Quotient.mk (p.trans q) := by
    intros
    rfl
                                                           
  have hsheet_open : ∀ (qc : PathCover x₀) (U : Set M), IsOpen U → qc.pt ∈ U →
      IsOpen (pathCoverSheet x₀ qc U) := fun qc U hU hqU =>
    isOpen_generateFrom_of_mem ⟨qc, U, hU, hqU, rfl⟩
                                       
  have hsheet_self : ∀ (qc : PathCover x₀) (U : Set M), qc.pt ∈ U →
      qc ∈ pathCoverSheet x₀ qc U := fun qc U hqU =>
    ⟨Path.refl qc.pt, fun _ => hqU, (Path.Homotopic.Quotient.trans_refl qc.cls).symm⟩
                                                           
  have hsheet_pt : ∀ (qc rc : PathCover x₀) (U : Set M), rc ∈ pathCoverSheet x₀ qc U →
      rc.pt ∈ U := by
    intro qc rc U h
    obtain ⟨η, hη, -⟩ := h
    exact η.target ▸ hη 1
                                  
  have hproj_cont : Continuous (pathCoverProj x₀) := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_iff_forall_mem_open]
    intro qc hqc
    obtain ⟨V, hVsub, hVopen, hqV, -, -⟩ := hdisc qc.pt W hW hqc
    exact ⟨pathCoverSheet x₀ qc V, fun rc hrc => hVsub (hsheet_pt qc rc V hrc),
      hsheet_open qc V hVopen hqV, hsheet_self qc V hqV⟩
                                                                        
  have hslice : ∀ (rc : PathCover x₀) (V : Set M), IsOpen V → ∀ hrcV : rc.pt ∈ V,
      ∀ lin : ∀ z, z ∈ V → ∀ w, w ∈ V → Path z w,
      (∀ z hz w hw t, lin z hz w hw t ∈ V) →
      (∀ (a b : M) (η₁ η₂ : Path a b), (∀ t, η₁ t ∈ V) → (∀ t, η₂ t ∈ V) →
        Path.Homotopic.Quotient.mk η₁ = Path.Homotopic.Quotient.mk η₂) →
      Continuous fun y : ↥V =>
        (⟨y.val, rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV y.val y.2))⟩ :
          PathCover x₀) := by
    intro rc V hVopen hrcV lin hlin hhomo
    refine continuous_generateFrom_iff.mpr ?_
    rintro s ⟨pc, U, hUopen, -, rfl⟩
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨η₀, hη₀, hcls₀⟩ := hy
    have hcls₀' : rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV y.val y.2)) =
        pc.cls.trans (Path.Homotopic.Quotient.mk η₀) := hcls₀
    have hyU : (y : M) ∈ U := by
      have h := hη₀ 1
      rw [η₀.target] at h
      exact h
    obtain ⟨V', hV'sub, hV'open, hyV', hlin', hhomo'⟩ :=
      hdisc y.val (U ∩ V) (hUopen.inter hVopen) ⟨hyU, y.2⟩
    choose lin' hlin' using hlin'
    refine ⟨Subtype.val ⁻¹' V', fun w hw => ?_, hV'open.preimage continuous_subtype_val, hyV'⟩
    refine ⟨η₀.trans (lin' y.val hyV' w.val hw),
      htmem U η₀ (lin' y.val hyV' w.val hw) hη₀ (fun t => (hV'sub (hlin' _ _ _ _ t)).1), ?_⟩
    have hstep : Path.Homotopic.Quotient.mk (lin rc.pt hrcV w.val w.2) =
        Path.Homotopic.Quotient.mk ((lin rc.pt hrcV y.val y.2).trans (lin' y.val hyV' w.val hw)) :=
      hhomo _ _ _ _ (fun t => hlin _ _ _ _ t)
        (htmem V _ _ (fun t => hlin _ _ _ _ t) fun t => (hV'sub (hlin' _ _ _ _ t)).2)
    have hfin : rc.cls.trans (Path.Homotopic.Quotient.mk (lin rc.pt hrcV w.val w.2)) =
        pc.cls.trans (Path.Homotopic.Quotient.mk (η₀.trans (lin' y.val hyV' w.val hw))) := by
      rw [hstep, ← hq1 (lin rc.pt hrcV y.val y.2) (lin' y.val hyV' w.val hw),
        ← Path.Homotopic.Quotient.trans_assoc, hcls₀', Path.Homotopic.Quotient.trans_assoc,
        hq1]
    exact hfin
                                                                                      
  obtain ⟨V, hVsub, hVopen, hpcV, hlinE, hhomo⟩ :=
    hdisc (pathCoverProj x₀ pc) (chartAt ℂ (pathCoverProj x₀ pc)).source
      (chartAt ℂ (pathCoverProj x₀ pc)).open_source (mem_chart_source ℂ (pathCoverProj x₀ pc))
  choose lin hlin using hlinE
  refine ⟨{ toFun := pathCoverProj x₀
            invFun := fun y =>
              if h : y ∈ V then
                ⟨y, pc.cls.trans (Path.Homotopic.Quotient.mk (lin pc.pt hpcV y h))⟩
              else pc
            source := pathCoverSheet x₀ pc V
            target := V
            map_source' := fun qc hqc => hsheet_pt pc qc V hqc
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := hsheet_open pc V hVopen hpcV
            open_target := hVopen
            continuousOn_toFun := hproj_cont.continuousOn
            continuousOn_invFun := ?_ },
        hsheet_self pc V hpcV, fun qc _ => rfl, hVsub⟩
  · intro y hy
    rw [dite_eq_left hy]
    exact ⟨lin pc.pt hpcV y hy, fun t => hlin _ _ _ _ t, rfl⟩
  · intro qc hqc
    obtain ⟨η, hη, hcls⟩ := hqc
    have hcls' : qc.cls = pc.cls.trans (Path.Homotopic.Quotient.mk η) := hcls
    have hq : pathCoverProj x₀ qc ∈ V := by
      have h := hη 1
      rw [η.target] at h
      exact h
    have hfin : pc.cls.trans
        (Path.Homotopic.Quotient.mk (lin pc.pt hpcV (pathCoverProj x₀ qc) hq)) = qc.cls := by
      rw [hhomo _ _ (lin pc.pt hpcV (pathCoverProj x₀ qc) hq) η
        (fun t => hlin _ _ _ _ t) hη]
      exact hcls'.symm
    change (if h : pathCoverProj x₀ qc ∈ V then
        (⟨pathCoverProj x₀ qc,
          pc.cls.trans (Path.Homotopic.Quotient.mk (lin pc.pt hpcV (pathCoverProj x₀ qc) h))⟩ :
            PathCover x₀)
      else pc) = qc
    rw [dite_eq_left hq]
    exact congrArg (PathCover.mk (pathCoverProj x₀ qc)) hfin
  · intro y hy
    rw [dite_eq_left hy]
    rfl
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hslice pc V hVopen hpcV lin hlin hhomo).congr fun y => ?_
    change (⟨y.val, pc.cls.trans (Path.Homotopic.Quotient.mk (lin pc.pt hpcV y.val y.2))⟩ :
        PathCover x₀) =
      if h : (y : M) ∈ V then
        ⟨(y : M), pc.cls.trans (Path.Homotopic.Quotient.mk (lin pc.pt hpcV (y : M) h))⟩
      else pc
    rw [dite_eq_left y.2]
noncomputable instance : ChartedSpace ℂ (PathCover x₀) where
  atlas := ⋃ pc : PathCover x₀,
    {(Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc)) ≫ₕ
      chartAt ℂ (pathCoverProj x₀ pc)}
  chartAt pc :=
    (Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc)) ≫ₕ
      chartAt ℂ (pathCoverProj x₀ pc)
  mem_chart_source pc := by
    obtain ⟨hmem, heq, htgt⟩ :=
      Classical.choose_spec (exists_pathCover_openPartialHomeomorph x₀ pc)
    refine ⟨hmem, Set.mem_preimage.mpr ?_⟩
    rw [OpenPartialHomeomorph.symm_symm, heq pc hmem]
    exact mem_chart_source ℂ (pathCoverProj x₀ pc)
  chart_mem_atlas pc := Set.mem_iUnion.mpr ⟨pc, rfl⟩

variable [IsManifold 𝓘(ℂ) ω M]

                                                                             
                               
theorem isManifold_pathCover : IsManifold 𝓘(ℂ) ω (PathCover x₀) := by
                                                                                              
                                                                                         
  have key : ∀ (E E' : OpenPartialHomeomorph (PathCover x₀) M)
      (φ φ' : OpenPartialHomeomorph M ℂ), φ ∈ atlas ℂ M → φ' ∈ atlas ℂ M →
      (∀ qc ∈ E.source, E qc = pathCoverProj x₀ qc) →
      (∀ qc ∈ E'.source, E' qc = pathCoverProj x₀ qc) →
      (E ≫ₕ φ).symm ≫ₕ (E' ≫ₕ φ') ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    intro E E' φ φ' hφ hφ' hE hE'
    have hfacts : ∀ z ∈ ((E ≫ₕ φ).symm ≫ₕ (E' ≫ₕ φ')).source,
        z ∈ φ.target ∧ φ.symm z ∈ φ'.source ∧ E' (E.symm (φ.symm z)) = φ.symm z := by
      intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      obtain ⟨hz1, hz2⟩ := hz
      have hz1' : z ∈ φ.target ∧ φ.symm z ∈ E.target := by
        rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target] at hz1
        exact ⟨hz1.1, hz1.2⟩
      rw [Set.mem_preimage, OpenPartialHomeomorph.trans_source] at hz2
      have ha : E.symm (φ.symm z) ∈ E'.source := hz2.1
      have hb : E' (E.symm (φ.symm z)) ∈ φ'.source := hz2.2
      have hqs : E.symm (φ.symm z) ∈ E.source := E.map_target hz1'.2
      have hkey : E' (E.symm (φ.symm z)) = φ.symm z := by
        rw [hE' _ ha, ← hE _ hqs, E.right_inv hz1'.2]
      refine ⟨hz1'.1, ?_, hkey⟩
      rw [← hkey]
      exact hb
    have hopen : IsOpen ((E ≫ₕ φ).symm ≫ₕ (E' ≫ₕ φ')).source :=
      ((E ≫ₕ φ).symm ≫ₕ (E' ≫ₕ φ')).open_source
    have hTmem : φ.symm ≫ₕ φ' ∈ contDiffGroupoid ω 𝓘(ℂ) :=
      (contDiffGroupoid ω 𝓘(ℂ)).compatible hφ hφ'
    refine (contDiffGroupoid ω 𝓘(ℂ)).mem_of_eqOnSource
      (closedUnderRestriction' hTmem hopen) ⟨?_, ?_⟩
    · rw [(φ.symm ≫ₕ φ').restr_source' _ hopen]
      refine (Set.inter_eq_self_of_subset_right ?_).symm
      intro z hz
      obtain ⟨h1, h2, -⟩ := hfacts z hz
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨h1, h2⟩
    · intro z hz
      obtain ⟨-, -, hkey⟩ := hfacts z hz
      exact congrArg (⇑φ') hkey
  have hmem : ∀ c : OpenPartialHomeomorph (PathCover x₀) ℂ,
      c ∈ atlas ℂ (PathCover x₀) → ∃ pc : PathCover x₀,
        c = Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc) ≫ₕ
          chartAt ℂ (pathCoverProj x₀ pc) := by
    intro c hc
    have hc' : c ∈ ⋃ pc : PathCover x₀,
        ({Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc) ≫ₕ
          chartAt ℂ (pathCoverProj x₀ pc)} :
          Set (OpenPartialHomeomorph (PathCover x₀) ℂ)) := hc
    exact Set.mem_iUnion.mp hc'
  have hgr : HasGroupoid (PathCover x₀) (contDiffGroupoid ω 𝓘(ℂ)) := by
    constructor
    intro e e' he he'
    obtain ⟨pc, rfl⟩ := hmem e he
    obtain ⟨pc', rfl⟩ := hmem e' he'
    obtain ⟨-, hEproj, -⟩ :=
      Classical.choose_spec (exists_pathCover_openPartialHomeomorph x₀ pc)
    obtain ⟨-, hE'proj, -⟩ :=
      Classical.choose_spec (exists_pathCover_openPartialHomeomorph x₀ pc')
    exact key _ _ _ _ (chart_mem_atlas ℂ _) (chart_mem_atlas ℂ _) hEproj hE'proj
  exact IsManifold.mk' 𝓘(ℂ) ω (PathCover x₀) (gr := hgr)

instance : IsManifold 𝓘(ℂ) ω (PathCover x₀) := isManifold_pathCover x₀

                                                                           
                                                                       
                                                         
theorem exists_charts_pathCoverProj_comm (pc : PathCover x₀) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (PathCover x₀),
      ∃ f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M,
        pc ∈ e.source ∧ pathCoverProj x₀ pc ∈ f.source ∧
        (∀ qc ∈ e.source, pathCoverProj x₀ qc ∈ f.source) ∧
        ∀ qc ∈ e.source, f (pathCoverProj x₀ qc) = e qc := by
  obtain ⟨-, hproj, -⟩ :=
    Classical.choose_spec (exists_pathCover_openPartialHomeomorph x₀ pc)
  have hsrc : ∀ qc ∈ (chartAt ℂ pc).source,
      qc ∈ (Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc)).source ∧
        Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc) qc ∈
          (chartAt ℂ (pathCoverProj x₀ pc)).source := by
    intro qc hq
    have hq' : qc ∈ (Classical.choose (exists_pathCover_openPartialHomeomorph x₀ pc) ≫ₕ
        chartAt ℂ (pathCoverProj x₀ pc)).source := hq
    rw [OpenPartialHomeomorph.trans_source] at hq'
    exact ⟨hq'.1, hq'.2⟩
  refine ⟨chartAt ℂ pc, IsManifold.chart_mem_maximalAtlas pc,
    chartAt ℂ (pathCoverProj x₀ pc), IsManifold.chart_mem_maximalAtlas _,
    mem_chart_source ℂ pc, mem_chart_source ℂ _, fun qc hq => ?_, fun qc hq => ?_⟩
  · obtain ⟨h1, h2⟩ := hsrc qc hq
    rw [← hproj qc h1]
    exact h2
  · obtain ⟨h1, h2⟩ := hsrc qc hq
    rw [← hproj qc h1]
    rfl
end RiemannDynamics
namespace RiemannDynamics
theorem contMDiff_pathCoverProj {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ω M] (x₀ : M) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (pathCoverProj x₀) := by
  intro pc
  obtain ⟨e, he, f, hf, hpc, hp, hm, hc⟩ := exists_charts_pathCoverProj_comm x₀ pc
  have hA := contMDiffAt_of_mem_maximalAtlas he hpc
  have htarget : e pc ∈ f.target := by
    rw [← hc pc hpc]
    exact f.map_source hp
  have hB := contMDiffAt_symm_of_mem_maximalAtlas hf htarget
  have hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (fun qc : PathCover x₀ => f.symm (e qc)) pc := hB.comp pc hA
  refine hF.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hpc) fun qc hqc => ?_)
  rw [← hc qc hqc]
  exact (f.left_inv (hm qc hqc)).symm
end RiemannDynamics
