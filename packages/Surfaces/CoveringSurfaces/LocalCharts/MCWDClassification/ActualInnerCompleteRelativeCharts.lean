module
public import MCWDClassification.ActualNativeSelectedInnerCornerCharts
public import MCWDClassification.ActualInnerCircleRealCharts
public import MCWDClassification.ActualInnerMiddleRealCharts
public import MCWDClassification.ActualSelectedStripsVertexSeparation
public import MCWDClassification.FiniteClosedObstacleFrontier
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The entire RELATIVE frontier of the SAME actual selected inner region
has real charts, including every bank/circle junction and isolated circle.
The selected vertex filter, other-obstacle exclusion and chart coverage are
derived. ORIGINAL peripheral frontier points remain a separate application. -/
theorem actual_selected_inner_complete_relative_real_charts
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    (V : Finset S) (G H : Finset (Set S)) (hHG : H ⊆ G)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hselected : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S))) :
    let edge : H → G := fun i => ⟨i,hHG i.property⟩
    ∃ Z : Finset ℂ,(Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        let A := W \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier W) ∧ IsOpen A ∧ closure A ∩ Ω ⊆ W ∧
          ∀ x : frontier A,(x : ℂ) ∈ Ω → ∃ q : OpenPartialHomeomorph (frontier A) ℝ,x ∈ q.source := by
  classical
  let edge : H → G := fun i => ⟨i,hHG i.property⟩
  let Z := (V.image (Subtype.val : S → ℂ)).filter (fun z => z ∈ frontier W)
  have hZ : (Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W := by
    ext z
    simp only [Z,Finset.mem_coe,Finset.mem_filter,Finset.mem_image,mem_inter_iff,mem_image]
  have hZsub : Z ⊆ V.image (Subtype.val : S → ℂ) := Finset.filter_subset _ _
  have ht (i : H) : ∀ t ∈ Icc (a (edge i)) (b (edge i)),inverseAxisOffsetCoord (d (edge i)) 0 t ∈ (e (edge i)).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget (edge i)
  have heH (i : H) := actual_selected_axis_edge_endpoints V G H hHG δ e hei d a b hd hab
    htarget hparam hclosed hopen hselected (edge i) i.property
  have hends (i : H) : inverseAxisBank (e (edge i)) (d (edge i)) 0 (a (edge i)) ∈ Z ∧
      inverseAxisBank (e (edge i)) (d (edge i)) 0 (b (edge i)) ∈ Z := by
    change _ ∈ (Z : Set ℂ) ∧ _ ∈ (Z : Set ℂ)
    rw [hZ]
    exact heH i
  have hpZ := (actual_selected_graph_strips_vertex_separation V G H hHG hpair δ e hei d a b hd hab
    htarget hparam hclosed hopen hselected Z hZ zero_lt_one).1
  have hfront (i : H) : inverseAxisBank (e (edge i)) (d (edge i)) 0 '' Ioo (a (edge i)) (b (edge i)) ⊆ frontier W := by
    rintro z ⟨t,htt,rfl⟩
    have hδ : δ (edge i) t ∈ (edge i : Set S) \ (V : Set S) := (hopen (edge i)).symm ▸ ⟨t,htt,rfl⟩
    have hh : (δ (edge i) t : ℂ) ∈ (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) := by
      rw [hselected]
      exact mem_iUnion₂.mpr ⟨i,i.property,δ (edge i) t,hδ,rfl⟩
    have hpt := hparam (edge i) t (Ioo_subset_Icc_self htt)
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add,hpt] using hh.1.1
  have hcover : frontier W ∩ Ω ⊆ (Z : Set ℂ) ∪ ⋃ i : H,
      inverseAxisBank (e (edge i)) (d (edge i)) 0 '' Ioo (a (edge i)) (b (edge i)) := by
    intro x hx
    by_cases hxV : x ∈ (Subtype.val : S → ℂ) '' (V : Set S)
    · exact Or.inl (hZ.symm ▸ ⟨hxV,hx.1⟩)
    · have hh : x ∈ ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) := hselected ▸ ⟨hx,hxV⟩
      obtain ⟨B,hB,y,hy,hxy⟩ := mem_iUnion₂.mp hh
      let i : H := ⟨B,hB⟩
      have hy' : y ∈ δ (edge i) '' Ioo (a (edge i)) (b (edge i)) := hopen (edge i) ▸ hy
      obtain ⟨t,htt,hδ⟩ := hy'
      refine Or.inr (mem_iUnion.mpr ⟨i,t,htt,?_⟩)
      have hp := hparam (edge i) t (Ioo_subset_Icc_self htt)
      have heq : (δ (edge i) t : ℂ) = x := (congrArg Subtype.val hδ).trans hxy
      simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hp.symm.trans heq
  obtain ⟨Rc,ηc,hRc,hηc,hcircle⟩ := actual_selected_inner_exposed_circle_real_charts Z
    (e ∘ edge) (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge) (fun i => hd (edge i)) ht
  obtain ⟨Rk,hRk,hcorner⟩ := actual_native_selected_inner_bank_circle_charts V G hpair δ e hei d a b hd hab htarget hparam hclosed hopen
  refine ⟨Z,hZ,min Rc Rk,lt_min hRc hRk,?_⟩
  intro ρ hρ
  obtain ⟨ηb,hηb,hbase⟩ := exists_selected_axis_strip_inner_regions (Ω := Ω) hW Z
    (fun _ hx => (hZ ▸ hx).2) (e ∘ edge) (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) (fun i => hab (edge i)) ht hfront hcover hρ.1
  obtain ⟨ηm,hηm,hmiddle⟩ := actual_selected_inner_middle_halfplane_charts Z
    (e ∘ edge) (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) (fun i => hab (edge i)) ht hpZ hends hρ.1
  obtain ⟨ηk,hηk,hcorners⟩ := hcorner ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  have hctrl (i : H) := inverse_axis_parallel_banks_uniform_spherical_control (e (edge i))
    (hei (edge i)) (hd (edge i)) (ht i) hρ.1
  choose σ hσ hcoord hcontrol _ using hctrl
  obtain ⟨ηp,hηp,hηple⟩ := finite_positive_family_common_lower_bound σ hσ
  let η := min ηb (min ηm (min ηk (min ηc ηp)))
  have hη : 0 < η := lt_min hηb (lt_min hηm (lt_min hηk (lt_min hηc hηp)))
  have hηb' : η ≤ ηb := min_le_left _ _
  have hηm' : η ≤ ηm := (min_le_right _ _).trans (min_le_left _ _)
  have hηk' : η ≤ ηk := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc' : η ≤ ηc := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηp' : η ≤ ηp := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η,hη,?_⟩
  intro h hh
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  let A := W \ K
  let D := ⋃ p ∈ Z,closedBall p ρ
  let U := ⋃ i : H,axisClosedStrip (e (edge i)) (d (edge i)) (a (edge i)) (b (edge i)) h
  have hb := hbase h ⟨hh.1,hh.2.trans hηb'⟩
  refine ⟨hb.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2,?_⟩
  intro x hxΩ
  have hrel := relative_inner_region_frontier_eq hW hWΩ hb.2.2.2.2
  have hxKW : (x : ℂ) ∈ frontier K ∩ W := hrel ▸ ⟨x.property,hxΩ⟩
  have hxW := hxKW.2
  have hxK : (x : ℂ) ∈ K := by
    have hhx := frontier_subset_closure hxKW.1
    rwa [show closure K = K from hb.1.isClosed.closure_eq] at hhx
  have hnint : (x : ℂ) ∉ interior K := hxKW.1.2
  have hball (p : ℂ) (hp : p ∈ Z) : ball p ρ ⊆ interior K :=
    interior_maximal (fun _ hz => Or.inl (mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall hz⟩)) isOpen_ball
  have hc (i : H) (k : ℝ) (hk : |k| ≤ h) : ∀ t ∈ Icc (a (edge i)) (b (edge i)),
      inverseAxisOffsetCoord (d (edge i)) k t ∈ (e (edge i)).target :=
    hcoord i k (hk.trans (hh.2.trans (hηp'.trans (hηple i))))
  have hcap (i : H) (k : ℝ) (hk : |k| ≤ h) :
      inverseAxisBank (e (edge i)) (d (edge i)) k (a (edge i)) ∈ interior K ∧
      inverseAxisBank (e (edge i)) (d (edge i)) k (b (edge i)) ∈ interior K := by
    have hctl := hcontrol i k (hk.trans (hh.2.trans (hηp'.trans (hηple i))))
    exact ⟨hball _ (hends i).1 (((hctl.2.2 (a (edge i)) (left_mem_Icc.mpr (hab (edge i)).le)).2.2.1)),
      hball _ (hends i).2 (((hctl.2.2 (b (edge i)) (right_mem_Icc.mpr (hab (edge i)).le)).2.2.1))⟩
  have hgetbank (hxU : (x : ℂ) ∈ U) : ∃ (i : H) (sign : Bool) (t : ℝ),
      t ∈ Icc (a (edge i)) (b (edge i)) ∧
      inverseAxisBank (e (edge i)) (d (edge i)) (if sign then h else -h) t = x := by
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hxU
    have hfi : (x : ℂ) ∈ frontier (axisClosedStrip (e (edge i)) (d (edge i)) (a (edge i)) (b (edge i)) h) := by
      rw [(axis_closed_strip_isCompact (e (edge i)) (hc i)).isClosed.frontier_eq]
      refine ⟨hxi,fun hn => hnint (interior_mono ?_ hn)⟩
      exact fun _ hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩)
    rw [axis_closed_strip_frontier_eq_four_sides (e (edge i)) (hd (edge i)) (hab (edge i)).le hh.1.le (hc i)] at hfi
    rcases hfi with (hneg | hpos) | hcapx
    · obtain ⟨t,htt,heq⟩ := hneg
      exact ⟨i,false,t,htt,heq⟩
    · obtain ⟨t,htt,heq⟩ := hpos
      exact ⟨i,true,t,htt,heq⟩
    · rcases hcapx with ⟨k,hk,heq⟩ | ⟨k,hk,heq⟩
      · exact False.elim (hnint (heq ▸ (hcap i k (abs_le.mpr hk)).1))
      · exact False.elim (hnint (heq ▸ (hcap i k (abs_le.mpr hk)).2))
  by_cases hxD : (x : ℂ) ∈ D
  · obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hxD
    have hxs : (x : ℂ) ∈ sphere p ρ := by
      apply mem_sphere.mpr
      apply le_antisymm (mem_closedBall.mp hxp)
      exact le_of_not_gt (fun h => hnint (hball p hp h))
    by_cases hxU : (x : ℂ) ∈ U
    · obtain ⟨i,sign,t,htt,heq⟩ := hgetbank hxU
      obtain ⟨pS,hpV,hpval⟩ := Finset.mem_image.mp (hZsub hp)
      have hpsZ : (pS : ℂ) ∈ Z := hpval.symm ▸ hp
      have hs' : inverseAxisBank (e (edge i)) (d (edge i)) (if sign then h else -h) t ∈ sphere (pS : ℂ) ρ :=
        heq.symm ▸ (hpval.symm ▸ hxs)
      obtain ⟨q,hxq,hq0,hqA,_,_⟩ := hcorners Z hZsub H hHG h ⟨hh.1,hh.2.trans hηk'⟩
        (edge i) i.property ⟨pS,hpV⟩ hpsZ sign t htt hs' W hW (heq.symm ▸ hxW)
      exact real_chart_on_frontier_of_local_lower_halfplane q A x (heq ▸ hxq) (heq ▸ hq0) hqA
    · have hh' := hcircle ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩ h ⟨hh.1,hh.2.trans hηc'⟩ p hp x hxs hxU W hW hxW
      obtain ⟨q,hq⟩ := hh'.2.2
      exact ⟨q,hq x.property⟩
  · have hxU : (x : ℂ) ∈ U := hxK.resolve_left hxD
    obtain ⟨i,sign,t,htt,heq⟩ := hgetbank hxU
    obtain ⟨q,hxq,hq0,hqA,_,_⟩ := hmiddle h ⟨hh.1,hh.2.trans hηm'⟩ i sign t htt
      (heq.symm ▸ hxD) W hW (heq.symm ▸ hxW)
    exact real_chart_on_frontier_of_local_lower_halfplane q A x (heq ▸ hxq) (heq ▸ hq0) hqA
end MCWDClassification
