module
public import MCWDClassification.ActualInnerCompleteRelativeCharts
public import MCWDClassification.ActualNativePeripheralAccumulation
public import MCWDClassification.UnobstructedPeripheralAccumulation
public import MCWDClassification.ActualSelectedInnerJordanFrontier
public import MCWDClassification.SelectedAxisStripPeripheralExclusion
public import MCWDClassification.UnobstructedPeripheralFrontierCharts
public import MCWDClassification.ComplexCompactRealChartJordanFamily
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- EVERY original peripheral point of the actual selected inner frontier
is accumulated by other peripheral points of that SAME frontier. All actual
circle crossings and unobstructed middles are covered; no two-point contact
or nondegenerate relative-curve hypothesis is supplied. -/
theorem actual_selected_inner_peripheral_accumulation
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hΩcompact : IsCompact (closure Ω))
    (hsupport : frontier W ⊆ S)
    (V : Finset S) (G HR HP : Finset (Set S)) (hRG : HR ⊆ G) (hPG : HP ⊆ G)
    (hRP : Disjoint HR HP)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hedgeopen : ∀ i : G,IsOpen (δ i '' Ioo (a i) (b i)))
    (hrelative : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ B ∈ HR,(Subtype.val : S → ℂ) '' (B \ (V : Set S)))
    (hselected : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier W)
    (hperipheral : ∀ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S)) ⊆ frontier Ω)
    (hpercover : (frontier W \ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) ⊆
      ⋃ B ∈ HP,(Subtype.val : S → ℂ) '' (B \ (V : Set S))) :
    let edge : HR → G := fun i => ⟨i,hRG i.property⟩
    ∃ Z : Finset ℂ,(Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W ∧
      ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧ ∀ h ∈ Ioc 0 η,
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        let A := W \ K
        IsCompact K ∧ K ⊆ cthickening ρ (frontier W) ∧ IsOpen A ∧ closure A ∩ Ω ⊆ W ∧
          (∃ J : Finset (Set ℂ),(⋃ C ∈ J,C) = frontier A ∧
            (∀ C ∈ J,TauCeti.IsJordanCurve C) ∧
            (∀ C ∈ J,∀ D ∈ J,C ≠ D → Disjoint C D)) ∧
          ∀ x ∈ frontier A,x ∉ Ω → x ∈ closure ((frontier A ∩ frontier Ω) \ {x}) := by
  classical
  let edge : HR → G := fun i => ⟨i,hRG i.property⟩
  let edgeP : HP → G := fun i => ⟨i,hPG i.property⟩
  obtain ⟨Z,hZ,Rr,hRr,hrel⟩ := actual_selected_inner_complete_jordan_frontier
    hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair
    δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hrelative hselected hperipheral hpercover
  have hZsub : Z ⊆ V.image (Subtype.val : S → ℂ) := by
    intro z hz
    have hz' := (hZ ▸ (show z ∈ (Z : Set ℂ) from hz)).1
    obtain ⟨p,hp,rfl⟩ := hz'
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  have ht (i : HR) : ∀ t ∈ Icc (a (edge i)) (b (edge i)),
      inverseAxisOffsetCoord (d (edge i)) 0 t ∈ (e (edge i)).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget (edge i)
  have hends (i : HR) : inverseAxisBank (e (edge i)) (d (edge i)) 0 (a (edge i)) ∈ Z ∧
      inverseAxisBank (e (edge i)) (d (edge i)) 0 (b (edge i)) ∈ Z := by
    change _ ∈ (Z : Set ℂ) ∧ _ ∈ (Z : Set ℂ)
    rw [hZ]
    exact actual_selected_axis_edge_endpoints V G HR hRG δ e hei d a b hd hab
      htarget hparam hclosed hopen hrelative (edge i) i.property
  have hzero (i : HR) : inverseAxisBank (e (edge i)) (d (edge i)) 0 '' Ioo (a (edge i)) (b (edge i)) ⊆ Ω := by
    rintro z ⟨t,htt,rfl⟩
    have hh : (δ (edge i) t : ℂ) ∈ (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) := by
      rw [hrelative]
      exact mem_iUnion₂.mpr ⟨i,i.property,δ (edge i) t,(hopen (edge i)).symm ▸ ⟨t,htt,rfl⟩,rfl⟩
    have hp := hparam (edge i) t (Ioo_subset_Icc_self htt)
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add,hp] using hh.1.2
  obtain ⟨Rp,hRp,hper⟩ := actual_native_peripheral_inner_circle_accumulation hsupport
    V G HR HP hRG hPG hRP hpair δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hselected hperipheral
  refine ⟨Z,hZ,min Rr Rp,lt_min hRr hRp,?_⟩
  intro ρ hρ
  obtain ⟨ηr,hηr,hr⟩ := hrel ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ηp,hηp,hp⟩ := hper ρ ⟨hρ.1,hρ.2.trans_le (min_le_right _ _)⟩
  obtain ⟨ηe,hηe,he⟩ := selected_axis_obstacle_peripheral_exclusion hΩ Z
    (e ∘ edge) (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) ht hzero hends hρ.1
  refine ⟨min ηr (min ηp ηe),lt_min hηr (lt_min hηp hηe),?_⟩
  intro h hh
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  let A := W \ K
  let D := ⋃ z ∈ Z,closedBall z ρ
  have hhR : h ∈ Ioc 0 ηr := ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  have hhP : h ∈ Ioc 0 ηp := ⟨hh.1,hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hhE : h ∈ Ioc 0 ηe := ⟨hh.1,hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hb := hr h hhR
  have hAK : A ⊆ Kᶜ := fun _ hx => hx.2
  have hAΩ : A ⊆ Ω := fun _ hx => hWΩ hx.1
  have haccum : ∀ x ∈ frontier A,x ∉ Ω → x ∈ closure ((frontier A ∩ frontier Ω) \ {x}) := by
    intro z hz hxΩ
    let x : frontier A := ⟨z,hz⟩
    have hxcl : (x : ℂ) ∈ closure A := frontier_subset_closure x.property
    have hxfrontΩ : (x : ℂ) ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨closure_mono hAΩ hxcl,hxΩ⟩
    have hxfrontW : (x : ℂ) ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨closure_mono (show A ⊆ W from sdiff_subset) hxcl,fun hw => hxΩ (hWΩ hw)⟩
    have hnint : (x : ℂ) ∉ interior K := by
      have hx := closure_mono hAK hxcl
      rwa [closure_compl] at hx
    have hball (z : ℂ) (hz : z ∈ Z) : ball z ρ ⊆ interior K :=
      interior_maximal (fun _ hw => Or.inl (mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hw⟩)) isOpen_ball
    have hxV : (x : ℂ) ∉ (Subtype.val : S → ℂ) '' (V : Set S) := by
      intro hv
      have hz : (x : ℂ) ∈ Z := by
        change (x : ℂ) ∈ (Z : Set ℂ)
        rw [hZ]
        exact ⟨hv,hxfrontW⟩
      exact hnint (hball x hz (mem_ball_self hρ.1))
    obtain ⟨B,hB,y,hy,hyx⟩ := mem_iUnion₂.mp (hpercover ⟨⟨hxfrontW,hxΩ⟩,hxV⟩)
    let i : HP := ⟨B,hB⟩
    obtain ⟨t,htt,hδ⟩ := hopen (edgeP i) ▸ hy
    have heq : (δ (edgeP i) t : ℂ) = x := (congrArg Subtype.val hδ).trans hyx
    by_cases hxD : (x : ℂ) ∈ D
    · obtain ⟨p,hpZ,hxp⟩ := mem_iUnion₂.mp hxD
      have hxs : (x : ℂ) ∈ sphere p ρ := by
        apply mem_sphere.mpr
        exact le_antisymm (mem_closedBall.mp hxp) (le_of_not_gt (fun ht => hnint (hball p hpZ ht)))
      obtain ⟨pS,hpV,hpval⟩ := Finset.mem_image.mp (hZsub hpZ)
      have hpSZ : (pS : ℂ) ∈ Z := hpval.symm ▸ hpZ
      have hst : (δ (edgeP i) t : ℂ) ∈ sphere (pS : ℂ) ρ := heq.symm ▸ (hpval.symm ▸ hxs)
      have hhacc := hp Z hZsub h hhP i ⟨pS,hpV⟩ hpSZ t (Ioo_subset_Icc_self htt) hst
      change (δ (edgeP i) t : ℂ) ∈ closure ((frontier A ∩ frontier Ω) \ {(δ (edgeP i) t : ℂ)}) at hhacc
      rw [heq] at hhacc
      exact hhacc
    · have hxK : (x : ℂ) ∉ K := (he h hhE).2 x hxfrontΩ hxD
      have hsel (u : ℝ) (hu : u ∈ Ioo (a (edgeP i)) (b (edgeP i))) : (δ (edgeP i) u : ℂ) ∈ frontier W :=
        hselected i i.property ⟨δ (edgeP i) u,(hopen (edgeP i)).symm ▸ ⟨u,hu,rfl⟩,rfl⟩
      have hper (u : ℝ) (hu : u ∈ Ioo (a (edgeP i)) (b (edgeP i))) : (δ (edgeP i) u : ℂ) ∈ frontier Ω :=
        hperipheral i i.property ⟨δ (edgeP i) u,(hopen (edgeP i)).symm ▸ ⟨u,hu,rfl⟩,rfl⟩
      have hhacc := retained_unobstructed_peripheral_frontier_accumulation hb.1.isClosed
        (δ (edgeP i)) (e (edgeP i)) (hei (edgeP i)) (d (edgeP i)) (a (edgeP i)) (b (edgeP i))
        (hd (edgeP i)) (htarget (edgeP i)) (hparam (edgeP i)) hsel hper htt (heq.symm ▸ hxK)
      change (δ (edgeP i) t : ℂ) ∈ closure ((frontier A ∩ frontier Ω) \ {(δ (edgeP i) t : ℂ)}) at hhacc
      rw [heq] at hhacc
      exact hhacc
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.2,haccum⟩
end MCWDClassification
