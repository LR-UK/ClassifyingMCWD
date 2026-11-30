module
public import MCWDClassification.ActualSelectedInnerJordanFrontier
public import MCWDClassification.UnchangedPeripheralRelativeTransitions
public import MCWDClassification.ActualGraphFiniteVertexCircleMarkers
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The actual inner Jordan frontier has only finitely many transitions
between the relative target and ORIGINAL uncharged peripheral intervals.
Every transition lies at an actual graph/vertex-circle intersection. This
does not claim that the whole peripheral intersection is finite. No finite
transition set or relative crosscut decomposition is assumed. -/
theorem actual_selected_inner_finite_relative_transitions
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hΩcompact : IsCompact (closure Ω))
    (hsupport : frontier W ⊆ S)
    (V : Finset S) (G HR HP : Finset (Set S)) (hRG : HR ⊆ G) (hPG : HP ⊆ G)
    (hRP : Disjoint HR HP)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (hcover : (⋃ B ∈ G,B) = univ)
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
          ((Subtype.val : frontier A → ℂ) '' frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Ω) ⊆
            ⋃ p ∈ Z,S ∩ sphere p ρ) ∧
          (frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Ω)).Finite := by
  classical
  let edge : HR → G := fun i => ⟨i,hRG i.property⟩
  let edgeP : HP → G := fun i => ⟨i,hPG i.property⟩
  obtain ⟨Z,hZ,Rj,hRj,hregions⟩ := actual_selected_inner_complete_jordan_frontier
    hW hWΩ hΩ hΩreg hΩcompact hsupport V G HR HP hRG hPG hRP hpair
    δ e hei d a b hd hab htarget hparam hclosed hopen hedgeopen hrelative hselected hperipheral hpercover
  have hZsub : Z ⊆ V.image (Subtype.val : S → ℂ) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := (hZ ▸ (show z ∈ (Z : Set ℂ) from hz)).1
    exact Finset.mem_image.mpr ⟨p,hp,rfl⟩
  choose rv hrv hfinite using fun p : V => actual_finite_graph_small_vertex_circles_finite
    V G p p.property hcover hpair δ e hei d a b hd hab htarget hparam hclosed hopen
  obtain ⟨Rv,hRv,hRvle⟩ := finite_positive_family_common_lower_bound rv hrv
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
  refine ⟨Z,hZ,min Rj Rv,lt_min hRj hRv,?_⟩
  intro ρ hρ
  obtain ⟨ηj,hηj,hj⟩ := hregions ρ ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ηe,hηe,he⟩ := selected_axis_obstacle_peripheral_exclusion hΩ Z
    (e ∘ edge) (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) ht hzero hends hρ.1
  refine ⟨min ηj ηe,lt_min hηj hηe,?_⟩
  intro h hh
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  let A := W \ K
  let D := ⋃ z ∈ Z,closedBall z ρ
  let T := frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Ω)
  have hb := hj h ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
  have hex := he h ⟨hh.1,hh.2.trans (min_le_right _ _)⟩
  have hU : IsOpen ((Subtype.val : frontier A → ℂ) ⁻¹' Ω) := hΩ.preimage continuous_subtype_val
  have hsupportT : (Subtype.val : frontier A → ℂ) '' T ⊆ ⋃ p ∈ Z,S ∩ sphere p ρ := by
    rintro z ⟨x,hxT,rfl⟩
    have hxT' : x ∈ frontier ((Subtype.val : frontier A → ℂ) ⁻¹' Ω) := hxT
    have hxΩ : (x : ℂ) ∉ Ω := (hU.frontier_eq ▸ hxT').2
    have hxcl : (x : ℂ) ∈ closure A := frontier_subset_closure x.property
    have hxfrontΩ : (x : ℂ) ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨closure_mono (sdiff_subset.trans hWΩ) hxcl,hxΩ⟩
    have hxfrontW : (x : ℂ) ∈ frontier W := by
      rw [hW.frontier_eq]
      exact ⟨closure_mono (show A ⊆ W from sdiff_subset) hxcl,fun hw => hxΩ (hWΩ hw)⟩
    have hnint : (x : ℂ) ∉ interior K := by
      have hhx := closure_mono (show A ⊆ Kᶜ from fun _ hz => hz.2) hxcl
      rwa [closure_compl] at hhx
    have hball (z : ℂ) (hz : z ∈ Z) : ball z ρ ⊆ interior K :=
      interior_maximal (fun _ hw => Or.inl (mem_iUnion₂.mpr ⟨z,hz,ball_subset_closedBall hw⟩)) isOpen_ball
    by_cases hxD : (x : ℂ) ∈ D
    · obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hxD
      refine mem_iUnion₂.mpr ⟨p,hp,hsupport hxfrontW,?_⟩
      apply mem_sphere.mpr
      exact le_antisymm (mem_closedBall.mp hxp) (le_of_not_gt (fun ht => hnint (hball p hp ht)))
    · have hxK : (x : ℂ) ∉ K := hex.2 x hxfrontΩ hxD
      have hxV : (x : ℂ) ∉ (Subtype.val : S → ℂ) '' (V : Set S) := by
        intro hv
        have hz : (x : ℂ) ∈ (Z : Set ℂ) := by rw [hZ];exact ⟨hv,hxfrontW⟩
        exact hnint (hball x hz (mem_ball_self hρ.1))
      obtain ⟨B,hB,y,hy,hyx⟩ := mem_iUnion₂.mp (hpercover ⟨⟨hxfrontW,hxΩ⟩,hxV⟩)
      let i : HP := ⟨B,hB⟩
      obtain ⟨t,htt,hδ⟩ := hopen (edgeP i) ▸ hy
      have heq : (δ (edgeP i) t : ℂ) = x := (congrArg Subtype.val hδ).trans hyx
      have hper (u : ℝ) (hu : u ∈ Ioo (a (edgeP i)) (b (edgeP i))) : (δ (edgeP i) u : ℂ) ∈ frontier Ω :=
        hperipheral i i.property ⟨δ (edgeP i) u,(hopen (edgeP i)).symm ▸ ⟨u,hu,rfl⟩,rfl⟩
      have htA : (δ (edgeP i) t : ℂ) ∈ frontier A := heq.symm ▸ x.property
      have hnot := retained_peripheral_edge_excludes_relative_transition hΩ hb.1.isClosed hsupport
        (δ (edgeP i)) (hedgeopen (edgeP i)) htt hper (heq.symm ▸ hxK) htA
      have hxeq : (⟨(δ (edgeP i) t : ℂ),htA⟩ : frontier A) = x := Subtype.ext heq
      rw [hxeq] at hnot
      exact False.elim (hnot (frontier_subset_closure hxT))
  have hfin : (⋃ p : V,S ∩ sphere ((p : S) : ℂ) ρ).Finite := Set.finite_iUnion (fun p =>
    hfinite p ρ ⟨hρ.1,(hρ.2.trans_le (min_le_right _ _)).trans_le (hRvle p)⟩)
  have hfinT : T.Finite := Set.Finite.of_injOn (t := ⋃ p : V,S ∩ sphere ((p : S) : ℂ) ρ)
    (fun x hx => by
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hsupportT ⟨x,hx,rfl⟩)
      obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp (hZsub hp)
      exact mem_iUnion.mpr ⟨⟨q,hq⟩,hqp.symm ▸ hxp⟩)
    Subtype.val_injective.injOn hfin
  exact ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.2,hsupportT,hfinT⟩
end MCWDClassification
