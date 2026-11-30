module
public import MCWDClassification.ActualPeripheralTerminalCornerCharts
public import MCWDClassification.ActualNativeSelectedInnerCornerCharts
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- At every ORIGINAL selected peripheral-edge/vertex-circle crossing,
the SAME selected relative-strip inner region has a constructed corner.
The peripheral edge is never removed or charged. Incidence, occupied side,
transversality and exclusion of all relative strips/other disks are derived
from actual finite native geometry, with no local obstacle premise. -/
theorem actual_native_peripheral_inner_circle_charts
    {S Ω W : Set ℂ} (hW : IsOpen W) (hWΩ : W ⊆ Ω) (hΩ : IsOpen Ω)
    (hΩreg : interior (closure Ω) = Ω) (hsupport : frontier W ⊆ S)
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
    (hselected : ∀ A ∈ HP,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ⊆ frontier W)
    (hperipheral : ∀ A ∈ HP,(Subtype.val : S → ℂ) '' (A \ (V : Set S)) ⊆ frontier Ω) :
    let edgeR : HR → G := fun i => ⟨i,hRG i.property⟩
    let edgeP : HP → G := fun i => ⟨i,hPG i.property⟩
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ Z : Finset ℂ,Z ⊆ V.image (Subtype.val : S → ℂ) →
      ∀ h ∈ Ioc 0 η,∀ i : HP,∀ p : V,((p : S) : ℂ) ∈ Z →
      ∀ t ∈ Icc (a (edgeP i)) (b (edgeP i)),
        (δ (edgeP i) t : ℂ) ∈ sphere ((p : S) : ℂ) ρ →
        let x := (δ (edgeP i) t : ℂ)
        let A := W \ selectedAxisObstacle Z (e ∘ edgeR) (d ∘ edgeR) (a ∘ edgeR) (b ∘ edgeR) ρ h
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ A ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier A ↔ (q z).im = 0) ∧ x ∈ frontier A := by
  classical
  let edgeR : HR → G := fun i => ⟨i,hRG i.property⟩
  let edgeP : HP → G := fun i => ⟨i,hPG i.property⟩
  let Zall := V.image (Subtype.val : S → ℂ)
  have ht (i : G) : ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget i
  have hp (i : G) (t : ℝ) (htt : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t htt
  have hfull (i : G) : inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) =
      (Subtype.val : S → ℂ) '' (i : Set S) := by
    rw [hclosed i,image_image]
    exact image_congr (fun t htt => (hp i t htt).symm)
  have hpairZ (i j : G) (hij : i ≠ j) :
      (inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i)) ∩
        (inverseAxisBank (e j) (d j) 0 '' Icc (a j) (b j)) ⊆ (Zall : Set ℂ) := by
    rw [hfull i,hfull j]
    rintro z ⟨⟨u,hu,rfl⟩,⟨v,hv,hvu⟩⟩
    have heq : v = u := Subtype.ext hvu
    subst v
    exact Finset.mem_image.mpr ⟨u,hpair _ i.property _ j.property (Subtype.val_injective.ne hij) ⟨hu,hv⟩,rfl⟩
  have hsel (i : HP) (t : ℝ) (htt : t ∈ Ioo (a (edgeP i)) (b (edgeP i))) :
      (δ (edgeP i) t : ℂ) ∈ frontier W :=
    hselected i i.property ⟨δ (edgeP i) t,(hopen (edgeP i)).symm ▸ ⟨t,htt,rfl⟩,rfl⟩
  have hper (i : HP) (t : ℝ) (htt : t ∈ Ioo (a (edgeP i)) (b (edgeP i))) :
      (δ (edgeP i) t : ℂ) ∈ frontier Ω :=
    hperipheral i i.property ⟨δ (edgeP i) t,(hopen (edgeP i)).symm ▸ ⟨t,htt,rfl⟩,rfl⟩
  have hinit (i : HP) := actual_selected_peripheral_initial_circle_charts hW hWΩ hΩ hΩreg
    (δ (edgeP i)) (e (edgeP i)) (hei (edgeP i)) (d (edgeP i)) (a (edgeP i)) (b (edgeP i))
    (hd (edgeP i)) (hab (edgeP i)) (hedgeopen (edgeP i)) (htarget (edgeP i)) (hparam (edgeP i)) hsupport (hsel i) (hper i)
  have hterm (i : HP) := actual_selected_peripheral_terminal_circle_charts hW hWΩ hΩ hΩreg
    (δ (edgeP i)) (e (edgeP i)) (hei (edgeP i)) (d (edgeP i)) (a (edgeP i)) (b (edgeP i))
    (hd (edgeP i)) (hab (edgeP i)) (hedgeopen (edgeP i)) (htarget (edgeP i)) (hparam (edgeP i)) hsupport (hsel i) (hper i)
  choose R₀ hR₀ hc₀ using hinit
  choose R₁ hR₁ hc₁ using hterm
  obtain ⟨Rc,hRc,hRcle⟩ := finite_positive_family_common_lower_bound (fun i => min (R₀ i) (R₁ i))
    (fun i => lt_min (hR₀ i) (hR₁ i))
  obtain ⟨Rs,hRs,hsep⟩ := finite_actual_strips_disjoint_on_vertex_circles Zall e hei d a b hd ht hpairZ
  obtain ⟨Rd,ηd,hRd,hηd,hdis,hfar⟩ := finite_physical_banks_nonincident_vertex_disks
    V G δ e hei d a b hd htarget hparam hclosed
  have hc (i : G) := exists_actual_axis_closed_strips (e i) (hei i) (hd i) (ht i) zero_lt_one
  choose ηi hηi hcompact using hc
  obtain ⟨ηk,hηk,hηkle⟩ := finite_positive_family_common_lower_bound ηi hηi
  let R := min Rc (min Rs Rd)
  refine ⟨R,lt_min hRc (lt_min hRs hRd),?_⟩
  intro ρ hρ
  have hρc : ρ < Rc := hρ.2.trans_le (min_le_left _ _)
  have hρs : ρ ∈ Ioo 0 Rs := ⟨hρ.1,hρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hρd : ρ ≤ Rd := (hρ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  obtain ⟨ηs,hηs,hsepcircle⟩ := hsep ρ hρs
  refine ⟨min ηs ηk,lt_min hηs hηk,?_⟩
  intro Z hZ h hh i p hpZ t htt hs
  let x : ℂ := δ (edgeP i) t
  have hpi : (p : S) ∈ (edgeP i : Set S) := by
    by_contra hn
    have hxbank : x ∈ inverseAxisBank (e (edgeP i)) (d (edgeP i)) 0 '' Icc (a (edgeP i)) (b (edgeP i)) :=
      ⟨t,htt,(hp (edgeP i) t htt).symm⟩
    exact disjoint_left.mp (hfar (edgeP i) p hn 0 (by simpa only [abs_zero] using hηd.le)) hxbank
      (closedBall_subset_closedBall hρd (sphere_subset_closedBall hs))
  obtain ⟨u,hu,hup⟩ := hclosed (edgeP i) ▸ hpi
  have huend : u = a (edgeP i) ∨ u = b (edgeP i) := by
    by_contra hn
    push Not at hn
    have hui : u ∈ Ioo (a (edgeP i)) (b (edgeP i)) := ⟨lt_of_le_of_ne hu.1 hn.1.symm,lt_of_le_of_ne hu.2 hn.2⟩
    have hh' : δ (edgeP i) u ∈ (edgeP i : Set S) \ (V : Set S) := (hopen (edgeP i)).symm ▸ ⟨u,hui,rfl⟩
    exact hh'.2 (hup.symm ▸ p.property)
  have hlocal : ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
      (∀ z ∈ q.source,z ∈ W \ closedBall ((p : S) : ℂ) ρ ↔ (q z).im < 0) ∧
      (∀ z ∈ q.source,z ∈ frontier (W \ closedBall ((p : S) : ℂ) ρ) ↔ (q z).im = 0) ∧
      x ∈ frontier (W \ closedBall ((p : S) : ℂ) ρ) := by
    rcases huend with rfl | rfl
    · have heq : (δ (edgeP i) (a (edgeP i)) : ℂ) = ((p : S) : ℂ) := congrArg Subtype.val hup
      have hρ₀ : ρ ∈ Ioo 0 (R₀ i) := ⟨hρ.1,hρc.trans_le ((hRcle i).trans (min_le_left _ _))⟩
      simpa only [heq] using hc₀ i ρ hρ₀ t htt (heq.symm ▸ hs)
    · have heq : (δ (edgeP i) (b (edgeP i)) : ℂ) = ((p : S) : ℂ) := congrArg Subtype.val hup
      have hρ₁ : ρ ∈ Ioo 0 (R₁ i) := ⟨hρ.1,hρc.trans_le ((hRcle i).trans (min_le_right _ _))⟩
      simpa only [heq] using hc₁ i ρ hρ₁ t htt (heq.symm ▸ hs)
  let Kstrip := fun j : G => axisClosedStrip (e j) (d j) (a j) (b j) h
  let Krest := (⋃ q ∈ Z.erase ((p : S) : ℂ),closedBall q ρ) ∪ ⋃ j : HR,Kstrip (edgeR j)
  have hKcompact (j : G) : IsCompact (Kstrip j) :=
    (hcompact j h ⟨hh.1,hh.2.trans ((min_le_right _ _).trans (hηkle j))⟩).1
  have hKrest : IsClosed Krest := (isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)).union
    (isClosed_iUnion_of_finite (fun j => (hKcompact (edgeR j)).isClosed))
  have hpall : ((p : S) : ℂ) ∈ Zall := Finset.mem_image.mpr ⟨p,p.property,rfl⟩
  have hxstrip : x ∈ Kstrip (edgeP i) :=
    ⟨(0,t),⟨by constructor <;> linarith [hh.1],htt⟩,(hp (edgeP i) t htt).symm⟩
  have hxrest : x ∉ Krest := by
    rintro (hxD | hxS)
    · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxD
      obtain ⟨qS,hqV,hqeq⟩ := Finset.mem_image.mp (hZ (Finset.mem_of_mem_erase hq))
      have hpq : p ≠ (⟨qS,hqV⟩ : V) := by
        intro heq
        exact (Finset.ne_of_mem_erase hq) ((congrArg (fun v : V => ((v : S) : ℂ)) heq).trans hqeq).symm
      exact disjoint_left.mp (hdis hpq)
        (closedBall_subset_closedBall hρd (sphere_subset_closedBall hs))
        (closedBall_subset_closedBall hρd (hqeq ▸ hxq))
    · obtain ⟨j,hxj⟩ := mem_iUnion.mp hxS
      have hij : edgeP i ≠ edgeR j := by
        intro heq
        have he := congrArg Subtype.val heq
        exact Finset.disjoint_left.mp hRP (he ▸ j.property) i.property
      have hdj := hsepcircle (fun _ => h) (fun _ => ⟨hh.1.le,hh.2.trans (min_le_left _ _)⟩) _ hpall hij
      exact disjoint_left.mp hdj ⟨hxstrip,hs⟩ ⟨hxj,hs⟩
  obtain ⟨q,hxq,hq0,hqU,_,_⟩ := hlocal
  have hdata := local_halfplane_chart_after_closed_obstacle_exclusion isOpen_univ (mem_univ x)
    hKrest hxrest q hxq hq0 hqU
  have hobs : closedBall ((p : S) : ℂ) ρ ∪ Krest =
      selectedAxisObstacle Z (e ∘ edgeR) (d ∘ edgeR) (a ∘ edgeR) (b ∘ edgeR) ρ h := by
    ext z
    constructor
    · rintro (hzp | (hzD | hzS))
      · exact Or.inl (mem_iUnion₂.mpr ⟨p,hpZ,hzp⟩)
      · obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hzD
        exact Or.inl (mem_iUnion₂.mpr ⟨v,Finset.mem_of_mem_erase hv,hzv⟩)
      · exact Or.inr hzS
    · rintro (hzD | hzS)
      · obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hzD
        by_cases hvp : v = ((p : S) : ℂ)
        · exact Or.inl (hvp ▸ hzv)
        · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨hvp,hv⟩,hzv⟩))
      · exact Or.inr (Or.inr hzS)
  have hset : (univ ∩ (W \ closedBall ((p : S) : ℂ) ρ)) \ Krest =
      W \ selectedAxisObstacle Z (e ∘ edgeR) (d ∘ edgeR) (a ∘ edgeR) (b ∘ edgeR) ρ h := by
    rw [← hobs]
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_univ,true_and,mem_union,not_or]
    tauto
  rwa [hset] at hdata
end MCWDClassification
