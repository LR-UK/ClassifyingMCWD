module
public import MCWDClassification.FiniteTwoEndedInnerStripCorners
public import MCWDClassification.FiniteStripCircleDisjointness
public import MCWDClassification.FinitePhysicalBanksVertexDisks
public import MCWDClassification.SelectedAxisStripInnerRegions
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- At EVERY occupied selected bank/circle crossing of the actual native
graph, derive a half-plane chart for the SAME selected inner region.
Original incidence, exclusion of ALL other strips and disks, radial
transversality and both bank orientations are derived from the original
finite graph data. No local obstacle, corner or drawing premise is added. -/
theorem actual_native_selected_inner_bank_circle_charts
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S))
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i)) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,∃ η : ℝ,0 < η ∧
      ∀ Z : Finset ℂ,Z ⊆ V.image (Subtype.val : S → ℂ) →
      ∀ H : Finset (Set S),∀ hHG : H ⊆ G,∀ h ∈ Ioc 0 η,
      ∀ i : G,(i : Set S) ∈ H → ∀ p : V,((p : S) : ℂ) ∈ Z →
      ∀ sign : Bool,∀ t ∈ Icc (a i) (b i),
        inverseAxisBank (e i) (d i) (if sign then h else -h) t ∈ sphere ((p : S) : ℂ) ρ →
        let x := inverseAxisBank (e i) (d i) (if sign then h else -h) t
        ∀ W : Set ℂ,IsOpen W → x ∈ W →
        let edge : H → G := fun j => ⟨j,hHG j.property⟩
        let A := W \ selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        ∃ q : OpenPartialHomeomorph ℂ ℂ,x ∈ q.source ∧ q x = 0 ∧
          (∀ z ∈ q.source,z ∈ A ↔ (q z).im < 0) ∧
          (∀ z ∈ q.source,z ∈ frontier A ↔ (q z).im = 0) ∧ x ∈ frontier A := by
  classical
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
  obtain ⟨Rc,hRc,hcorners⟩ := finite_actual_two_ended_inner_strip_corner_charts e hei d a b hd hab ht
  obtain ⟨Rs,hRs,hsep⟩ := finite_actual_strips_disjoint_on_vertex_circles Zall e hei d a b hd ht hpairZ
  obtain ⟨Rd,ηd,hRd,hηd,hdis,hfar⟩ := finite_physical_banks_nonincident_vertex_disks
    V G δ e hei d a b hd htarget hparam hclosed
  have hc (i : G) := exists_actual_axis_closed_strips (e i) (hei i) (hd i) (ht i) zero_lt_one
  choose ηi hηi hcompact using hc
  obtain ⟨ηk,hηk,hηkle⟩ := finite_positive_family_common_lower_bound ηi hηi
  let R := min Rc (min Rs Rd)
  refine ⟨R,lt_min hRc (lt_min hRs hRd),?_⟩
  intro ρ hρ
  have hρc : ρ ∈ Ioo 0 Rc := ⟨hρ.1,hρ.2.trans_le (min_le_left _ _)⟩
  have hρs : ρ ∈ Ioo 0 Rs := ⟨hρ.1,hρ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hρd : ρ ≤ Rd := (hρ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  obtain ⟨ηc,hηc,hcorner⟩ := hcorners ρ hρc
  obtain ⟨ηs,hηs,hsepcircle⟩ := hsep ρ hρs
  let η := min ηc (min ηs (min ηd ηk))
  have hη : 0 < η := lt_min hηc (lt_min hηs (lt_min hηd hηk))
  have hηc' : η ≤ ηc := min_le_left _ _
  have hηs' : η ≤ ηs := (min_le_right _ _).trans (min_le_left _ _)
  have hηd' : η ≤ ηd := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηk' : η ≤ ηk := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η,hη,?_⟩
  intro Z hZ H hHG h hh i hi p hpZ sign t htt hs
  dsimp only
  intro W hW hxW
  let k := if sign then h else -h
  let x := inverseAxisBank (e i) (d i) k t
  have hk : |k| ≤ ηd := by
    cases sign <;> simpa only [k,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_of_pos hh.1] using hh.2.trans hηd'
  have hpi : (p : S) ∈ (i : Set S) := by
    by_contra hn
    exact disjoint_left.mp (hfar i p hn k hk) ⟨t,htt,rfl⟩
      (closedBall_subset_closedBall hρd (sphere_subset_closedBall hs))
  obtain ⟨u,hu,hup⟩ := hclosed i ▸ hpi
  have huend : u = a i ∨ u = b i := by
    by_contra hn
    push Not at hn
    have hui : u ∈ Ioo (a i) (b i) := ⟨lt_of_le_of_ne hu.1 hn.1.symm,lt_of_le_of_ne hu.2 hn.2⟩
    have hh' : δ i u ∈ (i : Set S) \ (V : Set S) := (hopen i).symm ▸ ⟨u,hui,rfl⟩
    exact hh'.2 (hup.symm ▸ p.property)
  have hpend : ((p : S) : ℂ) = inverseAxisBank (e i) (d i) 0 (a i) ∨
      ((p : S) : ℂ) = inverseAxisBank (e i) (d i) 0 (b i) := by
    have hval := (congrArg Subtype.val hup).symm.trans (hp i u hu)
    rcases huend with rfl | rfl
    · exact Or.inl hval
    · exact Or.inr hval
  let Kstrip := fun j : G => axisClosedStrip (e j) (d j) (a j) (b j) h
  let Krest := (⋃ q ∈ Z.erase ((p : S) : ℂ),closedBall q ρ) ∪
    ⋃ j : {j : G // (j : Set S) ∈ H ∧ j ≠ i},Kstrip j.val
  have hKcompact (j : G) : IsCompact (Kstrip j) :=
    (hcompact j h ⟨hh.1,hh.2.trans (hηk'.trans (hηkle j))⟩).1
  have hKrest : IsClosed Krest :=
    (isClosed_biUnion_finset (fun _ _ => isClosed_closedBall)).union
      (isClosed_iUnion_of_finite (fun j => (hKcompact j.val).isClosed))
  have hpall : ((p : S) : ℂ) ∈ Zall := Finset.mem_image.mpr ⟨p,p.property,rfl⟩
  have hxstrip : x ∈ Kstrip i := ⟨(k,t),⟨by cases sign <;> simp only [k,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;> constructor <;> linarith [hh.1],htt⟩,rfl⟩
  have hxrest : x ∉ Krest := by
    rintro (hxD | hxS)
    · obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hxD
      obtain ⟨qS,hqV,hqeq⟩ := Finset.mem_image.mp (hZ (Finset.mem_of_mem_erase hq))
      have hpq : p ≠ (⟨qS,hqV⟩ : V) := by
        intro heq
        have hhq : ((p : S) : ℂ) = q := (congrArg (fun v : V => ((v : S) : ℂ)) heq).trans hqeq
        exact (Finset.ne_of_mem_erase hq) hhq.symm
      exact disjoint_left.mp (hdis hpq)
        (closedBall_subset_closedBall hρd (sphere_subset_closedBall hs))
        (closedBall_subset_closedBall hρd (hqeq ▸ hxq))
    · obtain ⟨j,hxj⟩ := mem_iUnion.mp hxS
      have hdj := hsepcircle (fun _ => h) (fun _ => ⟨hh.1.le,hh.2.trans hηs'⟩) _ hpall j.property.2.symm
      exact disjoint_left.mp hdj ⟨hxstrip,hs⟩ ⟨hxj,hs⟩
  obtain ⟨q,hxq,hq0,hqA,hqfr,hxf⟩ := hcorner i h ⟨hh.1,hh.2.trans hηc'⟩ sign t htt
    ((p : S) : ℂ) hpend hs W Krest hW hxW hKrest hxrest
  let edge : H → G := fun j => ⟨j,hHG j.property⟩
  have hobs : Kstrip i ∪ closedBall ((p : S) : ℂ) ρ ∪ Krest =
      selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h := by
    ext z
    constructor
    · rintro ((hzi | hzp) | (hzD | hzS))
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hzi⟩)
      · exact Or.inl (mem_iUnion₂.mpr ⟨p,hpZ,hzp⟩)
      · obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hzD
        exact Or.inl (mem_iUnion₂.mpr ⟨v,Finset.mem_of_mem_erase hv,hzv⟩)
      · obtain ⟨j,hzj⟩ := mem_iUnion.mp hzS
        exact Or.inr (mem_iUnion.mpr ⟨⟨j.val,j.property.1⟩,hzj⟩)
    · rintro (hzD | hzS)
      · obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp hzD
        by_cases hvp : v = ((p : S) : ℂ)
        · exact Or.inl (Or.inr (hvp ▸ hzv))
        · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨v,Finset.mem_erase.mpr ⟨hvp,hv⟩,hzv⟩))
      · obtain ⟨j,hzj⟩ := mem_iUnion.mp hzS
        by_cases hji : edge j = i
        · exact Or.inl (Or.inl (hji ▸ hzj))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨edge j,j.property,hji⟩,hzj⟩))
  rw [← hobs]
  exact ⟨q,hxq,hq0,hqA,hqfr,hxf⟩
end MCWDClassification
