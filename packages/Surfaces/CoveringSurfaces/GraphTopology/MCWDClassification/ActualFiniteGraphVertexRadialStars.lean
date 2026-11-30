module
public import MCWDClassification.ActualIncidentAxisOrientations
public import MCWDClassification.ActualAxisRadialDiscPrefixes
public import MCWDClassification.FinitePhysicalBanksVertexDisks
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- The ACTUAL retained finite graph derives a complete radial half-star at
ANY vertex, including target-boundary vertices. Every label is an original
incident global edge; no star, branch extraction, tangent separation or
ball-inside-target premise is supplied. Physical curves are unchanged. -/
theorem actual_finite_physical_graph_vertex_radial_stars
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S)) (p : S) (hpV : p ∈ V)
    (hcover : (⋃ A ∈ G,A) = univ)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    {E : ℝ} (hE : 0 < E) :
    let I := {i : G // p ∈ (i : Set S)}
    ∃ rev : I → Bool,
      let D := fun i : I => if rev i then -(d i.val) else d i.val
      let A := fun i : I => if rev i then -(b i.val) else a i.val
      let B := fun i : I => if rev i then -(a i.val) else b i.val
      let γ := fun i : I => fun t : ℝ => inverseAxisBank (e i.val) (D i) 0 (A i+t)
      (∀ i,γ i 0 = (p : ℂ)) ∧ ∃ R : ℝ,0 < R ∧ R < E ∧ ∀ ρ ∈ Ioo 0 R,
        ∃ s : I → ℝ,
          (∀ i,0 < s i ∧ s i < B i-A i ∧ ContinuousOn (γ i) (Icc 0 (s i)) ∧
            InjOn (γ i) (Icc 0 (s i)) ∧
            StrictMonoOn (fun t => ‖γ i t-(p : ℂ)‖) (Icc 0 (s i)) ∧ ‖γ i (s i)-(p : ℂ)‖ = ρ ∧
            γ i '' Icc 0 (s i) = ((Subtype.val : S → ℂ) '' (i.val : Set S)) ∩ closedBall (p : ℂ) ρ) ∧
          S ∩ closedBall (p : ℂ) ρ = ⋃ i,γ i '' Icc 0 (s i) ∧
          (∀ i j,i ≠ j → (γ i '' Icc 0 (s i)) ∩ (γ j '' Icc 0 (s j)) ⊆ {(p : ℂ)}) := by
  classical
  let I := {i : G // p ∈ (i : Set S)}
  obtain ⟨rev,horient⟩ := actual_incident_axis_orientations V G p hpV δ e d a b hd hab htarget hparam hclosed hopen
  let D := fun i : I => if rev i then -(d i.val) else d i.val
  let A := fun i : I => if rev i then -(b i.val) else a i.val
  let B := fun i : I => if rev i then -(a i.val) else b i.val
  let γ := fun i : I => fun t : ℝ => inverseAxisBank (e i.val) (D i) 0 (A i+t)
  have hzero (i : I) : γ i 0 = (p : ℂ) := by
    simpa only [γ,add_zero] using (horient i).2.2.2.1
  have hprefix (i : I) := actual_axis_shifted_radial_disc_prefix (e i.val) (hei i.val)
    (horient i).1 (horient i).2.1 (horient i).2.2.1
  choose R hR hprefix using hprefix
  obtain ⟨R₀,hR₀,hRle⟩ := finite_positive_family_common_lower_bound R hR
  obtain ⟨T,η,hT,hη,hdis,havoid⟩ := finite_physical_banks_nonincident_vertex_disks
    V G δ e hei d a b hd htarget hparam hclosed
  let Rstar := min E (min T R₀)/2
  have hRs : 0 < Rstar := half_pos (lt_min hE (lt_min hT hR₀))
  have hRsE : Rstar < E := (half_lt_self (lt_min hE (lt_min hT hR₀))).trans_le (min_le_left _ _)
  have hRsT : Rstar < T := (half_lt_self (lt_min hE (lt_min hT hR₀))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hRsR : Rstar < R₀ := (half_lt_self (lt_min hE (lt_min hT hR₀))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hp (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have hfull (i : G) : (Subtype.val : S → ℂ) '' (i : Set S) =
      inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) := by
    rw [hclosed i,image_image]
    exact image_congr (fun t ht => hp i t ht)
  refine ⟨rev,hzero,Rstar,hRs,hRsE,?_⟩
  intro ρ hρ
  have hρT : ρ ≤ T := (hρ.2.trans hRsT).le
  have hρR (i : I) : ρ ∈ Ioo 0 (R i) := ⟨hρ.1,(hρ.2.trans hRsR).trans_le (hRle i)⟩
  choose s hs hsb hsc hsi hsm hsn hsim using fun i => hprefix i ρ (hρR i)
  have himage (i : I) : γ i '' Icc 0 (s i) =
      ((Subtype.val : S → ℂ) '' (i.val : Set S)) ∩ closedBall (p : ℂ) ρ := by
    have hh := hsim i
    change γ i '' Icc 0 (s i) = _ ∩ closedBall (γ i 0) ρ at hh
    rw [hzero i,(horient i).2.2.2.2] at hh
    exact hh
  refine ⟨s,fun i => ⟨hs i,hsb i,hsc i,hsi i,?_,?_,himage i⟩,?_,?_⟩
  · have hh := hsm i
    change StrictMonoOn (fun t => ‖γ i t-γ i 0‖) (Icc 0 (s i)) at hh
    simpa only [hzero i] using hh
  · have hh := hsn i
    change ‖γ i (s i)-γ i 0‖ = ρ at hh
    simpa only [hzero i] using hh
  · ext z
    constructor
    · intro hz
      have hzG : (⟨z,hz.1⟩ : S) ∈ ⋃ C ∈ G,C := hcover.symm ▸ mem_univ _
      obtain ⟨C,hCG,hzC⟩ := mem_iUnion₂.mp hzG
      let j : G := ⟨C,hCG⟩
      by_cases hpC : p ∈ C
      · let i : I := ⟨j,hpC⟩
        apply mem_iUnion.mpr
        refine ⟨i,?_⟩
        rw [himage i]
        exact ⟨⟨⟨z,hz.1⟩,hzC,rfl⟩,hz.2⟩
      · have hh := havoid j ⟨p,hpV⟩ hpC 0 (by simpa using hη.le)
        have hzfull : z ∈ inverseAxisBank (e j) (d j) 0 '' Icc (a j) (b j) :=
          hfull j ▸ (show z ∈ (Subtype.val : S → ℂ) '' (j : Set S) from ⟨⟨z,hz.1⟩,hzC,rfl⟩)
        exact False.elim (disjoint_left.mp hh hzfull (closedBall_subset_closedBall hρT hz.2))
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [himage i] at hi
      obtain ⟨w,_hw,rfl⟩ := hi.1
      exact ⟨w.property,hi.2⟩
  · intro i j hij z hz
    rw [himage i,himage j] at hz
    obtain ⟨w,hw,rfl⟩ := hz.1.1
    obtain ⟨v,hv,hvw⟩ := hz.2.1
    have hvw' : v = w := Subtype.ext hvw
    subst v
    have hij' : (i.val : Set S) ≠ (j.val : Set S) :=
      Subtype.val_injective.ne (Subtype.val_injective.ne hij)
    have hwV := hpair i.val i.val.property j.val j.val.property hij' ⟨hw,hv⟩
    have hwp : w = p := by
      by_contra hne
      have hlabels : (⟨p,hpV⟩ : V) ≠ ⟨w,hwV⟩ := by
        intro hh
        exact hne (congrArg (fun q : V => (q : S)) hh).symm
      have hfar := hdis hlabels
      exact disjoint_left.mp hfar (closedBall_subset_closedBall hρT hz.1.2)
        (mem_closedBall_self hT.le)
    exact congrArg Subtype.val hwp
end MCWDClassification
