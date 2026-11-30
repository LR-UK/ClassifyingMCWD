module
public import MCWDClassification.RetainedAxisEdgeReversal
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- ALL actual edges incident at a retained vertex receive their original
initial/terminal orientation. Endpoint incidence and exact reversed carrier
identities are derived, without an input star or branch-label matching. -/
theorem actual_incident_axis_orientations
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S)) (p : S) (hpV : p ∈ V)
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i)) :
    let I := {i : G // p ∈ (i : Set S)}
    ∃ rev : I → Bool,
      let D := fun i : I => if rev i then -(d i.val) else d i.val
      let A := fun i : I => if rev i then -(b i.val) else a i.val
      let B := fun i : I => if rev i then -(a i.val) else b i.val
      ∀ i : I,D i ≠ 0 ∧ A i < B i ∧
        (∀ t ∈ Icc (A i) (B i),inverseAxisOffsetCoord (D i) 0 t ∈ (e i.val).target) ∧
        inverseAxisBank (e i.val) (D i) 0 (A i) = (p : ℂ) ∧
        inverseAxisBank (e i.val) (D i) 0 '' Icc (A i) (B i) =
          (Subtype.val : S → ℂ) '' (i.val : Set S) := by
  classical
  let I := {i : G // p ∈ (i : Set S)}
  have hep (i : I) : p = δ i.val (a i.val) ∨ p = δ i.val (b i.val) := by
    obtain ⟨t,ht,heq⟩ := hclosed i.val ▸ i.property
    by_cases hta : t = a i.val
    · exact Or.inl (heq.symm.trans (congrArg (δ i.val) hta))
    by_cases htb : t = b i.val
    · exact Or.inr (heq.symm.trans (congrArg (δ i.val) htb))
    have hti : t ∈ Ioo (a i.val) (b i.val) := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta),lt_of_le_of_ne ht.2 htb⟩
    have hv := (hopen i.val).symm ▸ (show δ i.val t ∈ δ i.val '' Ioo (a i.val) (b i.val) from ⟨t,hti,rfl⟩)
    exact False.elim (hv.2 (heq.symm ▸ hpV))
  have hchoice (i : I) : ∃ q : Bool,if q then p = δ i.val (b i.val) else p = δ i.val (a i.val) := by
    rcases hep i with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose rev hrev using hchoice
  have hp (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have himage (i : G) : inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) =
      (Subtype.val : S → ℂ) '' (i : Set S) := by
    rw [hclosed i,image_image]
    exact (image_congr (fun t ht => hp i t ht)).symm
  have ht (i : G) : ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget i
  refine ⟨rev,?_⟩
  dsimp only
  intro i
  have hri := hrev i
  cases hrv : rev i
  · simp only [hrv,Bool.false_eq_true,ite_false] at hri ⊢
    exact ⟨hd i.val,hab i.val,ht i.val,
      (hp i.val _ (left_mem_Icc.mpr (hab i.val).le)).symm.trans (congrArg Subtype.val hri.symm),himage i.val⟩
  · simp only [hrv,ite_true] at hri ⊢
    refine ⟨neg_ne_zero.mpr (hd i.val),neg_lt_neg (hab i.val),?_,?_,?_⟩
    · intro t htt
      have hh := ht i.val (-t) ⟨by linarith [htt.2],by linarith [htt.1]⟩
      simpa only [← inverseAxisOffsetCoord_neg_neg_param (d i.val) 0 (-t),neg_neg] using hh
    · rw [inverseAxisBank_neg_neg_param]
      exact (hp i.val _ (right_mem_Icc.mpr (hab i.val).le)).symm.trans (congrArg Subtype.val hri.symm)
    · rw [inverse_axis_reversed_interval_image]
      exact himage i.val
end MCWDClassification
