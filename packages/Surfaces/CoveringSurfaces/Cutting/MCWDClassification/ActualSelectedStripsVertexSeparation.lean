module
public import MCWDClassification.ActualAxisStripsVertexSeparation
public import MCWDClassification.ActualSelectedAxisEndpoints
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- The actual SELECTED native edges satisfy full-strip separation outside
ONLY the true selected frontier-vertex disks. No disks are inserted at
unselected physical vertices inside W. Original endpoint identities derive
the filtered intersection certificate needed by compact separation. -/
theorem actual_selected_graph_strips_vertex_separation
    {S Ω W : Set ℂ} (V : Finset S) (G H : Finset (Set S)) (hHG : H ⊆ G)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C → B ∩ C ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (hselected : (frontier W ∩ Ω) \ ((Subtype.val : S → ℂ) '' (V : Set S)) =
      ⋃ A ∈ H,(Subtype.val : S → ℂ) '' (A \ (V : Set S)))
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) = ((Subtype.val : S → ℂ) '' (V : Set S)) ∩ frontier W)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let edge : H → G := fun i => ⟨i,hHG i.property⟩
    (∀ i j : H,i ≠ j →
      (inverseAxisBank (e (edge i)) (d (edge i)) 0 '' Icc (a (edge i)) (b (edge i))) ∩
        (inverseAxisBank (e (edge j)) (d (edge j)) 0 '' Icc (a (edge j)) (b (edge j))) ⊆ (Z : Set ℂ)) ∧
    ∃ η : ℝ,0 < η ∧ ∀ h : H → ℝ,(∀ i,h i ∈ Icc 0 η) →
      (∀ i,IsCompact (axisClosedStrip (e (edge i)) (d (edge i)) (a (edge i)) (b (edge i)) (h i))) ∧
      Pairwise (Disjoint on fun i =>
        axisClosedStrip (e (edge i)) (d (edge i)) (a (edge i)) (b (edge i)) (h i) \
          (⋃ p ∈ Z,closedBall p ρ)) := by
  classical
  let edge : H → G := fun i => ⟨i,hHG i.property⟩
  have hp (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      inverseAxisBank (e i) (d i) 0 t = (δ i t : ℂ) := by
    symm
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have ht (i : H) : ∀ t ∈ Icc (a (edge i)) (b (edge i)),
      inverseAxisOffsetCoord (d (edge i)) 0 t ∈ (e (edge i)).target := by
    simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget (edge i)
  have hends (i : H) := actual_selected_axis_edge_endpoints V G H hHG δ e hei d a b hd hab
    htarget hparam hclosed hopen hselected (edge i) i.property
  have hpairZ (i j : H) (hij : i ≠ j) :
      (inverseAxisBank (e (edge i)) (d (edge i)) 0 '' Icc (a (edge i)) (b (edge i))) ∩
        (inverseAxisBank (e (edge j)) (d (edge j)) 0 '' Icc (a (edge j)) (b (edge j))) ⊆ (Z : Set ℂ) := by
    rintro x ⟨⟨t,htt,rfl⟩,⟨s,hss,heq⟩⟩
    have hji : δ (edge j) s = δ (edge i) t := by
      apply Subtype.ext
      simpa only [hp (edge j) s hss,hp (edge i) t htt] using heq
    have hiG : δ (edge i) t ∈ (edge i : Set S) := (hclosed (edge i)).symm ▸ ⟨t,htt,rfl⟩
    have hjG : δ (edge i) t ∈ (edge j : Set S) :=
      hji ▸ ((hclosed (edge j)).symm ▸ (show δ (edge j) s ∈ δ (edge j) '' Icc (a (edge j)) (b (edge j)) from ⟨s,hss,rfl⟩))
    have hiV : δ (edge i) t ∈ (V : Set S) :=
      hpair _ (edge i).property _ (edge j).property (fun he => hij (Subtype.ext he)) ⟨hiG,hjG⟩
    have htend : t = a (edge i) ∨ t = b (edge i) := by
      by_contra hn
      push Not at hn
      have htio : t ∈ Ioo (a (edge i)) (b (edge i)) :=
        ⟨lt_of_le_of_ne htt.1 hn.1.symm,lt_of_le_of_ne htt.2 hn.2⟩
      have hnot : δ (edge i) t ∈ (edge i : Set S) \ (V : Set S) :=
        (hopen (edge i)).symm ▸ ⟨t,htio,rfl⟩
      exact hnot.2 hiV
    rw [hZ]
    rcases htend with rfl | rfl
    · exact (hends i).1
    · exact (hends i).2
  refine ⟨hpairZ,?_⟩
  exact finite_actual_axis_strips_disjoint_outside_vertex_disks Z (e ∘ edge)
    (fun i => hei (edge i)) (d ∘ edge) (a ∘ edge) (b ∘ edge)
    (fun i => hd (edge i)) ht hpairZ hρ
end MCWDClassification
