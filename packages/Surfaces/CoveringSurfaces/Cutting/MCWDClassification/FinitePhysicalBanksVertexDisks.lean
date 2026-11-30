module
public import MCWDClassification.FullBanksNonincidentVertexAvoidance
public import MCWDClassification.FiniteVertexDisjointDisks
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- ONE positive vertex-disk scale and signed-bank offset scale are derived
from the original finite physical graph and its actual analytic parameters.
Every full bank avoids every nonincident vertex disk; the vertex disks are
pairwise disjoint. This includes all signs and any subsequently selected edges. -/
theorem finite_physical_banks_nonincident_vertex_disks
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i)) :
    ∃ R η : ℝ,0 < R ∧ 0 < η ∧
      Pairwise (fun p q : V => Disjoint (closedBall ((p : S) : ℂ) R) (closedBall ((q : S) : ℂ) R)) ∧
      ∀ (i : G) (p : V),(p : S) ∉ (i : Set S) → ∀ h : ℝ,|h| ≤ η →
        Disjoint (inverseAxisBank (e i) (d i) h '' Icc (a i) (b i)) (closedBall ((p : S) : ℂ) R) := by
  classical
  have hparam' (i : G) (t : ℝ) (ht : t ∈ Icc (a i) (b i)) :
      (δ i t : ℂ) = inverseAxisBank (e i) (d i) 0 t := by
    simpa only [inverseAxisBank,inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using hparam i t ht
  have hlocal (i : G) (p : V) : ∃ R η : ℝ,0 < R ∧ 0 < η ∧
      ((p : S) ∉ (i : Set S) → ∀ h : ℝ,|h| ≤ η →
        Disjoint (inverseAxisBank (e i) (d i) h '' Icc (a i) (b i)) (closedBall ((p : S) : ℂ) R)) := by
    by_cases hpi : (p : S) ∈ (i : Set S)
    · exact ⟨1,1,zero_lt_one,zero_lt_one,fun h => False.elim (h hpi)⟩
    · have hp : ((p : S) : ℂ) ∉ inverseAxisBank (e i) (d i) 0 '' Icc (a i) (b i) := by
        rintro ⟨t,ht,heq⟩
        have hδ : δ i t = (p : S) := Subtype.ext ((hparam' i t ht).trans heq)
        exact hpi (hclosed i ▸ ⟨t,ht,hδ⟩)
      have ht : ∀ t ∈ Icc (a i) (b i),inverseAxisOffsetCoord (d i) 0 t ∈ (e i).target := by
        simpa only [inverseAxisOffsetCoord,Complex.ofReal_zero,zero_add] using htarget i
      obtain ⟨R,η,hR,hη,havoid⟩ := actual_full_axis_banks_avoid_nonincident_vertex
        (e i) (hei i) (hd i) ht ((p : S) : ℂ) hp
      exact ⟨R,η,hR,hη,fun _ h hh => (havoid h hh).2⟩
  choose R η hR hη hsep using hlocal
  obtain ⟨R₀,hR₀,hRle⟩ := finite_positive_family_common_lower_bound
    (fun ip : G × V => R ip.1 ip.2) (fun ip => hR ip.1 ip.2)
  obtain ⟨η₀,hη₀,hηle⟩ := finite_positive_family_common_lower_bound
    (fun ip : G × V => η ip.1 ip.2) (fun ip => hη ip.1 ip.2)
  have hinj : Injective (fun p : V => ((p : S) : ℂ)) :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨R₁,hR₁,hdis⟩ := finite_distinct_centres_disjoint_closed_balls _ hinj
  refine ⟨min R₀ R₁,η₀,lt_min hR₀ hR₁,hη₀,?_,?_⟩
  · intro p q hpq
    exact (hdis hpq).mono (closedBall_subset_closedBall (min_le_right _ _))
      (closedBall_subset_closedBall (min_le_right _ _))
  · intro i p hpi h hh
    exact (hsep i p hpi h (hh.trans (hηle (i,p)))).mono_right
      (closedBall_subset_closedBall ((min_le_left _ _).trans (hRle (i,p))))
end MCWDClassification
