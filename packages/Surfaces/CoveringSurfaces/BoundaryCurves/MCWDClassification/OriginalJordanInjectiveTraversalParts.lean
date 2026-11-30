module
public import MCWDClassification.FiniteJordanFrontierActualRelativeCurves
public import MCWDClassification.PathConcatenationMetricVariation
public import MCWDClassification.ExplicitOpenEmbeddedIntervalGeometry
@[expose] public section
noncomputable section
open Set Function
open scoped BigOperators unitInterval
namespace MCWDClassification

/-- Every retained original relative traversal splits into one injective
crosscut or TWO injective complementary loop halves. Open parts are
physically disjoint and lie in the original relative carrier; their closed
ranges lie in its closure. ORIGINAL metric variation is EXACTLY their sum. -/
theorem original_jordan_relative_curve_injective_parts
    {Y : Type*} [PseudoEMetricSpace Y] (F : ℂ → Y)
    {C Ω : Set ℂ} (c : ActualRelativeCurve Ω)
    (hw : OriginalJordanRelativeCurveWitness C Ω c) :
    ∃ (Part : Type) (_ : Fintype Part) (a b : Part → ℂ)
      (γ : ∀ i,Path (a i) (b i)),
      (∀ i,Injective (γ i)) ∧
      (∀ i,γ i '' Ioo (0 : I) 1 ⊆ c.relativeCarrier) ∧
      (∀ i,range (γ i) ⊆ closure c.relativeCarrier) ∧
      (∀ i j,i ≠ j → Disjoint (γ i '' Ioo (0 : I) 1) (γ j '' Ioo (0 : I) 1)) ∧
      eVariationOn (fun t => F (c.trace t)) univ =
        ∑ i,eVariationOn (fun t => F (γ i t)) univ := by
  classical
  rcases hw with ⟨x,y,_hne,_e,q,r,hq,hr,_hqe,_hre,hdis,_hfull,ht,hc⟩ |
      ⟨x,y,_hne,_e,q,hqi,_hqe,a,b,ha,hab,hb,ht,hc,_hvar⟩
  · let a : Bool → ℂ := fun j => if j then (y : ℂ) else x
    let b : Bool → ℂ := fun j => if j then (x : ℂ) else y
    let γ : ∀ j,Path (a j) (b j)
      | false => q.map continuous_subtype_val
      | true => r.map continuous_subtype_val
    refine ⟨Bool,inferInstance,a,b,γ,?_,?_,?_,?_,?_⟩
    · intro j
      cases j with
      | false => exact Subtype.val_injective.comp hq
      | true => exact Subtype.val_injective.comp hr
    · intro j
      cases j with
      | false =>
        rintro z ⟨t,_htt,rfl⟩
        rw [hc]
        exact (q t).property
      | true =>
        rintro z ⟨t,_htt,rfl⟩
        rw [hc]
        exact (r t).property
    · intro j
      cases j with
      | false =>
        rintro z ⟨t,rfl⟩
        apply subset_closure
        rw [hc]
        exact (q t).property
      | true =>
        rintro z ⟨t,rfl⟩
        apply subset_closure
        rw [hc]
        exact (r t).property
    · intro i j hij
      cases i <;> cases j
      · exact False.elim (hij rfl)
      · apply disjoint_left.mpr
        rintro z ⟨s,hs,hsz⟩ ⟨t,htt,htz⟩
        have heq : q s = r t := Subtype.val_injective (hsz.trans htz.symm)
        exact disjoint_left.mp hdis ⟨s,hs,rfl⟩ ⟨t,htt,heq.symm⟩
      · apply disjoint_left.mpr
        rintro z ⟨s,hs,hsz⟩ ⟨t,htt,htz⟩
        have heq : r s = q t := Subtype.val_injective (hsz.trans htz.symm)
        exact disjoint_left.mp hdis.symm ⟨s,hs,rfl⟩ ⟨t,htt,heq.symm⟩
      · exact False.elim (hij rfl)
    · simp_rw [ht]
      have hγ (j : Bool) : eVariationOn (fun t => F (γ j t)) univ =
          if j then eVariationOn (fun t => F (r t : ℂ)) univ
          else eVariationOn (fun t => F (q t : ℂ)) univ := by
        cases j <;> rfl
      simp_rw [hγ]
      simpa only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,add_comm] using
        path_trans_metric_variation q r (fun z : C => F (z : ℂ))
  · let δ : ℝ → ℂ := fun t => (q.extend t : ℂ)
    have hδc : Continuous δ := continuous_subtype_val.comp q.continuous_extend
    have hδi : InjOn δ (Icc a b) := by
      intro s hs t htt heq
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1,hs.2.trans hb⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans htt.1,htt.2.trans hb⟩
      have heq' : q.extend s = q.extend t := Subtype.val_injective heq
      rw [q.extend_apply hs',q.extend_apply ht'] at heq'
      exact congrArg Subtype.val (hqi heq')
    obtain ⟨γ,hγ,hinj,hrange,hopen⟩ := embedded_interval_unit_path δ hab hδc.continuousOn hδi
    have hsame : c.trace = γ := funext (fun t => (ht t).trans (hγ t).symm)
    refine ⟨Unit,inferInstance,(fun _ => δ a),(fun _ => δ b),(fun _ => γ),
      (fun _ => hinj),?_,?_,?_,?_⟩
    · intro _
      rw [hopen,← hc]
    · intro _
      rw [hrange,← continuous_interval_image_closure_open_image δ hab hδc.continuousOn,← hc]
    · intro i j hne
      exact False.elim (hne (Subsingleton.elim _ _))
    · simp only [Fintype.sum_unique]
      rw [hsame]
end MCWDClassification
