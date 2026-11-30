module
public import MCWDClassification.Prop52ShrinkingPeriodLimitRigidity

@[expose] public section
open Set Function Filter Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Primitive signed shrinking periods force each finite holomorphic limit
of the actual cover maps to be identity or negative identity. The integer
sign is allowed to vary; a frequent sign is retained along a subsequence. -/
theorem prop52_limit_signed_identity_of_shrinking_primitive_period
    (S : Set ℂ) (hS : IsPreconnected S) (hreal : ∀ r : ℝ, (r : ℂ) ∈ S)
    (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ) (t : ℕ → ℝ) (j : ℕ → ℤ)
    (ht : Tendsto t atTop (𝓝 0)) (htpos : ∀ᶠ n in atTop, 0 < t n)
    (hf0 : ∀ᶠ n in atTop, f n 0 = 0)
    (hj : ∀ᶠ n in atTop, j n = 1 ∨ j n = -1)
    (hper : ∀ᶠ n in atTop, ∀ r : ℝ,
      f n ((r+t n : ℝ) : ℂ) = f n (r : ℂ)+(j n : ℂ)*(t n : ℂ))
    (hconv : TendstoLocallyUniformlyOn f F atTop S) (hF : AnalyticOnNhd ℂ F S) :
    EqOn F id S ∨ EqOn F (fun z : ℂ => -z) S := by
  classical
  by_cases hp : ∃ᶠ n in atTop, j n = 1
  · obtain ⟨φ,hφ,hφj⟩ := Filter.subseq_forall_of_frequently (p := fun n : ℕ => j n = 1)
      (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop) hp
    change ∀ n, j (φ n) = 1 at hφj
    have hconvφ : TendstoLocallyUniformlyOn (fun n => f (φ n)) F atTop S := by
      intro V hV x hx
      obtain ⟨T,hT,hTU⟩ := hconv V hV x hx
      exact ⟨T,hT,hφ.eventually hTU⟩
    have hperφ : ∀ᶠ n in atTop, ∀ r : ℝ,
        f (φ n) ((r+t (φ n) : ℝ) : ℂ) = f (φ n) (r : ℂ)+(1 : ℤ)* (t (φ n) : ℂ) := by
      filter_upwards [hφ.eventually hper] with n hn
      intro r
      simpa only [hφj n,Int.cast_one,id_eq] using hn r
    have h := prop52_limit_linear_of_shrinking_integer_period S hS hreal
      (fun n => f (φ n)) F (fun n => t (φ n)) 1 (ht.comp hφ)
      (hφ.eventually htpos) (hφ.eventually hf0) hperφ hconvφ hF
    exact Or.inl (fun w hw => by simpa only [Int.cast_one,one_mul,id_eq] using h hw)
  · have hjn : ∀ᶠ n in atTop, j n = -1 := by
      filter_upwards [hj,not_frequently.mp hp] with n hn hnp
      exact hn.resolve_left hnp
    have hperm : ∀ᶠ n in atTop, ∀ r : ℝ,
        f n ((r+t n : ℝ) : ℂ) = f n (r : ℂ)+(-1 : ℤ)*(t n : ℂ) := by
      filter_upwards [hper,hjn] with n hn hjn
      intro r
      simpa only [hjn] using hn r
    have h := prop52_limit_linear_of_shrinking_integer_period S hS hreal
      f F t (-1) ht htpos hf0 hperm hconv hF
    exact Or.inr (by simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using h)
end MCWDClassification
