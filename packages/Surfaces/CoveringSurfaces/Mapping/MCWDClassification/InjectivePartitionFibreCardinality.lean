module
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Set.Card

@[expose] public section
open Set Function
open scoped ENNReal
noncomputable section
namespace MCWDClassification

/-- An actual disjoint injective partition identifies the true extended
fibre cardinality with the sum of image indicators. The correspondence is
constructed from the actual source points and the unique containing
piece, including infinite fibres. -/
theorem fibre_encard_eq_tsum_image_indicators
    {X Y : Type*} (f : X → Y) (S : Set X) (A : ℕ → Set X)
    (hcover : (⋃ n, A n) = S) (hdis : Pairwise (Disjoint on A))
    (hinj : ∀ n, InjOn f (A n)) (w : Y) :
    ({z ∈ S | f z = w}.encard : ℝ≥0∞) =
      ∑' n, (f '' A n).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  classical
  let I : Set ℕ := {n | w ∈ f '' A n}
  let R : Set X := {z ∈ S | f z = w}
  have hsub (n : ℕ) : A n ⊆ S := by
    rw [←hcover]
    exact subset_iUnion A n
  let pick (i : I) : X := i.property.choose
  have hpick (i : I) : pick i ∈ A i ∧ f (pick i) = w := i.property.choose_spec
  let η : I → R := fun i => ⟨pick i,hsub i (hpick i).1,(hpick i).2⟩
  have hηi : Injective η := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hval : pick i = pick j := congrArg Subtype.val hij
    have hj : pick i ∈ A j := by rw [hval]; exact (hpick j).1
    exact disjoint_left.mp (hdis hne) (hpick i).1 hj
  have hηs : Surjective η := by
    intro z
    have hzA : (z : X) ∈ ⋃ n, A n := hcover.symm ▸ z.property.1
    obtain ⟨n,hzn⟩ := mem_iUnion.mp hzA
    let i : I := ⟨n,⟨(z : X),hzn,z.property.2⟩⟩
    refine ⟨i,Subtype.ext ?_⟩
    exact hinj n (hpick i).1 hzn ((hpick i).2.trans z.property.2.symm)
  have hcard : I.encard = R.encard := encard_congr (Equiv.ofBijective η ⟨hηi,hηs⟩)
  have hones : (I.encard : ℝ≥0∞) =
      ∑' n, (f '' A n).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    have hs : (∑' _ : I, (1 : ℝ≥0∞)) = ∑' n, I.indicator (fun _ : ℕ => (1 : ℝ≥0∞)) n :=
      tsum_subtype I (fun _ : ℕ => (1 : ℝ≥0∞))
    rw [←ENNReal.tsum_set_one I,hs]
    apply tsum_congr
    intro n
    by_cases hn : w ∈ f '' A n
    · rw [indicator_of_mem (show n ∈ I from hn),indicator_of_mem hn]
    · rw [indicator_of_notMem (show n ∉ I from hn),indicator_of_notMem hn]
  exact (congrArg ENat.toENNReal hcard.symm).trans hones

/-- Arbitrary nonnegative target weights factor through the ACTUAL fibre
cardinality, after the preceding point/partition correspondence. -/
theorem tsum_image_indicators_eq_fibre_encard_mul
    {X Y : Type*} (f : X → Y) (S : Set X) (A : ℕ → Set X)
    (hcover : (⋃ n, A n) = S) (hdis : Pairwise (Disjoint on A))
    (hinj : ∀ n, InjOn f (A n)) (g : Y → ℝ≥0∞) (w : Y) :
    (∑' n, (f '' A n).indicator g w) =
      ({z ∈ S | f z = w}.encard : ℝ≥0∞) * g w := by
  classical
  have hterm (n : ℕ) : (f '' A n).indicator g w =
      (f '' A n).indicator (fun _ => (1 : ℝ≥0∞)) w * g w := by
    by_cases hn : w ∈ f '' A n <;> simp [hn]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right,←fibre_encard_eq_tsum_image_indicators f S A hcover hdis hinj w]
end MCWDClassification