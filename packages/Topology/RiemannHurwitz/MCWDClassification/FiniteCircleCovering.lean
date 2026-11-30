module
public import MCWDClassification.CoveringJordanLift
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification

/-- A finite-fibre covering of the circle contains a Jordan curve. Lift
its real parametrisation; two integer-period endpoints coincide in the
finite fibre, giving a closed locally injective interval curve. -/
theorem exists_jordan_curve_of_finite_circle_covering
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : X → Circle) (hc : IsCoveringMap p)
    (hf : (p ⁻¹' {1}).Finite) (a : X) (ha : p a = 1) :
    ∃ J : Set X, TauCeti.IsJordanCurve J := by
  let c : C(ℝ, Circle) := ⟨Circle.exp, Circle.isCoveringMap_exp.continuous⟩
  obtain ⟨b, ⟨_, hb⟩, _⟩ := hc.existsUnique_continuousMap_lifts c 0 a
    (by simpa [c] using ha)
  have hlocal : IsLocallyInjective b := by
    intro t
    obtain ⟨V, hV, ht, hVI⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.isLocallyInjective t
    refine ⟨V, hV, ht, ?_⟩
    intro s hs r hr he
    apply hVI hs hr
    exact (congrFun hb s).symm.trans ((congrArg p he).trans (congrFun hb r))
  let e : ℕ → p ⁻¹' {1} := fun n => ⟨b ((n : ℝ) * (2 * Real.pi)), by
    change p (b ((n : ℝ) * (2 * Real.pi))) = 1
    rw [show p (b ((n : ℝ) * (2 * Real.pi))) = Circle.exp ((n : ℝ) * (2 * Real.pi))
      from congrFun hb _]
    exact_mod_cast Circle.exp_int_mul_two_pi (n : ℤ)⟩
  let : Finite (p ⁻¹' {1}) := hf.to_subtype
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite e
  let r : ℝ := (i : ℝ) * (2 * Real.pi)
  let s : ℝ := (j : ℝ) * (2 * Real.pi)
  have hrs : r ≠ s := by
    intro h
    have hcast : (i : ℝ) = (j : ℝ) :=
      mul_right_cancel₀ (ne_of_gt (mul_pos (by norm_num) Real.pi_pos)) h
    exact hij (Nat.cast_injective hcast)
  let l : C(unitInterval, ℝ) := ⟨fun t => r + (s - r) * (t : ℝ), by fun_prop⟩
  have hl : Injective l := by
    intro t u heq
    apply Subtype.ext
    have heq' : r + (s - r) * (t : ℝ) = r + (s - r) * (u : ℝ) := heq
    exact mul_left_cancel₀ (sub_ne_zero.mpr hrs.symm) (add_left_cancel heq')
  let β : C(unitInterval, X) := b.comp l
  have hβ : IsLocallyInjective β := hlocal.comp_right l.continuous hl
  have hclosed : β 0 = β 1 := by
    have he' : b r = b s := congrArg Subtype.val he
    simpa [β, l] using he'
  obtain ⟨J, _, hj⟩ := exists_jordan_subcurve_of_locallyInjective β hβ
    ⟨0, 1, by norm_num, hclosed⟩
  exact ⟨J, hj⟩

/-- Real charts on a covering of the circle are obtained by composing
its local inverse charts with those of the exponential covering. -/
theorem real_charts_of_circle_covering
    {X : Type*} [TopologicalSpace X]
    (p : X → Circle) (hc : IsCoveringMap p) (x : X) :
    ∃ e : OpenPartialHomeomorph X ℝ, x ∈ e.source := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (p x)
  obtain ⟨e, he, heq⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph r
  obtain ⟨f, hf, hfq⟩ := hc.isLocalHomeomorph x
  refine ⟨f.trans e.symm, hf, ?_⟩
  have ht := e.map_source he
  have hval : e r = p x := by rw [← heq]; exact hr
  rw [hval] at ht
  change f x ∈ e.target
  rw [← hfq]
  exact ht

/-- A connected finite covering of a circle is a circle. The required
real-coordinate charts follow from the covering itself. -/
theorem jordan_univ_of_finite_circle_covering
    {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X]
    (p : X → Circle) (hc : IsCoveringMap p)
    (hf : (p ⁻¹' {1}).Finite) (a : X) (ha : p a = 1) :
    TauCeti.IsJordanCurve (univ : Set X) := by
  obtain ⟨J, hj⟩ := exists_jordan_curve_of_finite_circle_covering p hc hf a ha
  exact (jordan_curve_eq_univ_of_real_charts hj (fun x _ => real_charts_of_circle_covering p hc x)) ▸ hj

/-- A nonempty connected proper covering of the circle is a circle.
Properness supplies finite fibres and surjectivity. -/
theorem jordan_univ_of_proper_circle_covering
    {X : Type*} [TopologicalSpace X] [T2Space X] [PreconnectedSpace X] [Nonempty X]
    (p : X → Circle) (hc : IsCoveringMap p) (hp : IsProperMap p) :
    TauCeti.IsJordanCurve (univ : Set X) := by
  obtain ⟨a, ha⟩ := surjective_of_proper_localHomeomorph p hp hc.isLocalHomeomorph 1
  exact jordan_univ_of_finite_circle_covering p hc
    (finite_fibres_of_proper_localHomeomorph p hp hc.isLocalHomeomorph 1) a ha

end MCWDClassification
