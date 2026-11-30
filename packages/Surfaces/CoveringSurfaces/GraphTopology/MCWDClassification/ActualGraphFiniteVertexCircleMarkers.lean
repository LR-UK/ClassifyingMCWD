module
public import MCWDClassification.ActualFiniteGraphVertexRadialStars
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification
/-- Every sufficiently small original vertex circle meets the ACTUAL
finite analytic graph in finitely many physical points. Strict radial
prefixes already constructed from its charts derive this finiteness,
including boundary vertices and any number of incident edges. -/
theorem actual_finite_graph_small_vertex_circles_finite
    {S : Set ℂ} (V : Finset S) (G : Finset (Set S)) (p : S) (hpV : p ∈ V)
    (hcover : (⋃ A ∈ G,A) = univ)
    (hpair : ∀ A ∈ G,∀ B ∈ G,A ≠ B → A ∩ B ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i)) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,(S ∩ sphere (p : ℂ) ρ).Finite := by
  classical
  obtain ⟨rev,hzero,R,hR,_hR1,hstars⟩ := actual_finite_physical_graph_vertex_radial_stars
    V G p hpV hcover hpair δ e hei d a b hd hab htarget hparam hclosed hopen zero_lt_one
  let I := {i : G // p ∈ (i : Set S)}
  let D := fun i : I => if rev i then -(d i.val) else d i.val
  let A := fun i : I => if rev i then -(b i.val) else a i.val
  let γ := fun i : I => fun t : ℝ => inverseAxisBank (e i.val) (D i) 0 (A i+t)
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨s,hs,hcoverS,_hpairS⟩ := hstars ρ hρ
  have hsub : S ∩ sphere (p : ℂ) ρ ⊆ range (fun i : I => γ i (s i)) := by
    rintro z ⟨hzS,hzρ⟩
    have hzclosed : z ∈ S ∩ closedBall (p : ℂ) ρ := ⟨hzS,sphere_subset_closedBall hzρ⟩
    rw [hcoverS] at hzclosed
    obtain ⟨i,⟨t,ht,hzt⟩⟩ := mem_iUnion.mp hzclosed
    change γ i t = z at hzt
    have heq : ‖γ i t-(p : ℂ)‖ = ‖γ i (s i)-(p : ℂ)‖ := by
      rw [(hs i).2.2.2.2.2.1]
      simpa only [hzt,mem_sphere,dist_eq_norm] using hzρ
    have htend : t = s i := (hs i).2.2.2.2.1.injOn ht (right_mem_Icc.mpr (hs i).1.le) heq
    refine ⟨i,?_⟩
    change γ i (s i) = z
    simpa only [htend] using hzt
  exact (Set.finite_range _).subset hsub
end MCWDClassification
