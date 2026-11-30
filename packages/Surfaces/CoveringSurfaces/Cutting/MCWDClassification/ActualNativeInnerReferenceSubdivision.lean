module
public import MCWDClassification.ActualNativeBankCirclePieceCover
public import MCWDClassification.BankCircleReferenceArcSeams
@[expose] public section
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace MCWDClassification

/-- ACTUAL finite seam subdivision of normalized relative curves of the
SAME selected-axis inner region. The native graph derives the original
bank/semicircle reference cover and finite seams first. Every original
injective relative curve is then subdivided and assigned to those pieces;
no drawing, piece cover, assignment or variation-budget conclusion is an
input. Signed bank labels and their full original aggregate budget survive. -/
theorem actual_native_inner_reference_subdivision
    {ι : Type*} [Fintype ι] {S Ω : Set ℂ} (hΩ : IsOpen Ω)
    (V : Finset S) (G : Finset (Set S))
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C →
      Disjoint (B \ (V : Set S)) (C \ (V : Set S)) ∧ B ∩ C ⊆ (V : Set S))
    (δ : G → ℝ → S) (e : G → OpenPartialHomeomorph ℂ ℂ)
    (hei : ∀ i,AnalyticOnNhd ℂ (e i).symm (e i).target)
    (d a b : G → ℝ) (hd : ∀ i,d i ≠ 0) (hab : ∀ i,a i < b i)
    (hδc : ∀ i,ContinuousOn (δ i) (Icc (a i) (b i)))
    (htarget : ∀ i,∀ t ∈ Icc (a i) (b i),(((d i*t : ℝ) : ℂ)*Complex.I) ∈ (e i).target)
    (hparam : ∀ i,∀ t ∈ Icc (a i) (b i),(δ i t : ℂ) = (e i).symm (((d i*t : ℝ) : ℂ)*Complex.I))
    (hclosed : ∀ i : G,(i : Set S) = δ i '' Icc (a i) (b i))
    (hopen : ∀ i : G,(i : Set S) \ (V : Set S) = δ i '' Ioo (a i) (b i))
    (edge : ι → G) (hedge : Injective edge)
    (hrel : ∀ i,∀ t ∈ Ioo (a (edge i)) (b (edge i)),(δ (edge i) t : ℂ) ∈ Ω)
    (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ (Subtype.val : S → ℂ) '' (V : Set S))
    (hends : ∀ i,(δ (edge i) (a (edge i)) : ℂ) ∈ Z ∧ (δ (edge i) (b (edge i)) : ℂ) ∈ Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ ∈ Ioo 0 R,
      ∃ (η : ℝ) (τ₀ τ₁ : G → ℝ → ℝ) (u v : G → ℝ),0 < η ∧
        (∀ i : G,a i < u i ∧ u i ≤ v i ∧ v i < b i) ∧
        (∀ i : ι,∀ k : ℝ,|k| ≤ η → ∀ t ∈ Icc (u (edge i)) (v (edge i)),
          inverseAxisOffsetCoord (d (edge i)) k t ∈ (e (edge i)).target ∧
          inverseAxisBank (e (edge i)) (d (edge i)) k t ∈ Ω ∧
          (k ≠ 0 → inverseAxisBank (e (edge i)) (d (edge i)) k t ∉ S)) ∧
        ∀ h ∈ Ioc 0 η,
        let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
        let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
        let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
        let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
        ∃ β : Z → Bool → ℝ → ℂ,
        (∀ p s,β p s '' Icc 0 1 ⊆ sphere (p : ℂ) ρ ∧
          eVariationOn (fun t => NoWanderingDomains.stereoEmbed (β p s t : OnePoint ℂ)) (Icc 0 1) ≤
            ENNReal.ofReal (4*Real.pi*ρ)) ∧
        let ξ : Sum (ι × Bool) (Z × Bool) → ℝ → ℂ := Sum.elim γ (fun j => β j.1 j.2)
        let lo : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim l (fun _ => 0)
        let up : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim r (fun _ => 1)
        let T : Set ℂ := ((range fun z => γ z (l z)) ∪ (range fun z => γ z (r z))) ∪
          (range fun p : Z => (p : ℂ)+(ρ : ℂ)) ∪ (range fun p : Z => (p : ℂ)-(ρ : ℂ))
        (∀ z,u (edge z.1) ≤ l z ∧ r z ≤ v (edge z.1)) ∧
        T.Finite ∧
        (∀ i,lo i < up i ∧ ContinuousOn (ξ i) (Icc (lo i) (up i)) ∧ InjOn (ξ i) (Icc (lo i) (up i))) ∧
        (∀ i j,i ≠ j → (ξ i '' Icc (lo i) (up i)) ∩ (ξ j '' Icc (lo j) (up j)) ⊆ T) ∧
        frontier K ⊆ ⋃ i,ξ i '' Icc (lo i) (up i) ∧
        (∀ J : Finset (ι × Bool),
          (∑ z ∈ J,eVariationOn (fun t => NoWanderingDomains.stereoEmbed (γ z t : OnePoint ℂ)) (Icc (l z) (r z))) ≤
          (∑ z ∈ J,∫⁻ t in Ioo (a (edge z.1)) (b (edge z.1)),ENNReal.ofReal
            (2*‖deriv (inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0) t‖ /
              (1+‖inverseAxisBank (e (edge z.1)) (d (edge z.1)) 0 t‖^2))) + ENNReal.ofReal ε) ∧
        (∀ (W : Set ℂ),IsOpen W → W ⊆ Ω → closure (W \ K) ∩ Ω ⊆ W →
          ∀ ψ : ℝ → ℂ,ContinuousOn ψ (Icc 0 1) → InjOn ψ (Icc 0 1) →
          ψ '' Ioo 0 1 ⊆ frontier (W \ K) ∩ Ω →
          ∃ (E : Finset (ℝ × ℝ)) (piece : E → Sum (ι × Bool) (Z × Bool)),
            (∀ q ∈ E,0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
              ψ q.1 ∈ insert (ψ 0) (insert (ψ 1) T) ∧
              ψ q.2 ∈ insert (ψ 0) (insert (ψ 1) T) ∧
              Disjoint (ψ '' Ioo q.1 q.2) (insert (ψ 0) (insert (ψ 1) T))) ∧
            (∀ q : E,ψ '' Icc q.val.1 q.val.2 ⊆ ξ (piece q) '' Icc (lo (piece q)) (up (piece q))) ∧
            (∀ q : E,∀ z : ι × Bool,piece q = Sum.inl z →
              ∃ t ∈ Icc (l z) (r z),γ z t ∈ W) ∧
            (⋃ q ∈ E,ψ '' Icc q.1 q.2) = ψ '' Icc 0 1 ∧
            (⋃ q ∈ E,ψ '' Ioo q.1 q.2) = (ψ '' Icc 0 1) \ insert (ψ 0) (insert (ψ 1) T) ∧
            ∀ q ∈ E,∀ t ∈ E,q ≠ t → Disjoint (ψ '' Ioo q.1 q.2) (ψ '' Ioo t.1 t.2)) := by
  classical
  obtain ⟨R,hR,hdata⟩ := actual_native_inner_bank_circle_piece_cover hΩ V G hcompact hcover hpair
    δ e hei d a b hd hab hδc htarget hparam hclosed hopen edge hedge hrel Z hZ hends hε
  refine ⟨R,hR,?_⟩
  intro ρ hρ
  obtain ⟨η,τ₀,τ₁,u,v,hη,hbr,hrect,hpieces⟩ := hdata ρ hρ
  refine ⟨η,τ₀,τ₁,u,v,hη,hbr,hrect,?_⟩
  intro h hh
  obtain ⟨hb,hbank,htrim,hM,hPc,hPi,hfront,hbudget⟩ := hpieces h hh
  let γ := fun z : ι × Bool => inverseAxisBank (e (edge z.1)) (d (edge z.1)) (if z.2 then h else -h)
  let l := fun z : ι × Bool => τ₀ (edge z.1) (if z.2 then h else -h)
  let r := fun z : ι × Bool => τ₁ (edge z.1) (if z.2 then h else -h)
  let M : Set ℂ := (range fun z => γ z (l z)) ∪ (range fun z => γ z (r z))
  obtain ⟨β,hβ,hT,hξ,hξpair,hξcover⟩ := bank_circle_embedded_reference_seams γ l r
    (fun p : Z => (p : ℂ)) hρ.1 (fun z => (hbank z).1) (fun z => (hbank z).2.1) M hM hPi
  let ξ : Sum (ι × Bool) (Z × Bool) → ℝ → ℂ := Sum.elim γ (fun j => β j.1 j.2)
  let lo : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim l (fun _ => 0)
  let up : Sum (ι × Bool) (Z × Bool) → ℝ := Sum.elim r (fun _ => 1)
  let T : Set ℂ := M ∪ (range fun p : Z => (p : ℂ)+(ρ : ℂ)) ∪ (range fun p : Z => (p : ℂ)-(ρ : ℂ))
  let P := fun i => ξ i '' Icc (lo i) (up i)
  let K := selectedAxisObstacle Z (e ∘ edge) (d ∘ edge) (a ∘ edge) (b ∘ edge) ρ h
  have hcov : frontier K ⊆ ⋃ i,P i := by
    intro z hz
    rw [hξcover]
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hfront hz)
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    | inr p => exact Or.inr (mem_iUnion.mpr ⟨p,hi⟩)
  have hPc' : ∀ i,IsClosed (P i) := fun i => (isCompact_Icc.image_of_continuousOn (hξ i).1).isClosed
  refine ⟨β,fun p s => ⟨(hβ p s).2.2.1,(hβ p s).2.2.2⟩,htrim,hT,?_,hξpair,hcov,hbudget,?_⟩
  · intro i
    refine ⟨?_,hξ i⟩
    cases i with
    | inl i => exact (hb i).2.1
    | inr i => exact zero_lt_one
  · intro W hW hWΩ hcl ψ hψc hψi hψ
    have hrel := relative_inner_region_frontier_eq hW hWΩ hcl
    have hopenCover : ψ '' Ioo 0 1 ⊆ ⋃ i,P i := by
      intro z hz
      exact hcov ((hrel ▸ hψ hz).1)
    have hclosure : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    have hψfull : ψ '' Icc 0 1 ⊆ ⋃ i,P i := by
      have hc : ContinuousOn ψ (closure (Ioo (0 : ℝ) 1)) := hclosure ▸ hψc
      have him := hc.image_closure
      rw [hclosure] at him
      exact him.trans (closure_minimal hopenCover (isClosed_iUnion_of_finite hPc'))
    obtain ⟨E,piece,hE,hassign,hclosed,hopen,hdis⟩ :=
      finite_embedded_arc_closed_piece_assignment P hPc' T hT hξpair ψ hψc hψi hψfull
    refine ⟨E,piece,hE,hassign,?_,hclosed,hopen,hdis⟩
    intro q z hlabel
    let t := (q.val.1+q.val.2)/2
    have hq := hE q q.property
    have htq : t ∈ Ioo q.val.1 q.val.2 := by dsimp [t];constructor <;> linarith [hq.2.1]
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.trans_lt htq.1,htq.2.trans_le hq.2.2.1⟩
    have htW : ψ t ∈ W := (hrel ▸ hψ ⟨t,ht,rfl⟩).2
    have htp := hassign q ⟨t,Ioo_subset_Icc_self htq,rfl⟩
    rw [hlabel] at htp
    obtain ⟨s,hs,heq⟩ := htp
    refine ⟨s,hs,?_⟩
    change ξ (Sum.inl z) s ∈ W
    rw [heq]
    exact htW
end MCWDClassification
