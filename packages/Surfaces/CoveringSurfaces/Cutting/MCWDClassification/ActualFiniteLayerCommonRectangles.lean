module
public import MCWDClassification.FiniteLayerTrimEnclosure
public import MCWDClassification.PhysicalAxisFrame
public import MCWDClassification.TrimmedPhysicalEdgeBankPlacement
public import MCWDClassification.FiniteCompactBankSeparation
@[expose] public section
noncomputable section
open Set Function Metric
namespace MCWDClassification

/-- Actual per-layer compact trims are enclosed in ONE genuine all-edge
trim. On every measured relative edge, the original physical axis derives
ONE full signed rectangle in Omega and off the WHOLE graph for nonzero
offsets. No identification of the original per-layer rectangles is made. -/
theorem actual_finite_layer_common_bank_rectangles
    {S Ω : Set ℂ} (hΩ : IsOpen Ω) (V : Finset S) (G F : Finset (Set S)) (hFG : F ⊆ G)
    (hcompact : ∀ B ∈ G,IsCompact B) (hcover : (⋃ B ∈ G,B) = univ)
    (hpair : ∀ B ∈ G,∀ C ∈ G,B ≠ C → B ∩ C ⊆ (V : Set S))
    (frame : G → PhysicalAxisFrame S) (hFrame : ∀ i,(frame i).Certifies i.val V)
    (hFrel : ∀ B ∈ F,B \ (V : Set S) ⊆ (Subtype.val : S → ℂ) ⁻¹' Ω)
    (M : ℕ) (u v : ℕ → G → ℝ)
    (htrim : ∀ k ∈ Finset.range M,∀ i,(frame i).lower < u k i ∧
      u k i ≤ v k i ∧ v k i < (frame i).upper) :
    let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
    ∃ (U W : G → ℝ) (η : ℝ),0 < η ∧
      (∀ i,(frame i).lower < U i ∧ U i ≤ W i ∧ W i < (frame i).upper) ∧
      (∀ k ∈ Finset.range M,∀ i,U i ≤ u k i ∧ v k i ≤ W i) ∧
      ∀ j : F,∀ h : ℝ,|h| ≤ η → ∀ t ∈ Icc (U (inc j)) (W (inc j)),
        inverseAxisOffsetCoord (frame (inc j)).scale h t ∈ (frame (inc j)).axis.target ∧
        inverseAxisBank (frame (inc j)).axis (frame (inc j)).scale h t ∈ Ω ∧
        (h ≠ 0 → inverseAxisBank (frame (inc j)).axis (frame (inc j)).scale h t ∉ S) := by
  classical
  let inc : F → G := fun j => ⟨j.val,hFG j.property⟩
  choose U W hU hUW hW hcontains using fun i : G => finite_trim_family_common_enclosure
    (Finset.range M) (hFrame i).lower_lt_upper (fun k => u k i) (fun k => v k i)
    (fun k hk => htrim k hk i)
  have hparam (i : G) (t : ℝ) (ht : t ∈ Icc (frame i).lower (frame i).upper) :
      ((frame i).param t : ℂ) = (frame i).axis.symm ((((frame i).scale*t : ℝ) : ℂ)*Complex.I) :=
    ((hFrame i).ambient_param t ht).symm.trans ((hFrame i).ambient_axis t)
  have hrel (j : F) (t : ℝ) (ht : t ∈ Ioo (frame (inc j)).lower (frame (inc j)).upper) :
      ((frame (inc j)).param t : ℂ) ∈ Ω := by
    apply hFrel j.val j.property
    rw [(hFrame (inc j)).open_carrier]
    exact ⟨t,ht,rfl⟩
  have hper (j : F) := trimmed_finite_physical_edge_parallel_bank_placement hΩ V G j.val
    (hFG j.property) hcompact hcover (fun B hB hne => hpair j.val (hFG j.property) B hB hne)
    (frame (inc j)).param (hFrame (inc j)).closed_carrier (hFrame (inc j)).open_carrier
    (hrel j) (frame (inc j)).axis (hFrame (inc j)).inverse_analytic (hFrame (inc j)).scale_ne
    (hFrame (inc j)).axis_target (hparam (inc j)) (hU (inc j)) (hUW (inc j)) (hW (inc j))
    (ε := 1) zero_lt_one
  choose Q hQo hQs hQt hQaxis hQV hQother ηj hηj hbank _hseparate using hper
  obtain ⟨η,hη,hηle⟩ := finite_positive_family_common_lower_bound ηj hηj
  refine ⟨U,W,η,hη,fun i => ⟨hU i,hUW i,hW i⟩,fun k hk i => hcontains i k hk,?_⟩
  intro j h hh t ht
  have hb := hbank j h (hh.trans (hηle j))
  have hp := hb.2.2.1 t ht
  have hs := hQs j hp.1
  have htarget := (frame (inc j)).axis.map_source hs.2
  rw [hp.2.2.1] at htarget
  exact ⟨htarget,hs.1,fun hne hS => disjoint_left.mp (hb.2.2.2.1 hne) ⟨t,ht,rfl⟩ hS⟩
end MCWDClassification
