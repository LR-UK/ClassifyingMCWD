module
public import MCWDClassification.ActualTerminalEdgeCircleCuts
@[expose] public section
noncomputable section
open Set Function Metric Filter
open scoped Topology
namespace MCWDClassification

/-- Simultaneous cuts of ONE ORIGINAL full edge. The signed offset h is
unchanged at both ends. Compact midpoint tails derive strict parameter
separation, disjoint vertex disks, and avoidance of BOTH disks by the
middle bank; no ordering or avoidance certificate is supplied. -/
theorem actual_axis_bank_simultaneous_two_ended_cuts
    (e : OpenPartialHomeomorph ℂ ℂ) (hei : AnalyticOnNhd ℂ e.symm e.target)
    {d a b : ℝ} (hd : d ≠ 0) (hab : a < b)
    (htarget : ∀ t ∈ Icc a b,inverseAxisOffsetCoord d 0 t ∈ e.target) :
    ∃ R : ℝ,0 < R ∧ ∀ ρ₀ ∈ Ioo 0 R,∀ ρ₁ ∈ Ioo 0 R,
      Disjoint (closedBall (inverseAxisBank e d 0 a) ρ₀) (closedBall (inverseAxisBank e d 0 b) ρ₁) ∧
      ∃ (η : ℝ) (τ₀ τ₁ : ℝ → ℝ),0 < η ∧
        ContinuousOn τ₀ (Icc (-η) η) ∧ ContinuousOn τ₁ (Icc (-η) η) ∧
        ContinuousOn (fun h => inverseAxisBank e d h (τ₀ h)) (Icc (-η) η) ∧
        ContinuousOn (fun h => inverseAxisBank e d h (τ₁ h)) (Icc (-η) η) ∧
        ContinuousAt τ₀ 0 ∧ ContinuousAt τ₁ 0 ∧
        ContinuousAt (fun h => inverseAxisBank e d h (τ₀ h)) 0 ∧
        ContinuousAt (fun h => inverseAxisBank e d h (τ₁ h)) 0 ∧
        ∀ h : ℝ,|h| ≤ η →
          a < τ₀ h ∧ τ₀ h < (a+b)/2 ∧ (a+b)/2 < τ₁ h ∧ τ₁ h < b ∧
          inverseAxisBank e d h (τ₀ h) ∈ sphere (inverseAxisBank e d 0 a) ρ₀ ∧
          inverseAxisBank e d h (τ₁ h) ∈ sphere (inverseAxisBank e d 0 b) ρ₁ ∧
          inverseAxisBank e d h (τ₀ h) ∈ e.source ∧ inverseAxisBank e d h (τ₁ h) ∈ e.source ∧
          e (inverseAxisBank e d h (τ₀ h)) = inverseAxisOffsetCoord d h (τ₀ h) ∧
          e (inverseAxisBank e d h (τ₁ h)) = inverseAxisOffsetCoord d h (τ₁ h) ∧
          (∀ t ∈ Ioo (τ₀ h) (τ₁ h),inverseAxisBank e d h t ∉ closedBall (inverseAxisBank e d 0 a) ρ₀ ∧
            inverseAxisBank e d h t ∉ closedBall (inverseAxisBank e d 0 b) ρ₁) ∧
          (inverseAxisBank e d h '' Icc (τ₀ h) (τ₁ h)) ∩ sphere (inverseAxisBank e d 0 a) ρ₀ =
            {inverseAxisBank e d h (τ₀ h)} ∧
          (inverseAxisBank e d h '' Icc (τ₀ h) (τ₁ h)) ∩ sphere (inverseAxisBank e d 0 b) ρ₁ =
            {inverseAxisBank e d h (τ₁ h)} := by
  let m := (a+b)/2
  have ham : a < m := by dsimp [m];linarith
  have hmb : m < b := by dsimp [m];linarith
  have hrev (h t : ℝ) : inverseAxisBank e (-d) h t = inverseAxisBank e d h (-t) := by
    simpa only [neg_neg] using inverseAxisBank_neg_neg_param e d h (-t)
  have htRev : ∀ t ∈ Icc (-b) (-a),inverseAxisOffsetCoord (-d) 0 t ∈ e.target := by
    intro t ht
    have hh := htarget (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa only [← inverseAxisOffsetCoord_neg_neg_param d 0 (-t),neg_neg] using hh
  obtain ⟨R₀,hR₀,hcut₀⟩ := actual_axis_bank_coherent_cuts_full_tail_avoidance e hei hd hab htarget
  obtain ⟨R₁,hR₁,hcut₁⟩ := actual_terminal_axis_bank_coherent_cuts_full_tail_avoidance e hei hd hab htarget
  obtain ⟨A,α,hA,hα,htail₀⟩ := actual_axis_bank_compact_tail_avoids_vertex_discs e hei hd ham hmb.le htarget
  obtain ⟨B,β,hB,hβ,htail₁⟩ := actual_axis_bank_compact_tail_avoids_vertex_discs e hei (neg_ne_zero.mpr hd)
    (neg_lt_neg hmb) (neg_le_neg ham.le) htRev
  let M := min R₀ (min R₁ (min A B))
  have hM : 0 < M := lt_min hR₀ (lt_min hR₁ (lt_min hA hB))
  have hM₀ : M ≤ R₀ := min_le_left _ _
  have hM₁ : M ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hMA : M ≤ A := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMB : M ≤ B := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let R := M/4
  have hR : 0 < R := by dsimp [R];positivity
  have hRM : R < M := by dsimp [R];linarith
  have hdist : 4*R < dist (inverseAxisBank e d 0 a) (inverseAxisBank e d 0 b) := by
    have hh := (htail₀ 0 (by simpa using hα.le)).1 b ⟨hmb.le,le_rfl⟩
    rw [← dist_eq_norm,dist_comm] at hh
    dsimp [R]
    linarith
  refine ⟨R,hR,?_⟩
  intro ρ₀ hρ₀ ρ₁ hρ₁
  have hdisk : Disjoint (closedBall (inverseAxisBank e d 0 a) ρ₀) (closedBall (inverseAxisBank e d 0 b) ρ₁) := by
    apply disjoint_left.mpr
    intro z hz₀ hz₁
    have hh := dist_triangle (inverseAxisBank e d 0 a) z (inverseAxisBank e d 0 b)
    have h₀ := mem_closedBall.mp hz₀
    have h₁ := mem_closedBall.mp hz₁
    rw [dist_comm (inverseAxisBank e d 0 a) z] at hh
    linarith [hρ₀.2,hρ₁.2]
  obtain ⟨u₀,t₀,v₀,η₀,τ₀,hau₀,_hut₀,_htv₀,hv₀b,hη₀,_hτ₀,hon₀,hpon₀,hc₀,hpc₀,hdata₀⟩ :=
    hcut₀ ρ₀ ⟨hρ₀.1,hρ₀.2.trans (hRM.trans_le hM₀)⟩
  obtain ⟨u₁,t₁,v₁,η₁,τ₁,hau₁,_hut₁,_htv₁,hv₁b,hη₁,_hτ₁,hon₁,hpon₁,hc₁,hpc₁,hdata₁⟩ :=
    hcut₁ ρ₁ ⟨hρ₁.1,hρ₁.2.trans (hRM.trans_le hM₁)⟩
  let η := min η₀ (min η₁ (min α β))
  have hη : 0 < η := lt_min hη₀ (lt_min hη₁ (lt_min hα hβ))
  have hη₀le : η ≤ η₀ := min_le_left _ _
  have hη₁le : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηα : η ≤ α := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηβ : η ≤ β := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub₀ := Icc_subset_Icc (neg_le_neg hη₀le) hη₀le
  have hsub₁ := Icc_subset_Icc (neg_le_neg hη₁le) hη₁le
  refine ⟨hdisk,η,τ₀,τ₁,hη,hon₀.mono hsub₀,hon₁.mono hsub₁,hpon₀.mono hsub₀,hpon₁.mono hsub₁,hc₀,hc₁,hpc₀,hpc₁,?_⟩
  intro h hh
  have h₀ := hdata₀ h (hh.trans hη₀le)
  have h₁ := hdata₁ h (hh.trans hη₁le)
  have haτ₀ : a < τ₀ h := hau₀.trans h₀.1.1
  have hτ₀b : τ₀ h < b := h₀.1.2.trans hv₀b
  have haτ₁ : a < τ₁ h := hau₁.trans h₁.1.1
  have hτ₁b : τ₁ h < b := h₁.1.2.trans hv₁b
  have hτ₀m : τ₀ h < m := by
    by_contra hm
    have hfar := (htail₀ h (hh.trans hηα)).1 (τ₀ h) ⟨le_of_not_gt hm,hτ₀b.le⟩
    have hn : ‖inverseAxisBank e d h (τ₀ h)-inverseAxisBank e d 0 a‖ = ρ₀ := by
      simpa only [mem_sphere,dist_eq_norm] using h₀.2.1
    rw [hn] at hfar
    linarith [hρ₀.2,hRM,hMA]
  have hmτ₁ : m < τ₁ h := by
    by_contra hm
    have hfar := (htail₁ h (hh.trans hηβ)).1 (-τ₁ h)
      ⟨by linarith [le_of_not_gt hm],by linarith⟩
    simp only [hrev,neg_neg] at hfar
    have hn : ‖inverseAxisBank e d h (τ₁ h)-inverseAxisBank e d 0 b‖ = ρ₁ := by
      simpa only [mem_sphere,dist_eq_norm] using h₁.2.1
    rw [hn] at hfar
    linarith [hρ₁.2,hRM,hMB]
  have hτlt : τ₀ h < τ₁ h := hτ₀m.trans hmτ₁
  refine ⟨haτ₀,hτ₀m,hmτ₁,hτ₁b,h₀.2.1,h₁.2.1,h₀.2.2.1,h₁.2.2.1,h₀.2.2.2.1,h₁.2.2.2.1,?_,?_,?_⟩
  · intro t ht
    exact ⟨h₀.2.2.2.2.1 t ⟨ht.1,ht.2.le.trans hτ₁b.le⟩,
      h₁.2.2.2.2.1 t ⟨haτ₀.le.trans ht.1.le,ht.2⟩⟩
  · ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hs⟩
      exact h₀.2.2.2.2.2 ▸ (show inverseAxisBank e d h t ∈
        (inverseAxisBank e d h '' Icc (τ₀ h) b) ∩ sphere (inverseAxisBank e d 0 a) ρ₀ from
          ⟨⟨t,⟨ht.1,ht.2.trans hτ₁b.le⟩,rfl⟩,hs⟩)
    · intro hz
      rw [mem_singleton_iff] at hz
      subst z
      exact ⟨⟨τ₀ h,⟨le_rfl,hτlt.le⟩,rfl⟩,h₀.2.1⟩
  · ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hs⟩
      exact h₁.2.2.2.2.2 ▸ (show inverseAxisBank e d h t ∈
        (inverseAxisBank e d h '' Icc a (τ₁ h)) ∩ sphere (inverseAxisBank e d 0 b) ρ₁ from
          ⟨⟨t,⟨haτ₀.le.trans ht.1,ht.2⟩,rfl⟩,hs⟩)
    · intro hz
      rw [mem_singleton_iff] at hz
      subst z
      exact ⟨⟨τ₁ h,⟨hτlt.le,le_rfl⟩,rfl⟩,h₁.2.1⟩
end MCWDClassification
