module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- Selected original PolygonalSchoenflies declarations, pinned
qinz1yang/differential-geometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0; selected statements and proof bodies unchanged. -/
public import MCWDClassification.SurfacePlanarArcCutPairPort
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import MCWDClassification.External.DifferentialGeometry.Topology.PiecewiseLinear.PLPath
@[expose] public section
noncomputable section
open Set Topology
namespace DifferentialGeometry.Topology.PiecewiseLinear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def stdTriangleLoop (t : ℝ) : Fin 3 → ℝ :=
  if t ≤ 1 / 3 then ![1 - 3 * t, 3 * t, 0]
  else if t ≤ 2 / 3 then ![0, 2 - 3 * t, 3 * t - 1]
  else ![3 * t - 2, 0, 3 - 3 * t]

theorem continuous_stdTriangleLoop : Continuous stdTriangleLoop := by
  have h₁ : Continuous fun t : ℝ => (![1 - 3 * t, 3 * t, 0] : Fin 3 → ℝ) := by fun_prop
  have h₂ : Continuous fun t : ℝ => (![0, 2 - 3 * t, 3 * t - 1] : Fin 3 → ℝ) := by fun_prop
  have h₃ : Continuous fun t : ℝ => (![3 * t - 2, 0, 3 - 3 * t] : Fin 3 → ℝ) := by fun_prop
  have h₂₃ : Continuous fun t : ℝ =>
      if t ≤ 2 / 3 then (![0, 2 - 3 * t, 3 * t - 1] : Fin 3 → ℝ)
      else ![3 * t - 2, 0, 3 - 3 * t] :=
    h₂.if_le h₃ continuous_id continuous_const (by intro t ht; subst t; norm_num)
  exact h₁.if_le h₂₃ continuous_id continuous_const (by intro t ht; subst t; norm_num)

theorem stdTriangleLoop_image : stdTriangleLoop '' Icc 0 1 = stdSimplexBoundary 2 := by
  apply Subset.antisymm
  · rintro x ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    unfold stdTriangleLoop
    split_ifs with h₁ h₂
    · refine ⟨⟨?_, ?_⟩, 2, rfl⟩
      · intro i; fin_cases i <;> dsimp <;> linarith
      · norm_num [Fin.sum_univ_succ]
    · refine ⟨⟨?_, ?_⟩, 0, rfl⟩
      · intro i; fin_cases i <;> dsimp <;> linarith
      · norm_num [Fin.sum_univ_succ]
    · refine ⟨⟨?_, ?_⟩, 1, rfl⟩
      · intro i; fin_cases i <;> dsimp <;> linarith
      · norm_num [Fin.sum_univ_succ]
  · rintro x ⟨⟨hx₀, hx₁⟩, i, hi⟩
    have hxsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_succ, add_assoc] using hx₁
    have h0 := hx₀ 0
    have h1 := hx₀ 1
    have h2 := hx₀ 2
    fin_cases i
    · refine ⟨(x 2 + 1) / 3, ⟨by linarith, by linarith⟩, ?_⟩
      unfold stdTriangleLoop
      split_ifs with ha hb <;> funext j <;> fin_cases j <;>
        dsimp at * <;> linarith
    · refine ⟨(x 0 + 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
      unfold stdTriangleLoop
      split_ifs with ha hb <;> funext j <;> fin_cases j <;>
        dsimp at * <;> linarith
    · refine ⟨x 1 / 3, ⟨by linarith, by linarith⟩, ?_⟩
      unfold stdTriangleLoop
      split_ifs with ha hb <;> funext j <;> fin_cases j <;>
        dsimp at * <;> linarith

theorem injOn_stdTriangleLoop : InjOn stdTriangleLoop (Ico 0 1) := by
  intro s hs t ht hst
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  have h2 := congrFun hst 2
  simp only [stdTriangleLoop] at h0 h1 h2
  split_ifs at h0 h1 h2 <;>
    dsimp at h0 h1 h2 <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

theorem isPiecewiseAffineOn_stdTriangleLoop : IsPiecewiseAffineOn stdTriangleLoop (Icc 0 1) := by
  have h₁ : IsPiecewiseAffineOn stdTriangleLoop (Icc 0 (1 / 3)) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.lineMap (![1, 0, 0] : Fin 3 → ℝ) ![-2, 3, 0]) isHPolytope_Icc).congr ?_
    intro t ht
    rw [stdTriangleLoop, ite_eq_left ht.2, AffineMap.lineMap_apply_module]
    funext i; fin_cases i <;> dsimp <;> ring
  have h₂ : IsPiecewiseAffineOn stdTriangleLoop (Icc (1 / 3) (2 / 3)) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.lineMap (![0, 2, -1] : Fin 3 → ℝ) ![0, -1, 2]) isHPolytope_Icc).congr ?_
    intro t ht
    rw [stdTriangleLoop, AffineMap.lineMap_apply_module]
    split_ifs with ha hb <;> funext i <;> fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
  have h₃ : IsPiecewiseAffineOn stdTriangleLoop (Icc (2 / 3) 1) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.lineMap (![-2, 0, 3] : Fin 3 → ℝ) ![1, 0, 0]) isHPolytope_Icc).congr ?_
    intro t ht
    rw [stdTriangleLoop, AffineMap.lineMap_apply_module]
    split_ifs with ha hb <;> funext i <;> fin_cases i <;> dsimp <;> linarith [ht.1, ht.2]
  have h₁₂ := h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h₁₂
  have h := h₁₂.union_of_isClosed h₃ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h

theorem exists_piecewiseAffine_loop_of_isPLSphere_one {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPLSphere 1 J) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), Schoenflies.IsLoop γ ∧
      IsPiecewiseAffineOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = J := by
  obtain ⟨f, hf⟩ := hJ
  have hmap : MapsTo stdTriangleLoop (Icc 0 1) (stdSimplexBoundary 2) :=
    fun t ht => stdTriangleLoop_image.subset ⟨t, ht, rfl⟩
  refine ⟨f ∘ stdTriangleLoop, ⟨hf.isPiecewiseAffineOn.continuousOn.comp
    continuous_stdTriangleLoop.continuousOn hmap, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [stdTriangleLoop]
  · intro s hs t ht hst
    exact injOn_stdTriangleLoop hs ht
      (hf.bijOn.injOn (hmap ⟨hs.1, hs.2.le⟩) (hmap ⟨ht.1, ht.2.le⟩) hst)
  · have h := hf.isPiecewiseAffineOn.comp isPiecewiseAffineOn_stdTriangleLoop
    have hsub : Icc (0 : ℝ) 1 ⊆ stdTriangleLoop ⁻¹' stdSimplexBoundary (1 + 1) := hmap
    rwa [inter_eq_left.mpr hsub] at h
  · change (fun t : ℝ => f (stdTriangleLoop t)) '' Icc 0 1 = J
    rw [← image_image f stdTriangleLoop (Icc (0 : ℝ) 1), stdTriangleLoop_image, hf.image_eq]

theorem isPLBall_segment [FiniteDimensional ℝ E] {a b : E} (hab : a ≠ b) :
    IsPLBall 1 (segment ℝ a b) := by
  classical
  have hi : AffineIndependent ℝ ((↑) : ({a, b} : Finset E) → E) := by
    change AffineIndependent ℝ ((↑) : (({a, b} : Finset E) : Set E) → E)
    rw [Finset.coe_pair]
    have h := (affineIndependent_of_ne ℝ hab).range
    rw [Matrix.range_cons_cons_empty] at h
    exact h
  have h := isPLBall_convexHull_of_affineIndependent ({a, b} : Finset E) hi
    (n := 1) (by simp [hab])
  simpa only [Finset.coe_pair, convexHull_pair] using h

theorem isPLBall_Icc {a b : ℝ} (hab : a < b) : IsPLBall 1 (Icc a b) := by
  simpa only [segment_eq_Icc hab.le] using isPLBall_segment hab.ne

theorem exists_isPLHomeomorphOn_Icc_of_isPLBall_one [FiniteDimensional ℝ E] {A : Set E}
    (hA : IsPLBall 1 A) : ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) A := by
  obtain ⟨f, hf⟩ := isPLBall_Icc (by norm_num : (0 : ℝ) < 1)
  obtain ⟨g, hg⟩ := hA
  exact ⟨_, hf.symm.trans hg⟩

theorem isPLBall_image_Icc_of_isPiecewiseAffineOn [FiniteDimensional ℝ E] {γ : ℝ → E}
    {a b : ℝ} (hab : a < b) (hγ : IsPiecewiseAffineOn γ (Icc a b)) (hi : InjOn γ (Icc a b)) :
    IsPLBall 1 (γ '' Icc a b) := by
  obtain ⟨K, hKfin, hK⟩ := (isHPolytope_Icc (a := a) (b := b)).isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  obtain ⟨L, -, hL, hf⟩ := exists_isPLHomeomorphOn_image K (hK.symm ▸ hγ) (hK.symm ▸ hi)
  rw [hK] at hL hf
  rw [← hL]
  exact (isPLBall_Icc hab).of_isPLHomeomorphOn hf

theorem isPiecewiseAffineOn_subarc {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPiecewiseAffineOn γ (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IsPiecewiseAffineOn (Schoenflies.subarc γ a b) (Icc 0 1) := by
  have hA : IsPiecewiseAffineOn (Schoenflies.reparam a b) (Icc 0 1) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.lineMap a b)
      isHPolytope_Icc).congr fun t _ => ?_
    simp only [Schoenflies.reparam, AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  have hsub : Icc (0 : ℝ) 1 ⊆ Schoenflies.reparam a b ⁻¹' Icc 0 1 :=
    fun t ht => Schoenflies.uIcc_subset_I ha hb (Schoenflies.mapsTo_reparam ht)
  have h := hγ.comp hA
  rw [inter_eq_left.mpr hsub] at h
  exact h

theorem isPiecewiseAffineOn_concatenate {γ η : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPiecewiseAffineOn γ (Icc 0 1)) (hη : IsPiecewiseAffineOn η (Icc 0 1))
    (hmid : γ 1 = η 0) : IsPiecewiseAffineOn (Schoenflies.concatenate γ η) (Icc 0 1) := by
  have h₁ : IsPiecewiseAffineOn (Schoenflies.concatenate γ η) (Icc 0 (1 / 2)) := by
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 0 2
    have hA : ∀ t, A t = 2 * t := by
      intro t
      simp [A, AffineMap.lineMap_apply_module, mul_comm]
    have hsub : Icc (0 : ℝ) (1 / 2) ⊆ A ⁻¹' Icc 0 1 := by
      intro t ht
      rw [mem_preimage, hA]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hγ.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope A
      (isHPolytope_Icc (a := 0) (b := 1 / 2)))
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun t ht => ?_
    rw [Function.comp_apply, hA, Schoenflies.concatenate_of_le ht.2]
  have h₂ : IsPiecewiseAffineOn (Schoenflies.concatenate γ η) (Icc (1 / 2) 1) := by
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-1) 1
    have hA : ∀ t, A t = 2 * t - 1 := by
      intro t
      simp only [A, AffineMap.lineMap_apply_module, smul_eq_mul]
      ring
    have hsub : Icc (1 / 2 : ℝ) 1 ⊆ A ⁻¹' Icc 0 1 := by
      intro t ht
      rw [mem_preimage, hA]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := hη.comp (isPiecewiseAffineOn_of_affine_of_isHPolytope A
      (isHPolytope_Icc (a := 1 / 2) (b := 1)))
    rw [inter_eq_left.mpr hsub] at h
    refine h.congr fun t ht => ?_
    rw [Function.comp_apply, hA, Schoenflies.concatenate_upperHalf hmid ht]
  have h := h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h

theorem isPLBall_outside_subarcs {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Schoenflies.IsLoop γ) (hPL : IsPiecewiseAffineOn γ (Icc 0 1))
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (ht1 : t < 1) (hst : s < t) :
    IsPLBall 1 (γ '' Icc 0 s ∪ γ '' Icc t 1) := by
  have ht0 : 0 < t := lt_of_le_of_lt hs.1 hst
  have hs1 : s ≠ 1 := (hst.trans ht1).ne
  have hback : IsPLBall 1 (γ '' Icc t 1) :=
    isPLBall_image_Icc_of_isPiecewiseAffineOn ht1
      (hPL.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (Icc_subset_Icc ht.1 le_rfl))
      (hγ.injective_on_back ht ht0)
  rcases hs.1.eq_or_lt with hs0 | hs0
  · have hfront : γ '' Icc 0 s = {γ 1} := by
      rw [← hs0, Icc_self, image_singleton, hγ.closes]
    have hone : γ 1 ∈ γ '' Icc t 1 := ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
    simpa only [hfront, singleton_union, insert_eq_of_mem hone] using hback
  · let f := Schoenflies.subarc γ t 1
    let g := Schoenflies.subarc γ 0 s
    have hf : InjOn f (Icc 0 1) := by
      apply Schoenflies.injOn_subarc _ ht1.ne
      simpa only [uIcc_of_le ht.2] using hγ.injective_on_back ht ht0
    have hg : InjOn g (Icc 0 1) := by
      apply Schoenflies.injOn_subarc _ hs0.ne
      simpa only [uIcc_of_le hs.1] using hγ.injective_on_front hs hs1
    have hmid : f 1 = g 0 := by simpa [f, g] using hγ.closes.symm
    have hfimage : f '' Icc 0 1 = γ '' Icc t 1 := by
      simpa only [f, uIcc_of_le ht.2] using Schoenflies.subarc_image (f := γ) (a := t) (b := 1)
    have hgimage : g '' Icc 0 1 = γ '' Icc 0 s := by
      simpa only [g, uIcc_of_le hs.1] using Schoenflies.subarc_image (f := γ) (a := 0) (b := s)
    have hmeet : ∀ z ∈ f '' Icc 0 1, z ∈ g '' Icc 0 1 → z = f 1 := by
      rw [hfimage, hgimage]
      intro z hz hz'
      simpa [f] using hγ.back_meet_front hs ht hs1 hst hz hz'
    have h := isPLBall_image_Icc_of_isPiecewiseAffineOn (by norm_num : (0 : ℝ) < 1)
      (isPiecewiseAffineOn_concatenate (isPiecewiseAffineOn_subarc hPL ht ⟨zero_le_one, le_rfl⟩)
        (isPiecewiseAffineOn_subarc hPL ⟨le_rfl, zero_le_one⟩ hs) hmid)
      (Schoenflies.injOn_concatenate hf hg hmid hmeet)
    rw [Schoenflies.image_concatenate hmid, hfimage, hgimage, union_comm] at h
    exact h

theorem exists_isPLHomeomorphOn_Icc_of_isArcBetween {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hPL : IsPLBall 1 A) {p q : EuclideanSpace ℝ (Fin 2)}
    (hA : Schoenflies.IsArcBetween A p q) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), IsPLHomeomorphOn γ (Icc 0 1) A ∧ γ 0 = p ∧ γ 1 = q := by
  have hpq : p ≠ q := by
    intro hpq
    obtain ⟨f, -, hi, -, hf0, hf1⟩ := hA
    exact zero_ne_one (hi Schoenflies.zero_mem_I Schoenflies.one_mem_I
      (hf0.trans (hpq.trans hf1.symm)))
  obtain ⟨γ, hγ⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hPL
  obtain ⟨s, hs, hγs⟩ := hγ.bijOn.surjOn hA.left_mem
  obtain ⟨t, ht, hγt⟩ := hγ.bijOn.surjOn hA.right_mem
  have hst : s ≠ t := fun h => hpq (hγs.symm.trans ((congrArg γ h).trans hγt))
  have hsubarc := Schoenflies.isArcBetween_subarc_of_injOn_I
    hγ.isPiecewiseAffineOn.continuousOn hγ.bijOn.injOn hs ht hst
  rw [hγs, hγt] at hsubarc
  have hsub : uIcc s t ⊆ Icc 0 1 := Schoenflies.uIcc_subset_I hs ht
  have himage : γ '' uIcc s t = A :=
    hA.eq_of_subset hsubarc ((image_mono hsub).trans hγ.image_eq.subset)
  have hcover : Icc (0 : ℝ) 1 ⊆ uIcc s t := by
    intro u hu
    obtain ⟨v, hv, hγv⟩ := himage.symm.subset (hγ.bijOn.mapsTo hu)
    exact (hγ.bijOn.injOn (hsub hv) hu hγv) ▸ hv
  have h0 := hcover (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have h1 := hcover (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  rcases hst.lt_or_gt with hst | hts
  · rw [uIcc_of_le hst.le] at h0 h1
    have hs0 : s = 0 := le_antisymm h0.1 hs.1
    have ht1 : t = 1 := le_antisymm ht.2 h1.2
    exact ⟨γ, hγ, hs0 ▸ hγs, ht1 ▸ hγt⟩
  · rw [uIcc_of_ge hts.le] at h0 h1
    have ht0 : t = 0 := le_antisymm h0.1 ht.1
    have hs1 : s = 1 := le_antisymm hs.2 h1.2
    have hrevPL := isPiecewiseAffineOn_subarc hγ.isPiecewiseAffineOn
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    have hrevInj : InjOn (Schoenflies.subarc γ 1 0) (Icc 0 1) :=
      Schoenflies.injOn_subarc (by simpa using hγ.bijOn.injOn) one_ne_zero
    have hrevImage : Schoenflies.subarc γ 1 0 '' Icc 0 1 = A := by
      rw [Schoenflies.subarc_image, uIcc_of_ge zero_le_one, hγ.image_eq]
    refine ⟨Schoenflies.subarc γ 1 0,
      isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
        hrevPL (hrevImage ▸ hrevInj.bijOn_image), ?_, ?_⟩
    · simpa using hs1 ▸ hγs
    · simpa using ht0 ▸ hγt

theorem exists_isPLHomeomorphOn_of_isArcBetween {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsPLBall 1 A) (hB : IsPLBall 1 B) {p q r s : EuclideanSpace ℝ (Fin 2)}
    (hApq : Schoenflies.IsArcBetween A p q) (hBrs : Schoenflies.IsArcBetween B r s) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn f A B ∧ f p = r ∧ f q = s := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hA hApq
  obtain ⟨η, hη, hη0, hη1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hB hBrs
  refine ⟨_, hγ.symm.trans hη, ?_, ?_⟩
  · change η (Function.invFunOn γ (Icc 0 1) p) = r
    rw [← hγ0, hγ.bijOn.invOn_invFunOn.1 (by norm_num), hη0]
  · change η (Function.invFunOn γ (Icc 0 1) q) = s
    rw [← hγ1, hγ.bijOn.invOn_invFunOn.1 (by norm_num), hη1]

theorem exists_isCutPair_isPLBall_of_isPLSphere_one {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : IsPLSphere 1 J) {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ J) (hq : q ∈ J)
    (hpq : p ≠ q) :
    ∃ A B, Schoenflies.IsCutPair J p q A B ∧ IsPLBall 1 A ∧ IsPLBall 1 B := by
  obtain ⟨γ, hγ, hPL, hγJ⟩ := exists_piecewiseAffine_loop_of_isPLSphere_one hJ
  rw [← hγJ] at hp hq ⊢
  obtain ⟨s, hs, hs1, rfl⟩ := hγ.parameter_before_finish hp
  obtain ⟨t, ht, ht1, rfl⟩ := hγ.parameter_before_finish hq
  have hstne : s ≠ t := fun h => hpq (congrArg γ h)
  have hsplit : ∀ {s t : ℝ}, s ∈ Icc 0 1 → t ∈ Icc 0 1 → t < 1 → s < t →
      ∃ A B, Schoenflies.IsCutPair (γ '' Icc 0 1) (γ s) (γ t) A B ∧
        IsPLBall 1 A ∧ IsPLBall 1 B := by
    intro a b ha hb hb1 hab
    refine ⟨γ '' Icc a b, γ '' Icc 0 a ∪ γ '' Icc b 1, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact hγ.middle_IsArcBetween ha hb hb1.ne hab
    · exact (hγ.outside_IsArcBetween ha hb (hab.trans hb1).ne hb1.ne hab).reverse
    · exact Schoenflies.IsLoop.pieces_cover ha hb
    · exact hγ.pieces_meet_at_ends ha hb (hab.trans hb1).ne hb1.ne hab
    · exact isPLBall_image_Icc_of_isPiecewiseAffineOn hab
        (hPL.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (Icc_subset_Icc ha.1 hb.2))
        (hγ.injective_on_middle ha hb hb1.ne)
    · exact isPLBall_outside_subarcs hγ hPL ha hb hb1 hab
  rcases hstne.lt_or_gt with hst | hts
  · exact hsplit hs ht (lt_of_le_of_ne ht.2 ht1) hst
  · obtain ⟨A, B, hcut, hA, hB⟩ := hsplit ht hs (lt_of_le_of_ne hs.2 hs1) hts
    refine ⟨A, B, ⟨hcut.fst.reverse, hcut.snd.reverse, hcut.union_eq, ?_⟩, hA, hB⟩
    rw [hcut.inter_eq, pair_comm]

theorem exists_isCutPair_of_isArcBetween_subset_isPLSphere
    {J A : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    {p q : EuclideanSpace ℝ (Fin 2)} (hA : Schoenflies.IsArcBetween A p q) (hAJ : A ⊆ J) :
    ∃ B, Schoenflies.IsCutPair J p q A B ∧ IsPLBall 1 A ∧ IsPLBall 1 B := by
  have hpq : p ≠ q := by
    intro hpq
    obtain ⟨f, -, hi, -, hf0, hf1⟩ := hA
    exact zero_ne_one (hi Schoenflies.zero_mem_I Schoenflies.one_mem_I
      (hf0.trans (hpq.trans hf1.symm)))
  obtain ⟨B, C, hcut, hB, hC⟩ := exists_isCutPair_isPLBall_of_isPLSphere_one hJ
    (hAJ hA.left_mem) (hAJ hA.right_mem) hpq
  rcases DifferentialGeometry.Topology.PlanarJordan.eq_or_eq_of_isArcBetween_subset_isCutPair
    hcut hA hAJ with hABeq | hACeq
  · exact ⟨C, hABeq.symm ▸ hcut, hABeq.symm ▸ hB, hC⟩
  · exact ⟨B, hACeq.symm ▸ hcut.symm, hACeq.symm ▸ hC, hB⟩

open Classical in
theorem exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one
    {J J' A A' : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J) (hJ' : IsPLSphere 1 J')
    {p q : EuclideanSpace ℝ (Fin 2)} (hA : Schoenflies.IsArcBetween A p q) (hAJ : A ⊆ J)
    {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hg : IsPLHomeomorphOn g A A') (hA'J' : A' ⊆ J') :
    ∃ G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn G J J' ∧ EqOn G g A := by
  obtain ⟨B, hcut, hAball, hBball⟩ :=
    exists_isCutPair_of_isArcBetween_subset_isPLSphere hJ hA hAJ
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hAball hA
  have hγg := hγ.trans hg
  have hA' : Schoenflies.IsArcBetween A' (g p) (g q) :=
    ⟨g ∘ γ, hγg.isPiecewiseAffineOn.continuousOn, hγg.bijOn.injOn, hγg.image_eq,
      congrArg g hγ0, congrArg g hγ1⟩
  obtain ⟨B', hcut', -, hB'ball⟩ :=
    exists_isCutPair_of_isArcBetween_subset_isPLSphere hJ' hA' hA'J'
  obtain ⟨f, hf, hfp, hfq⟩ :=
    exists_isPLHomeomorphOn_of_isArcBetween hBball hB'ball hcut.snd hcut'.snd
  have hgf : EqOn g f (A ∩ B) := by
    rw [hcut.inter_eq]
    rintro x (rfl | rfl)
    · exact hfp.symm
    · exact hfq.symm
  have hmeet : g '' (A ∩ B) = A' ∩ B' := by
    rw [hcut.inter_eq, hcut'.inter_eq, image_pair]
  have h := hg.piecewise hf hAball.isPolyhedron hBball.isPolyhedron hgf hmeet
  rw [hcut.union_eq, hcut'.union_eq] at h
  exact ⟨_, h, A.piecewise_eqOn g f⟩

open Classical in
theorem exists_isPLBall_pair_with_segment_inter_and_finite_frontier_inter :
    ∃ K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)),
      K.faces.Finite ∧ L.faces.Finite ∧ IsPLBall 2 K.space ∧ IsPLBall 2 L.space ∧
        IsPLBall 2 (K.space ∪ L.space) ∧
        ∃ p q : EuclideanSpace ℝ (Fin 2), p ≠ q ∧ K.space ∩ L.space = segment ℝ p q ∧
          segment ℝ p q ⊆ (boundaryComplex 2 K).space ∧
          segment ℝ p q ⊆ (boundaryComplex 2 L).space ∧
          (frontier (K.space ∪ L.space) ∩ (K.space ∩ L.space)).Finite := by
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (E := EuclideanSpace ℝ (Fin 2)) (n := 1) (by simp) 0 (U := univ) Filter.univ_mem
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hecard : (T.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
  obtain ⟨b, c, hbc, he⟩ := Finset.card_eq_two.mp hecard
  have hb : b ∈ T.erase a := by rw [he]; simp
  have hc : c ∈ T.erase a := by rw [he]; simp
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hca : c ≠ a := (Finset.mem_erase.mp hc).1
  have hbT : b ∈ T := Finset.mem_of_mem_erase hb
  have hcT : c ∈ T := Finset.mem_of_mem_erase hc
  have hTeq : T = {a, b, c} := by rw [← Finset.insert_erase ha, he]
  have hTb : T.erase b = {a, c} := by
    rw [hTeq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hTc : T.erase c = {a, b} := by
    rw [hTeq]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    aesop
  let p := (T.erase a).centroid ℝ id
  have hp : p ∈ openSimplex (T.erase a) := centroid_mem_openSimplex ⟨b, hb⟩
  have hpb : p ∉ T.erase b := notMem_erase_of_mem_openSimplex_erase hT hp hb
  have hpc : p ∉ T.erase c := notMem_erase_of_mem_openSimplex_erase hT hp hc
  have hpa : p ≠ a := fun h => hpb (h.symm ▸ Finset.mem_erase.mpr ⟨hba.symm, ha⟩)
  have hB : AffineIndependent ℝ
      ((↑) : (insert p (T.erase b) : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_insert_erase_far hT hp hb
  have hC : AffineIndependent ℝ
      ((↑) : (insert p (T.erase c) : Finset _) → EuclideanSpace ℝ (Fin 2)) :=
    affineIndependent_insert_erase_far hT hp hc
  have hBcard : (insert p (T.erase b)).card = 3 := by
    rw [Finset.card_insert_of_notMem hpb, Finset.card_erase_of_mem hbT, hcard]
  have hCcard : (insert p (T.erase c)).card = 3 := by
    rw [Finset.card_insert_of_notMem hpc, Finset.card_erase_of_mem hcT, hcard]
  let K := simplexComplex (insert p (T.erase b)) hB
  let L := simplexComplex (insert p (T.erase c)) hC
  have hK : K.space = convexHull ℝ ((insert p (T.erase b) : Finset _) : Set (EuclideanSpace ℝ (Fin
      2))) :=
    simplexComplex_space _ hB (Finset.insert_nonempty _ _)
  have hL : L.space = convexHull ℝ ((insert p (T.erase c) : Finset _) : Set (EuclideanSpace ℝ (Fin
      2))) :=
    simplexComplex_space _ hC (Finset.insert_nonempty _ _)
  have hKball : IsPLBall 2 K.space := by
    rw [hK]
    exact isPLBall_convexHull_of_affineIndependent _ hB hBcard
  have hLball : IsPLBall 2 L.space := by
    rw [hL]
    exact isPLBall_convexHull_of_affineIndependent _ hC hCcard
  have hpT : p ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_convexHull_of_mem_openSimplex_erase hp
  have hsub : ∀ v, convexHull ℝ ((insert p (T.erase v) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))
      ⊆
      convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro v
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hpT
    · exact subset_convexHull ℝ _ (Finset.mem_of_mem_erase hx)
  have hunion : K.space ∪ L.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hK, hL]
    refine Subset.antisymm (union_subset (hsub b) (hsub c)) fun x hx => ?_
    obtain ⟨v, hv, hxv⟩ := exists_mem_convexHull_insert_erase_far hT ha hp hx
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl hxv
    · exact Or.inr hxv
  have hcone := isConeBase_far hT ha hp (by omega)
  have hface : ∀ v ∈ T.erase a,
      T.erase v ∈ (starComplex (simplexBoundary T hT) a).faces := by
    intro v hv
    have hvT := Finset.mem_of_mem_erase hv
    have hav : a ∈ T.erase v := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1.symm, ha⟩
    have hf : T.erase v ∈ (simplexBoundary T hT).faces :=
      ⟨Finset.erase_subset _ _, ⟨a, hav⟩, fun h => Finset.notMem_erase v T (h.symm ▸ hvT)⟩
    exact ⟨hf, by rwa [Finset.insert_eq_of_mem hav]⟩
  have hBface : insert p (T.erase b) ∈ (coneComplex hcone).faces :=
    Or.inr (Or.inr ⟨T.erase b, hface b hb, rfl⟩)
  have hCface : insert p (T.erase c) ∈ (coneComplex hcone).faces :=
    Or.inr (Or.inr ⟨T.erase c, hface c hc, rfl⟩)
  have hmeet : (insert p (T.erase b)) ∩ (insert p (T.erase c)) = {p, a} := by
    rw [hTb, hTc]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    aesop
  have hinter : K.space ∩ L.space = segment ℝ p a := by
    rw [hK, hL, (coneComplex hcone).convexHull_inter_convexHull hBface hCface,
      ← Finset.coe_inter, hmeet, Finset.coe_pair, convexHull_pair]
  have hedge : ∀ (S : Finset (EuclideanSpace ℝ (Fin 2)))
      (hS : AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin 2))), S.card = 3 →
      {p, a} ⊆ S → segment ℝ p a ⊆ (boundaryComplex 2 (simplexComplex S hS)).space := by
    intro S hS hScard hpaS
    rw [boundaryComplex_simplexComplex (n := 1) hS hScard, ← convexHull_pair]
    have hne : ({p, a} : Finset _) ≠ S := by
      intro h
      have hsize : ({p, a} : Finset _).card = 2 := by simp [hpa]
      rw [h, hScard] at hsize
      omega
    simpa only [Finset.coe_pair] using (simplexBoundary S hS).convexHull_subset_space
      ⟨hpaS, Finset.insert_nonempty _ _, hne⟩
  refine ⟨K, L, simplexComplex_faces_finite _ hB, simplexComplex_faces_finite _ hC,
    hKball, hLball, ?_, p, a, hpa, hinter, ?_, ?_, ?_⟩
  · rw [hunion]
    exact isPLBall_convexHull_of_affineIndependent _ hT hcard
  · exact hedge _ hB hBcard (by rw [hTb]; exact Finset.insert_subset_insert _ (by simp))
  · exact hedge _ hC hCcard (by rw [hTc]; exact Finset.insert_subset_insert _ (by simp))
  · rw [hunion, hinter]
    apply (Set.toFinite ({p, a} : Set (EuclideanSpace ℝ (Fin 2)))).subset
    rintro x ⟨hxF, hxseg⟩
    by_contra hxends
    have hxp : p ≠ x := fun heq => hxends (Or.inl heq.symm)
    have hxa : a ≠ x := fun heq => hxends (Or.inr heq.symm)
    apply hxF.2
    rw [interior_convexHull_eq_openSimplex hT (by simpa using hcard)]
    exact openSegment_subset_openSimplex_of_mem_openSimplex_erase hT ha (by
        convert hp using 1
        congr 1
        ext v
        simp)
      (mem_openSegment_of_ne_left_right hxp hxa hxseg)

end DifferentialGeometry.Topology.PiecewiseLinear
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.stdTriangleLoop
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.continuous_stdTriangleLoop
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.stdTriangleLoop_image
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.injOn_stdTriangleLoop
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPiecewiseAffineOn_stdTriangleLoop
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_piecewiseAffine_loop_of_isPLSphere_one
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_segment
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_Icc
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_Icc_of_isPLBall_one
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_image_Icc_of_isPiecewiseAffineOn
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPiecewiseAffineOn_subarc
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPiecewiseAffineOn_concatenate
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.isPLBall_outside_subarcs
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_Icc_of_isArcBetween
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_of_isArcBetween
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isCutPair_isPLBall_of_isPLSphere_one
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isCutPair_of_isArcBetween_subset_isPLSphere
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one
#print axioms DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLBall_pair_with_segment_inter_and_finite_frontier_inter
