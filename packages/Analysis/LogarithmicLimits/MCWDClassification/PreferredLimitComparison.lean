module
public import MCWDClassification.PreferredBasePointComparison
public import MCWDClassification.DiscAutomorphismActionCompactness

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A convergent sequence of disc automorphisms carries a finite-map
intertwining relation to its pointwise limit, by joint continuity of evaluation. -/
theorem discAut_limit_intertwines_pointwise
    (e : ℕ → DiscAut) (E A : DiscAut) (he : Tendsto e atTop (𝓝 E))
    (g h : ℕ → unitDisc → unitDisc) (G H : unitDisc → unitDisc)
    (hg : ∀ a, Tendsto (fun n => g n a) atTop (𝓝 (G a)))
    (hh : ∀ a, Tendsto (fun n => h n a) atTop (𝓝 (H a)))
    (hi : ∀ n a, (e n).val (g n a) = h n (A.val a)) :
    ∀ a, E.val (G a) = H (A.val a) := by
  intro a
  have ht : Tendsto (fun n => (e n).val (g n a)) atTop (𝓝 (E.val (G a))) :=
    continuous_discAut_apply.continuousAt.tendsto.comp (he.prodMk_nhds (hg a))
  exact tendsto_nhds_unique
    (ht.congr' (Eventually.of_forall (fun n => hi n a))) (hh (A.val a))

/-- The covering comparison at different base points has an automorphism
subsequence limit, and this limit intertwines the initial limit maps.
The convergence assumptions are precisely the preceding limit-map results. -/
theorem PreferredDiscLift.exists_initial_limit_comparison
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w)
    (G H : unitDisc → unitDisc)
    (hG : ∀ a, Tendsto (fun n => liftedDiscIterate P.map 0 n a) atTop (𝓝 (G a)))
    (hH : ∀ a, Tendsto (fun n => liftedDiscIterate Q.map 0 n a) atTop (𝓝 (H a))) :
    ∃ (e : ℕ → DiscAut) (E : DiscAut) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (e ∘ k) atTop (𝓝 E) ∧
      (∀ n, (Q.cover n).projection ∘ (e n).val = (P.cover n).projection) ∧
      ∀ a, E.val (G a) = H ((e 0).val a) := by
  obtain ⟨b, e, hb, he, hi⟩ := P.exists_comparison_of_base_points Q
  have he0 : Tendsto (fun n => (e n).val discZero) atTop (𝓝 (H b)) :=
    (hH b).congr' (Eventually.of_forall (fun n => (he n).1.symm))
  obtain ⟨E, k, hk, hke⟩ := discAut_tendsto_subseq_of_moving_point_images
    e (fun _ => discZero) discZero (H b) tendsto_const_nhds he0
  refine ⟨e, E, k, hk, hke, (fun n => (he n).2.1), ?_⟩
  apply discAut_limit_intertwines_pointwise (e ∘ k) E (e 0) hke
    (fun n => liftedDiscIterate P.map 0 (k n))
    (fun n => liftedDiscIterate Q.map 0 (k n)) G H
    (fun a => (hG a).comp hk.tendsto_atTop)
    (fun a => (hH a).comp hk.tendsto_atTop)
  intro n a
  simpa only [Nat.zero_add, comp_apply] using hi 0 (k n) a

/-- One subsequential limit of the covering changes compares the limit maps
at every starting time. Subtracting the starting time from the subsequence
indices retains convergence and gives the same terminal covering change. -/
theorem PreferredDiscLift.exists_limit_sequence_comparison
    {F : HyperbolicSystem} {z w : F.U 0}
    (P : PreferredDiscLift F z) (Q : PreferredDiscLift F w)
    (G H : ℕ → unitDisc → unitDisc)
    (hG : ∀ k a, Tendsto (fun n => liftedDiscIterate P.map k n a) atTop (𝓝 (G k a)))
    (hH : ∀ k a, Tendsto (fun n => liftedDiscIterate Q.map k n a) atTop (𝓝 (H k a))) :
    ∃ (e : ℕ → DiscAut) (E : DiscAut) (s : ℕ → ℕ),
      StrictMono s ∧ Tendsto (e ∘ s) atTop (𝓝 E) ∧
      (∀ n, (Q.cover n).projection ∘ (e n).val = (P.cover n).projection) ∧
      ∀ k a, E.val (G k a) = H k ((e k).val a) := by
  obtain ⟨b, e, hb, he, hi⟩ := P.exists_comparison_of_base_points Q
  have he0 : Tendsto (fun n => (e n).val discZero) atTop (𝓝 (H 0 b)) :=
    (hH 0 b).congr' (Eventually.of_forall (fun n => (he n).1.symm))
  obtain ⟨E, s, hs, hse⟩ := discAut_tendsto_subseq_of_moving_point_images
    e (fun _ => discZero) discZero (H 0 b) tendsto_const_nhds he0
  refine ⟨e, E, s, hs, hse, (fun n => (he n).2.1), ?_⟩
  intro k a
  have hidx : Tendsto (fun n => s n - k) atTop atTop :=
    (tendsto_sub_atTop_nat k).comp hs.tendsto_atTop
  have hg := (hG k a).comp hidx
  have hh := (hH k ((e k).val a)).comp hidx
  have hl : Tendsto (fun n => (e (s n)).val
      (liftedDiscIterate P.map k (s n - k) a)) atTop (𝓝 (E.val (G k a))) :=
    continuous_discAut_apply.continuousAt.tendsto.comp (hse.prodMk_nhds hg)
  have hrel : ∀ᶠ n in atTop,
      (e (s n)).val (liftedDiscIterate P.map k (s n - k) a) =
        liftedDiscIterate Q.map k (s n - k) ((e k).val a) := by
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
    have h := hi k (s n - k) a
    rwa [Nat.add_sub_of_le hn] at h
  exact tendsto_nhds_unique (hl.congr' hrel) hh
end MCWDClassification
