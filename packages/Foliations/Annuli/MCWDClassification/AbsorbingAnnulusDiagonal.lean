module
public import MCWDClassification.ThinSystemExactAnnuli
public import MCWDClassification.AbsorbingDiagonalSelection

@[expose] public section
open Set Function Filter
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification

/-- The monotone diagonal choice in the proof of Theorem 1.9 (update5,
lines 993–1003), retaining the actual closed annuli and a modulus bound.
The hypotheses are data for each fixed exhaustion stage, already supplied
by the annulus construction; the conclusion concerns one absorbing sequence. -/
theorem diagonal_absorbing_closed_annuli
    (F : HyperbolicSystem)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (K : ℕ → Set (F.U 0)) (hKm : Monotone K)
    (hex : ∀ Q : Set (F.U 0), IsCompact Q → ∃ k, Q ⊆ K k)
    (B : ∀ (_k : ℕ) n, TopologicalSpace.Opens (F.U (n)))
    (hbands : ∀ k, ∀ᶠ n in atTop,
      IsCompact ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) ∧
      (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
        (((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) ≃ₜ
          {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
      interior ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) = B k n ∧
      (D (n)).saturation ((fun x => F.orbit x (n)) '' K k) =
        closure (B k n : Set (F.U (n))) ∧
      MapsTo (F.map (n))
        ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k))
        ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K k)) ∧
      ∀ x ∈ (D (n)).saturation ((fun x => F.orbit x (n)) '' K k),
        deriv (surfaceMapInCharts (F.map (n)) x) (chartAt ℂ x x) ≠ 0)
    (hmod : ∀ k, Tendsto (fun n => conformalAnnulusModulus (B k n)) atTop (𝓝 ⊤)) :
    ∃ (A : ∀ n, Set (F.U (n))) (V : ∀ n, TopologicalSpace.Opens (F.U (n))),
      (∀ᶠ n in atTop,
        IsCompact (A n) ∧
        (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
          ((A n) ≃ₜ {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
        interior (A n) = V n ∧ A n = closure (V n : Set (F.U (n))) ∧
        MapsTo (F.map (n)) (A n) (A (n + 1)) ∧
        ∀ x ∈ A n,
          deriv (surfaceMapInCharts (F.map (n)) x) (chartAt ℂ x x) ≠ 0) ∧
      Tendsto (fun n => conformalAnnulusModulus (V n)) atTop (𝓝 ⊤) ∧
      (∀ Q : Set (F.U 0), IsCompact Q →
        ∀ᶠ n in atTop, MapsTo (fun x => F.orbit x (n)) Q (A n)) ∧
      ∀ n x, x ∈ A n → (D (n)).leaf x ⊆ A n := by
  classical
  have ht : ∀ k, ∃ t, ∀ n ≥ t,
      (IsCompact ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) ∧
      (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
        (((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) ≃ₜ
          {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
      interior ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k)) = B k n ∧
      (D (n)).saturation ((fun x => F.orbit x (n)) '' K k) =
        closure (B k n : Set (F.U (n))) ∧
      MapsTo (F.map (n))
        ((D (n)).saturation ((fun x => F.orbit x (n)) '' K k))
        ((D (n + 1)).saturation ((fun x => F.orbit x (n + 1)) '' K k)) ∧
      ∀ x ∈ (D (n)).saturation ((fun x => F.orbit x (n)) '' K k),
        deriv (surfaceMapInCharts (F.map (n)) x) (chartAt ℂ x x) ≠ 0) ∧
      (k : ℝ≥0∞) < conformalAnnulusModulus (B k n) := by
    intro k
    exact eventually_atTop.mp ((hbands k).and
      ((ENNReal.tendsto_nhds_top_iff_nat.mp (hmod k)) k))
  choose t ht using ht
  obtain ⟨j, hjm, hjlim, hjvalid⟩ := exists_monotone_admissible_stage t
  let A : ∀ n, Set (F.U (n)) := fun n =>
    (D (n)).saturation ((fun x => F.orbit x (n)) '' K (j n))
  let V : ∀ n, TopologicalSpace.Opens (F.U (n)) := fun n => B (j n) n
  have hadmiss : ∀ᶠ n in atTop, t (j n) ≤ n := by
    filter_upwards [eventually_ge_atTop (t 0)] with n hn
    exact hjvalid n hn
  refine ⟨A, V, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hadmiss] with n hn
    obtain ⟨hc, hclosed, hi, hcl, hmap, hreg⟩ := (ht (j n) n hn).1
    refine ⟨hc, hclosed, hi, hcl, ?_, hreg⟩
    intro x hx
    obtain ⟨a, ⟨b, hb, rfl⟩, hy⟩ := hmap hx
    exact ⟨F.orbit b (n + 1),
      mem_image_of_mem (fun a => F.orbit a (n + 1))
        (hKm (hjm (Nat.le_succ n)) hb), hy⟩
  · apply ENNReal.tendsto_nhds_top_iff_nat.mpr
    intro k
    filter_upwards [hadmiss, hjlim.eventually (eventually_ge_atTop k)] with n hn hkn
    exact (show (k : ℝ≥0∞) ≤ (j n : ℝ≥0∞) by exact_mod_cast hkn).trans_lt
      (ht (j n) n hn).2
  · exact diagonal_eventually_mapsTo K hKm hex (fun n x => F.orbit x (n))
      (fun n k => (D (n)).saturation ((fun x => F.orbit x (n)) '' K k))
      t j hjlim hadmiss (fun k n _ x hx =>
        (D (n)).subset_saturation _ (mem_image_of_mem (fun a => F.orbit a (n)) hx))
  · intro n x hx y hy
    obtain ⟨a, ha, hax⟩ := hx
    exact ⟨a, ha, (D (n)).leaf_eq a x hax ▸ hy⟩

end MCWDClassification
