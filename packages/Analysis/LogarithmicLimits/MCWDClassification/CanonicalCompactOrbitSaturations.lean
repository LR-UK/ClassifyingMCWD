module
public import MCWDClassification.ThinSystemCompactOrbitSaturations
public import MCWDClassification.FoliationChoiceIndependence
public import MCWDClassification.ContractingLeafComparison

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The full leaf union over each compact orbit image is eventually
compact for any admissible chosen contracting foliation. -/
theorem eventually_compact_admissible_orbit_saturation
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (J : ℕ → unitDisc → unitDisc) (B : ClosedSubgroup DiscAut)
    (ψ : unitDisc → ℂ) (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hJ : ∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (J n) atTop)
    (hB : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (B : Set DiscAut))
    (hψi : Injective ψ)
    (hψt : ∀ γ : B, ∃ t : ℝ, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hψf : ∀ t : ℝ, ∃ γ : B, ∀ a, ψ (γ.val.val a) = ψ a + (t : ℂ))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (ψ (J n b)).im) a)
    (K : Set (F.U 0)) (hK : IsCompact K) :
    ∀ᶠ n in atTop,
      IsCompact ((D n).saturation ((fun x => F.orbit x n) '' K)) := by
  obtain ⟨G, A, φ, C, _, hG, hA, _, hφi, hφt, hφf, hC, _, _, _, hcompact⟩ :=
    P.exists_eventually_compact_orbit_saturations hF hthin
  obtain ⟨e, E, he, hmaps, hgroups⟩ :=
    P.exists_limit_maps_and_groups_comparison P G J
      (fun k a => (hG k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ a))
      (fun k a => (hJ k).tendstoLocallyUniformlyOn.tendsto_at (mem_univ a)) A B hA hB
  have hleaves (n : ℕ) (x : F.U n) : (C n).leaf x = (D n).leaf x := by
    obtain ⟨a, rfl⟩ := (P.cover n).surjective x
    have hp (v : unitDisc) : (P.cover n).projection ((e n).val v) =
        (P.cover n).projection v := congrFun (he n) v
    have himage := projected_contracting_leaves_eq_of_limit_comparison
      (P.cover n).projection (P.cover n).projection (e n) E hp
      (G n) (J n) (hmaps n) A B hgroups φ ψ hφi hψi hφt hφf hψt hψf a
    rw [hC n a, ← hp a, hD n ((e n).val a)]
    exact himage
  filter_upwards [hcompact K hK] with n hn
  have heq : (C n).saturation ((fun x => F.orbit x n) '' K) =
      (D n).saturation ((fun x => F.orbit x n) '' K) := by
    ext y
    change (∃ x ∈ (fun x => F.orbit x n) '' K, y ∈ (C n).leaf x) ↔
      (∃ x ∈ (fun x => F.orbit x n) '' K, y ∈ (D n).leaf x)
    simp only [hleaves]
  exact heq ▸ hn

end MCWDClassification.PreferredDiscLift

