module
public import MCWDClassification.PreferredLiftNormality

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

theorem liftedDiscIterate_add (g : ℕ → unitDisc → unitDisc) (k d n : ℕ) :
    liftedDiscIterate g k (d + n) =
      liftedDiscIterate g (k + d) n ∘ liftedDiscIterate g k d := by
  induction n with
  | zero => simp [liftedDiscIterate]
  | succ n ih =>
    change g (k + (d + n)) ∘ liftedDiscIterate g k (d + n) =
      (g ((k + d) + n) ∘ liftedDiscIterate g (k + d) n) ∘ liftedDiscIterate g k d
    rw [ih, Nat.add_assoc]
    rfl

/--Source: source/MCWD.pdf.                     
                                                                             
                                                                                 -/
theorem PreferredDiscLift.factor_lifted_iterate_limit
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (k d : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) (G : ℂ → ℂ)
    (hG : TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k (s n) u : ℂ)))
      G atTop (ball (0 : ℂ) 1)) :
    ∃ (t : ℕ → ℕ) (H : ℂ → ℂ), StrictMono t ∧
      TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (liftedDiscIterate L.map (k + d) (t n) u : ℂ)))
        H atTop (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ H (ball (0 : ℂ) 1) ∧
      MapsTo H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ H 0 = 0 ∧
      ∀ x : unitDisc, G x = H (liftedDiscIterate L.map k d x : ℂ) := by
  let q : ℕ → ℕ := fun n => s (n + d) - d
  have hb (n : ℕ) : d ≤ s (n + d) := by
    exact (Nat.le_add_left d n).trans (hs.id_le (n + d))
  have hq : StrictMono q := by
    intro i j hij
    have hlt := hs (Nat.add_lt_add_right hij d)
    have hi := hb i
    dsimp [q]
    omega
  obtain ⟨r, H, hr, hH, hHhol, hHmap, hH0⟩ := pointed_discMaps_subsequence
    (fun n => liftedDiscIterate L.map (k + d) (q n))
    (fun n => (L.pointed_lifted_iterate (k + d) (q n)).1)
    (fun n => (L.pointed_lifted_iterate (k + d) (q n)).2)
  refine ⟨q ∘ r, H, hq.comp hr, hH, hHhol, hHmap, hH0, ?_⟩
  intro x
  have hm : StrictMono (fun n => r n + d) := fun i j hij =>
    Nat.add_lt_add_right (hr hij) d
  have hleft := (hG.tendsto_at x.property).comp hm.tendsto_atTop
  have hright := hH.tendsto_at (liftedDiscIterate L.map k d x).property
  have heq : ∀ n,
      planeExtension (fun u => (liftedDiscIterate L.map k (s (r n + d)) u : ℂ)) x =
      planeExtension (fun u => (liftedDiscIterate L.map (k + d) (q (r n)) u : ℂ))
        (liftedDiscIterate L.map k d x : ℂ) := by
    intro n
    rw [planeExtension_coe, planeExtension_coe]
    have hlen : s (r n + d) = d + q (r n) := by
      have := hb (r n)
      dsimp [q]
      omega
    rw [hlen, liftedDiscIterate_add]
    rfl
  apply tendsto_nhds_unique hleft
  exact hright.congr' (Eventually.of_forall fun n => (heq n).symm)

end MCWDClassification
