module
public import MCWDClassification.PreferredIterateConvergence

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- Compatibility of consecutive preferred limits, obtained by passing to
the limit in the finite-iterate composition identity. -/
theorem PreferredDiscLift.limit_sequence_compatible
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (G : ℕ → ℂ → ℂ)
    (hlim : ∀ k, TendstoLocallyUniformlyOn
      (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
      (G k) atTop (ball (0 : ℂ) 1)) :
    ∀ (k : ℕ) (x : unitDisc), G k x = G (k + 1) (L.map k x : ℂ) := by
  intro k x
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    (show StrictMono (fun n : ℕ => n + 1) from fun i j hij => Nat.add_lt_add_right hij 1).tendsto_atTop
  have hleft := ((hlim k).tendsto_at x.property).comp hsucc
  have hright := (hlim (k + 1)).tendsto_at (L.map k x).property
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  filter_upwards [] with n
  simp only [Function.comp_apply, planeExtension_coe]
  have he := congrFun (liftedDiscIterate_add L.map k 1 n) x
  simpa only [liftedDiscIterate, Function.comp_apply, id_eq, Nat.add_zero,
    Nat.add_comm 1 n] using congrArg (fun w : unitDisc => (w : ℂ)) he.symm

/-- The analytic and compatibility conclusions of Lemma 4.1 in the
summable-defect case, together with convergence of the limits to identity.
The classification equivalences and contracting case are separate obligations. -/
theorem PreferredDiscLift.exists_limit_sequence_of_summable
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hs : Summable (fun i => 1 - F.distortion i z)) :
    ∃ G : ℕ → ℂ → ℂ,
      (∀ k, TendstoLocallyUniformlyOn
        (fun n => planeExtension (fun u => (liftedDiscIterate L.map k n u : ℂ)))
        (G k) atTop (ball (0 : ℂ) 1)) ∧
      (∀ k, DifferentiableOn ℂ (G k) (ball (0 : ℂ) 1)) ∧
      (∀ k, MapsTo (G k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) ∧
      (∀ k, G k 0 = 0) ∧
      (∀ k (x : unitDisc), G k x = G (k + 1) (L.map k x : ℂ)) ∧
      TendstoLocallyUniformlyOn G id atTop (ball (0 : ℂ) 1) := by
  choose G hlim hhol hmap hzero using L.exists_iterate_limit_of_summable hs
  exact ⟨G, hlim, hhol, hmap, hzero, L.limit_sequence_compatible G hlim,
    L.tail_limit_maps_tendsto_id hs (fun _ n => n) G hlim hhol hmap hzero⟩

end MCWDClassification
