module
public import MCWDClassification.ThinSystemClosedAnnulusModels
public import MCWDClassification.ThinSystemModelAnnulusModulus
public import MCWDClassification.AnnularOrbitEssentialLoops
public import MCWDClassification.FoliationSaturationCoordinate
public import MCWDClassification.AnalyticFoliationRefinementRigidity
public import MCWDClassification.LocalLevelGerms

@[expose] public section
open Set Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold ENNReal
noncomputable section
namespace MCWDClassification.PreferredDiscLift

/-- The exact annulus construction, with all geometric conclusions on one
chosen contracting-coordinate foliation. The finite covering prefix is explicit. -/
theorem exists_exact_orbit_annuli
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut) (c : C(unitDisc, ℂ))
      (u : ∀ n, C(F.U n, ℝ)) (D : ∀ n, SingularAnalyticFoliation (F.U n)) (N : ℕ),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      ((∀ n, TendstoLocallyUniformly (fun k => liftedDiscIterate P.map n k) (G n) atTop) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      Injective c ∧
      (∀ γ : H, ∃ t : ℝ, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      (∀ t : ℝ, ∃ γ : H, ∀ a, c (γ.val.val a) = c a + (t : ℂ)) ∧
      ∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      (∀ n, RiemannDynamics.MHarmonicOn (u n) univ) ∧
      (∀ n x, u n x = u (n + 1) (F.map n x)) ∧
      (∀ n x y, y ∈ (D n).leaf x → u n y = u n x) ∧
      (∀ k x y, u k x = u k y ↔
        Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0)) ∧
      ∀ K : Set (F.U 0), IsCompact K → IsConnected K → (¬ ∃ x : F.U 0, K ⊆ (D 0).leaf x) →
        ∃ B : ∀ n, TopologicalSpace.Opens (F.U (n + N)),
          (∀ᶠ n in atTop,
            (∀ x ∈ K, TauCeti.IsJordanCurve ((D (n + N)).leaf (F.orbit x (n + N))) ∧
              ContainsEssentialLoop ((D (n + N)).leaf (F.orbit x (n + N)))) ∧
            ContainsEssentialLoop ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            IsCompact ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ∧
            (∃ α β : ℝ, 0 < α ∧ α < β ∧ Nonempty
              (((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) ≃ₜ
                {w : ℂ | α ≤ ‖w‖ ∧ ‖w‖ ≤ β})) ∧
            interior ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K)) = B n ∧
            (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =
              closure (B n : Set (F.U (n + N))) ∧
            ∃ hmap : MapsTo (F.map (n + N))
                ((D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K))
                ((D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)),
              IsCoveringMap (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K))) ∧
              Surjective (fun x : (D (n + N)).saturation ((fun x => F.orbit x (n + N)) '' K) =>
                (⟨F.map (n + N) x, hmap x.property⟩ :
                  (D (n + N + 1)).saturation ((fun x => F.orbit x (n + N + 1)) '' K)))) ∧
          Tendsto (fun n => conformalAnnulusModulus (B n)) atTop (𝓝 ⊤) := by
  obtain ⟨G, H, c, u, D, ⟨A⟩, hc, hu, hcanonical, hh, ho, hrec, hn, hd, hconst, hbands⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  refine ⟨G, H, c, u, D, A.cutoff, hc, hcanonical, hh, hrec, hconst, hd, ?_⟩
  have hnon : ¬ ∃ v : ℂ, ∀ a, c (G 0 a) = v := by
    rintro ⟨v, hv⟩
    obtain ⟨x, y, hxy⟩ := hn 0
    have hvalue (w : F.U 0) : u 0 w = v.im := by
      obtain ⟨a, rfl⟩ := (P.cover 0).surjective w
      rw [hu, hv]
    exact hxy ((hvalue x).trans (hvalue y).symm)
  have hlevels : ∀ x, (D 0).leaf x = levelComponent (u 0 : F.U 0 → ℝ) x := by
    apply analytic_foliation_eq_levelComponents (D 0) (u 0)
      (exists_local_holomorphic_level_model_germs (P.cover 0) (c ∘ G 0)
        (hc.comp (A.holomorphic 0)) hnon (u 0) (hu 0))
    intro x
    apply (D 0).connected x |>.isPreconnected.subset_connectedComponentIn ((D 0).point_mem x)
    intro y hy
    exact hconst 0 x y hy
  intro K hK hconn hnot
  obtain ⟨a, b, hab, him, _, _⟩ :=
    (D 0).saturation_coordinate_interval_nondegenerate (u 0)
      (fun x _ => hlevels x) hK hconn (u 0).continuous.continuousOn hnot
  rw [(D 0).image_saturation_eq (u 0) K (fun x _ y hy => hconst 0 x y hy)] at him
  have hwidth : sInf ((u 0) '' K) < sSup ((u 0) '' K) := by
    rw [him, csInf_Icc hab.le, csSup_Icc hab.le]
    exact hab
  obtain ⟨B, hb, hmod⟩ := A.annular_interiors_of_regular_orbit_bands_of_transverse_interval
    hc u D hu ho hrec hconst hbands K hK hconn hwidth
  have hclosed := A.closed_round_models_of_regular_orbit_bands_of_transverse_interval
    hc u D hu ho hrec hconst hbands K hK hconn hwidth
  let l := sInf ((u 0) '' K)
  let r := sSup ((u 0) '' K)
  have himage : (u 0) '' K = Icc l r :=
    eq_Icc_of_connected_compact (hconn.image (u 0) (u 0).continuous.continuousOn)
      (hK.image (u 0).continuous)
  have hcover := compact_orbit_saturations_coverings F u D hh ho hrec hbands K hK
    l r hwidth himage
  have hessential := A.eventually_orbit_leaves_containsEssentialLoop D hcanonical.2.2.2.2.2 K hK
  refine ⟨B, ?_, hmod⟩
  filter_upwards [hb, hclosed, (tendsto_add_atTop_nat A.cutoff).eventually hessential, (tendsto_add_atTop_nat A.cutoff).eventually hcover,
    (tendsto_add_atTop_nat A.cutoff).eventually (hbands K hK)] with n hbn hcn hess hcov hreg
  obtain ⟨hcompact, W, hW, hAW, hleaves, hfibres, hregular⟩ := hreg
  refine ⟨fun x hx => ⟨(hleaves x hx).2, hess x hx⟩, ?_, hbn.1, hcn, hbn.2.1, hbn.2.2.1, hcov⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  exact (hess x hx).mono (fun y hy => ⟨F.orbit x (n + A.cutoff),
    mem_image_of_mem (fun a => F.orbit a (n + A.cutoff)) hx, hy⟩)

end MCWDClassification.PreferredDiscLift
