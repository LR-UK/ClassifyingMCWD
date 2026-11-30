module
public import MCWDClassification.Prop52ActualFullCoordinatePoints

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
variable {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}

/-- Any compact convex part of the limiting full coordinate domain with
strict retained height margins is eventually in the ACTUAL based preimage
of the corresponding marked height component. This is proved using the full
harmonic pullback limit and connectedness, not an assumed kernel inclusion. -/
theorem eventual_compact_coordinate_subset_height_preimage
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K)
    (l r : ℝ) (hmargins : ∀ ζ ∈ K, l < (c discZero).im * (ζ.im + 1) ∧
      (c discZero).im * (ζ.im + 1) < r) :
    ∀ᶠ n in atTop, K ⊆ connectedComponentIn
      ((C.planeChart n).target ∩ (C.fullPoint n) ⁻¹' connectedComponentIn
        ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) 0 := by
  have hheight := C.fullPoint_heights_tendstoLocallyUniformlyOn hc u hu
  have hlimitcont : ContinuousOn (fun ζ : ℂ => (c discZero).im * (ζ.im + 1))
      (retainedPlaneChart A hc).target :=
    (continuous_const.mul (Complex.continuous_im.add continuous_const)).continuousOn
  have hmap := MCWDClassification.prop52_eventual_compact_mapsTo_open hheight hlimitcont hK hKt
    isOpen_Ioo hmargins
  filter_upwards [hmap, C.eventually_compact_subset_full_domains hc K hK hKt] with n hn hdom
  have himage : IsPreconnected ((C.fullPoint n) '' K) := hKc.isPreconnected.image _
    ((C.fullPoint_mdifferentiableOn n).continuousOn.mono hdom)
  have hbase : F.orbit z (n + A.cutoff) ∈ (C.fullPoint n) '' K := ⟨0, h0K, C.fullPoint_zero n⟩
  have hband : (C.fullPoint n) '' K ⊆ (u (n + A.cutoff)) ⁻¹' Ioo l r := by
    rintro y ⟨ζ, hζ, rfl⟩
    exact hn hζ
  have hcomponent := himage.subset_connectedComponentIn hbase hband
  apply hKc.isPreconnected.subset_connectedComponentIn h0K
  intro ζ hζ
  exact ⟨hdom hζ, hcomponent (mem_image_of_mem _ hζ)⟩

/-- The physical plane preimage is EXACTLY the intrinsic surface preimage;
this uses the SAME given injective embedding and the same actual point map. -/
theorem projected_region_preimage_eq_fullPoint_preimage
    (C : Prop52FullCoordinateData A)
    {u : ∀ n, C(F.U n, ℝ)} {D : ∀ n, SingularAnalyticFoliation (F.U n)}
    (N : Prop52NormalizedPlaneData F z u D) (n : ℕ) (B : Set (F.U (n + A.cutoff))) :
    (C.projectedCoordinate N n) ⁻¹' (N.embedding (n + A.cutoff) '' B) = (C.fullPoint n) ⁻¹' B := by
  ext ζ
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxζ : x = C.fullPoint n ζ := (N.open_embedding _).injective
      (heq.trans (C.embedding_fullPoint N n ζ).symm)
    change C.fullPoint n ζ ∈ B
    exact hxζ ▸ hx
  · intro hζ
    exact ⟨C.fullPoint n ζ, hζ, C.embedding_fullPoint N n ζ⟩

/-- The compact inclusion now holds in the ACTUAL plane-embedded enclosing
height annuli. The input only names their already constructed height component;
no compact-preimage containment or convergence is assumed. -/
theorem eventual_compact_coordinate_subset_actual_band_preimage
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    {D : ∀ n, SingularAnalyticFoliation (F.U n)} (N : Prop52NormalizedPlaneData F z u D)
    (K : Set ℂ) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKt : K ⊆ (retainedPlaneChart A hc).target) (h0K : (0 : ℂ) ∈ K)
    (l r : ℝ) (hmargins : ∀ ζ ∈ K, l < (c discZero).im * (ζ.im + 1) ∧
      (c discZero).im * (ζ.im + 1) < r)
    (B : ∀ n, TopologicalSpace.Opens (F.U (n + A.cutoff)))
    (hB : ∀ᶠ n in atTop, (B n : Set (F.U (n + A.cutoff))) = connectedComponentIn
      ((u (n + A.cutoff)) ⁻¹' Ioo l r) (F.orbit z (n + A.cutoff))) :
    ∀ᶠ n in atTop, K ⊆ connectedComponentIn
      ((C.planeChart n).target ∩ (C.projectedCoordinate N n) ⁻¹'
        (N.embedding (n + A.cutoff) '' (B n : Set (F.U (n + A.cutoff))))) 0 := by
  filter_upwards [hB, C.eventual_compact_coordinate_subset_height_preimage hc u hu K hK hKc hKt h0K l r hmargins]
    with n hBn hKpre
  rw [C.projected_region_preimage_eq_fullPoint_preimage N n, hBn]
  exact hKpre
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

