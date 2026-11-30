module
public import MCWDClassification.Prop52ActualMaximalPreimagePeriods

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- Every fixed compact disc set eventually maps into the SAME actual based
maximal-round preimage. The compact convex strip neighbourhood is constructed
from retained coordinates; no image-in-kernel hypothesis is added. -/
theorem eventually_compact_disc_coordinates_in_maximalRoundPreimage
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (u : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, u n ((P.cover n).projection a) = (c (G n a)).im)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a)
    (N : Prop52NormalizedPlaneData F z u D)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ ball (0 : ℂ) 1) :
    ∀ᶠ n in atTop, MapsTo (C.coordinate n) K (C.maximalRoundPreimage N n) := by
  let q := retainedPlaneChart A hc
  let J : Set ℂ := insert 0 K
  have hJ : IsCompact J := hK.insert 0
  have hJU : J ⊆ q.source := by
    rw [retainedPlaneChart_source]
    exact insert_subset (mem_ball_self zero_lt_one) hKU
  have hL : IsCompact (q '' J) := hJ.image_of_continuousOn (q.continuousOn.mono hJU)
  have hLt : q '' J ⊆ q.target := by
    rintro w ⟨a,ha,rfl⟩
    exact q.map_source (hJU ha)
  have h0L : (0 : ℂ) ∈ q '' J := by
    refine ⟨0,mem_insert 0 K,?_⟩
    exact retainedPlaneChart_zero hc
  obtain ⟨S,a,b,l,r,hS,hSc,hSΩ,_,_,_,hbase,hrect⟩ :=
    A.prop52_retained_rectangle_for_compact_coordinates hc (q '' J) hL hLt h0L
  have hb : ((c discZero).im : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.prop52_coordinate_im_pos discZero).ne'
  let f : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((c discZero).im : ℂ) hb).trans
    (Homeomorph.addLeft (c discZero))
  have hf (ζ : ℂ) : f ζ = c discZero+((c discZero).im : ℂ)*ζ := rfl
  let B : Set ℂ := f ⁻¹' S
  let V : Set ℂ := f ⁻¹' interior S
  have hB : IsCompact B := f.isCompact_preimage.mpr hS
  have hBc : Convex ℝ B := by
    have heq : B = (fun ζ : ℂ => c discZero+(c discZero).im • ζ) ⁻¹' S := by
      ext ζ
      change f ζ ∈ S ↔ c discZero+(c discZero).im • ζ ∈ S
      rw [hf,Complex.real_smul]
    rw [heq]
    exact (hSc.translate_preimage_right (c discZero)).smul_preimage (c discZero).im
  have hBt : B ⊆ q.target := by
    intro ζ hζ
    exact (A.prop52_retained_target_affine_iff hc ζ).mpr (hSΩ (by simpa only [B,mem_preimage,hf] using hζ))
  have h0B : (0 : ℂ) ∈ B := by
    change f 0 ∈ S
    rw [hf,mul_zero,add_zero]
    exact interior_subset hbase
  have hV : IsOpen V := isOpen_interior.preimage f.continuous
  have hqV : MapsTo q K V := by
    intro ζ hζ
    change f (q ζ) ∈ interior S
    rw [hf]
    exact hrect (q ζ) (mem_image_of_mem q (mem_insert_of_mem 0 hζ))
  have hforward : TendstoLocallyUniformlyOn C.coordinate q atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact C.limit.congr_right (fun a => (retainedPlaneChart_at_disc hc a).symm)
  have hmaps := prop52_eventual_compact_mapsTo_open hforward
    (q.continuousOn.mono (by rw [retainedPlaneChart_source])) hK hKU hV hqV
  have hkernel := C.eventual_compact_coordinate_subset_maximal_round_preimage
    hc u hu D hD N B hB hBc hBt h0B
  filter_upwards [hmaps,hkernel] with n hn hk
  intro ζ hζ
  apply hk
  change f (C.coordinate n ζ) ∈ S
  exact interior_subset (hn hζ)
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
