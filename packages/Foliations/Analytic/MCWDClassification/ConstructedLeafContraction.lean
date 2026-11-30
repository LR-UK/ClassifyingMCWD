module
public import MCWDClassification.PreferredLeafDynamics
public import MCWDClassification.ClosedDiscGroupOrbits
public import MCWDClassification.TranslationOrbitLevels

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
namespace MCWDClassification

/-- The contracting-leaf equivalence of the leaf-dynamics theorem from its
preceding limit-map, limit-group and translation-coordinate constructions.
The argument follows original TEX 850--876 and 888. No reverse direction of
Corollary 4.2 is used. -/
theorem PreferredDiscLift.contraction_iff_eventually_same_constructed_leaf
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (G : ℕ → unitDisc → unitDisc)
    (hG : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G n))
    (htail : TendstoLocallyUniformly G id atTop)
    (hiter : TendstoLocallyUniformly (fun n => liftedDiscIterate P.map 0 n) (G 0) atTop)
    (hrec : ∀ k a, G k a = G (k + 1) (P.map k a))
    (H : ClosedSubgroup DiscAut)
    (hgroups : EventuallyGeometricallyConverges
      (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) H)
    (Ψ : ∀ n, discDeckGroup (P.cover n) →* H)
    (hequiv : ∀ n γ a, G n (γ.val.val a) = (Ψ n γ).val.val (G n a))
    (Ω : Set ℂ) (hΩ : Convex ℝ Ω) (φ ψ : ℂ → ℂ)
    (hψ : ContinuousOn ψ Ω) (hmφ : MapsTo φ (ball (0 : ℂ) 1) Ω)
    (hmψ : MapsTo ψ Ω (ball (0 : ℂ) 1))
    (hl : ∀ a ∈ ball (0 : ℂ) 1, ψ (φ a) = a)
    (hr : ∀ a ∈ Ω, φ (ψ a) = a)
    (htrans : ∀ γ : H, ∃ t : ℝ, ∀ a : unitDisc,
      φ (γ.val.val a) = φ a + (t : ℂ))
    (hfull : ∀ t : ℝ, ∃ γ : H, ∀ a : unitDisc,
      φ (γ.val.val a) = φ a + (t : ℂ))
    (C : ∀ n, SingularAnalyticFoliation (F.U n))
    (hleaf : ∀ n a, (C n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b : unitDisc => (φ (G n b)).im) a)
    (x y : F.U 0) :
    Tendsto (fun n => F.orbitDistance n x y) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, F.orbit y n ∈ (C n).leaf (F.orbit x n) := by
  obtain ⟨a, rfl⟩ := (P.cover 0).surjective x
  obtain ⟨b, rfl⟩ := (P.cover 0).surjective y
  have hinj : Injective (fun a : unitDisc => φ a) := by
    intro a b hab
    apply Subtype.ext
    simpa only [hl a a.property, hl b b.property] using congrArg ψ hab
  have hconv (w : unitDisc) :=
    (tendstoLocallyUniformlyOn_univ.mpr hiter).tendsto_at (mem_univ w)
  have hd := orbitDistance_tendsto_zero_iff_same_closed_deck_limit_orbit F
    ((P.cover 0).projection a) ((P.cover 0).projection b) P.cover
    (fun n => liftedDiscIterate P.map 0 n a) (fun n => liftedDiscIterate P.map 0 n b)
    (G 0 a) (G 0 b) (fun n => P.lifted_orbit_projects n a)
    (fun n => P.lifted_orbit_projects n b) (hconv a) (hconv b) H hgroups
  have horbit := imaginary_eq_iff_translation_orbit H (fun a : unitDisc => φ a)
    hinj htrans hfull (G 0 b) (G 0 a)
  have hcrit := hd.trans (horbit.symm.trans eq_comm)
  constructor
  · intro h
    exact P.eventually_same_leaf_of_equal_limit_coordinate G hG htail hiter hrec
      Ω hΩ φ ψ hψ hmφ hmψ hl hr Complex.imCLM.toLinearMap C hleaf a b (hcrit.mp h)
  · intro h
    obtain ⟨n, hn⟩ := h.exists
    apply hcrit.mpr
    apply P.limit_coordinate_eq_of_same_leaf G hrec (fun a : unitDisc => (φ a).im)
      ?_ C hleaf a b n hn
    intro k γ w
    obtain ⟨t, ht⟩ := htrans (Ψ k γ)
    rw [hequiv k γ w, ht]
    simp

end MCWDClassification
