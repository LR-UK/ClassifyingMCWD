module
public import MCWDClassification.Prop52SameNormalizedFamilyMatch
public import MCWDClassification.AnalyticFoliationRefinementRigidity
public import MCWDClassification.LocalLevelGerms

@[expose] public section
open Set Function Filter Metric AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.AnnularCoordinateData

/-- Retained projected analytic leaves are the WHOLE connected levels of
the descended scalar. Analytic foliation refinement rigidity proves this
at all times, so a later normalization can use the SAME public foliation. -/
theorem retained_foliation_leaves_eq_levelComponents
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} (A : AnnularCoordinateData P G H c)
    (hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c)
    (v : ∀ n, C(F.U n, ℝ))
    (hu : ∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im)
    (hv : ∀ n, ∃ x y, v n x ≠ v n y)
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n a, (D n).leaf ((P.cover n).projection a) =
      (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) :
    ∀ n x, (D n).leaf x = levelComponent (v n : F.U n → ℝ) x := by
  intro n
  have hn : ¬ ∃ K : ℂ, ∀ a, c (G n a) = K := by
    rintro ⟨K,hK⟩
    obtain ⟨x,y,hxy⟩ := hv n
    have hconst (w : F.U n) : v n w = K.im := by
      obtain ⟨a,rfl⟩ := (P.cover n).surjective w
      rw [hu,hK]
    exact hxy ((hconst x).trans (hconst y).symm)
  apply analytic_foliation_eq_levelComponents (D n) (v n)
    (exists_local_holomorphic_level_model_germs (P.cover n) (c ∘ G n)
      (hc.comp (A.holomorphic n)) hn (v n) (hu n))
  intro x
  apply (D n).connected x |>.isPreconnected.subset_connectedComponentIn ((D n).point_mem x)
  intro y hy
  obtain ⟨a,rfl⟩ := (P.cover n).surjective x
  rw [hD n a] at hy
  obtain ⟨b,hb,rfl⟩ := hy
  change v n ((P.cover n).projection b) = v n ((P.cover n).projection a)
  rw [hu,hu]
  exact levelComponent_subset (fun b => (c (G n b)).im) a hb
end MCWDClassification.PreferredDiscLift.AnnularCoordinateData

namespace MCWDClassification.PreferredDiscLift
/-- The SAME public harmonic family and its specified level foliation admit
fully retained thin-system data. The canonical construction's foliation is
identified with it by analytic rigidity and common affine uniqueness. -/
theorem exists_retained_data_for_public_normalized_foliation
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (hF : ¬ F.InfinitesimallyContracting) (hthin : F.EssentiallyThin)
    (u : ∀ n, C(F.U n, ℝ))
    (hh : ∀ n, RiemannDynamics.MHarmonicOn (u n) univ)
    (hn : ∀ n, ∃ x y, u n x ≠ u n y)
    (hrec : ∀ n x, u n x = u (n+1) (F.map n x))
    (hdist : ∀ k x y, u k x = u k y ↔
      Tendsto (fun j => (F.shift k).orbitDistance j x y) atTop (𝓝 0))
    (D : ∀ n, SingularAnalyticFoliation (F.U n))
    (hD : ∀ n x, (D n).leaf x = levelComponent (u n : F.U n → ℝ) x) :
    ∃ (G : ℕ → unitDisc → unitDisc) (H : ClosedSubgroup DiscAut)
      (c : C(unitDisc, ℂ)) (v : ∀ n, C(F.U n, ℝ)) (_A : AnnularCoordinateData P G H c),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c ∧
      (∀ n a, v n ((P.cover n).projection a) = (c (G n a)).im) ∧
      EventuallyGeometricallyConverges
        (fun n => (discDeckGroup (P.cover n) : Set DiscAut)) (H : Set DiscAut) ∧
      (∀ n a, (D n).leaf ((P.cover n).projection a) =
        (P.cover n).projection '' levelComponent (fun b => (c (G n b)).im) a) ∧
      ∃ α β : ℝ, α ≠ 0 ∧ ∀ n x, v n x = α*u n x+β := by
  obtain ⟨G,H,c,v,E,⟨A⟩,hc,hdesc,hcanonical,hvh,_,hvr,hvn,hvdist,_,_⟩ :=
    P.exists_regular_compact_orbit_saturations_with_canonical_model hF hthin
  obtain ⟨α,β,hα,hαβ⟩ :=
    (harmonic_sequence_levels_iff_common_nonzero_affine F P.cover (fun n => u n) (fun n => v n)
      hh hvh hn hrec hvr).mp (fun n x y => (hdist n x y).trans (hvdist n x y).symm)
  have hE := A.retained_foliation_leaves_eq_levelComponents hc v hdesc hvn E hcanonical.2.2.2.2.2
  refine ⟨G,H,c,v,A,hc,hdesc,hcanonical.2.1,?_,α,β,hα,hαβ⟩
  intro n a
  rw [hD,levelComponent_eq_of_nonzero_affine (u n) (v n) α β hα (hαβ n),← hE]
  exact hcanonical.2.2.2.2.2 n a
end MCWDClassification.PreferredDiscLift
