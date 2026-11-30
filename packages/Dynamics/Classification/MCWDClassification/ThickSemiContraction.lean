module
public import MCWDClassification.DiscStrictSchwarz
public import MCWDClassification.ThickPairCoalescence
public import MCWDClassification.OrbitDistanceAlternatives
public import MCWDClassification.PreferredLiftBridges

@[expose] public section
open Set Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification

/-- The strict distance inequality in the revised Theorem 6.1 proof,
obtained from a nearest lift and strict pointed Schwarz--Pick. -/
theorem PreferredDiscLift.orbitDistance_succ_lt_of_distortion_lt_one
    {F : HyperbolicSystem} {z : F.U 0} (P : PreferredDiscLift F z)
    (n : ℕ) (w : F.U 0) (hne : F.orbit z n ≠ F.orbit w n)
    (hlt : F.distortion n z < 1) :
    F.orbitDistance (n + 1) z w < F.orbitDistance n z w := by
  obtain ⟨b, hb, hd⟩ := exists_minimising_lift (P.cover n) discZero (F.orbit w n)
  have hbne : b ≠ discZero := by
    intro he
    apply hne
    rw [he, P.cover_zero] at hb
    exact hb
  have hs := unitDisc_distance_lt_of_deriv_norm_lt_one (P.holomorphic n)
    (P.map_zero n) (by rwa [P.derivative_norm]) b hbne
  have hproj : (P.cover (n + 1)).projection (P.map n b) = F.orbit w (n + 1) := by
    have h := congrFun (P.intertwines n) b
    simpa only [Function.comp_apply, hb, HyperbolicSystem.orbit_succ] using h.symm
  have hu := coverDistance_le (P.cover (n + 1)) discZero (P.map n b)
  rw [P.cover_zero, hproj,
    coverDistance_independent (P.cover (n + 1)) (F.discCover (n + 1))] at hu
  have hd' : RiemannDynamics.hyperbolicDistDisk 0 (b : ℂ) = F.orbitDistance n z w := by
    change RiemannDynamics.hyperbolicDistDisk (discZero : ℂ) (b : ℂ) = _
    rw [← hd, P.cover_zero]
    exact coverDistance_independent (P.cover n) (F.discCover n) _ _
  exact hu.trans_lt (hs.trans_eq hd')

/-- Infinitely many strict Schwarz--Pick steps prevent any noncoalescing
pair from attaining its limiting distance. This part of the author's
Theorem 6.1 argument is independent of essential thickness. -/
theorem HyperbolicSystem.orbitDistanceLimit_lt_of_infinitesimallySemiContracting
    (F : HyperbolicSystem) (hF : F.InfinitesimallySemiContracting)
    (z w : F.U 0) (hne : ¬ F.EventuallyCoincident z w) (n : ℕ) :
    F.orbitDistanceLimit z w < F.orbitDistance n z w := by
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  obtain ⟨m, hm, hnm⟩ := (hF z).2.exists_gt n
  have hstrict := P.orbitDistance_succ_lt_of_distortion_lt_one m w
    (fun he => hne ⟨m, he⟩) hm
  have hanti : Antitone (fun k => F.orbitDistance k z w) :=
    antitone_nat_of_succ_le (fun k => F.orbitDistance_succ_le k z w)
  exact (F.orbitDistanceLimit_le z w (m + 1)).trans_lt
    (hstrict.trans_le (hanti hnm.le))

/-- The essentially thick, infinitesimally semi-contracting branch of
Theorem 6.1, following the author's revised proof. -/
theorem HyperbolicSystem.globallySemiContracting_of_thick
    (F : HyperbolicSystem) (hF : F.InfinitesimallySemiContracting)
    (hthick : F.EssentiallyThick) : F.GloballySemiContracting := by
  intro z w hne
  obtain ⟨P⟩ := nonempty_preferredDiscLift F z
  have hp : 0 < F.orbitDistanceLimit z w := by
    apply (F.orbitDistanceLimit_pos_iff_not_contracting z w).mpr
    intro hz
    obtain ⟨n, hn⟩ := (P.eventually_coincident_of_thick_contracting_pair
      (hF z).1 hthick w hz).exists
    exact hne ⟨n, hn⟩
  refine ⟨F.orbitDistanceLimit z w, hp, F.orbitDistance_tendsto_limit z w, ?_⟩
  exact fun n => ne_of_gt
    (F.orbitDistanceLimit_lt_of_infinitesimallySemiContracting hF z w hne n)


end MCWDClassification

