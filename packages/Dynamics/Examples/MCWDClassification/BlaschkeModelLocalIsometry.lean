module
public import MCWDClassification.BlaschkeModelCoordinates
public import MCWDClassification.BlaschkeModelForwardCoverings
public import MCWDClassification.PreferredDiscModelLocalIsometry
public import MCWDClassification.MeromorphicLocalIsometry

@[expose] public section
open Set Metric Function Filter AreaDeficit.Surfaces
open scoped Topology Manifold
noncomputable section
namespace MCWDClassification.BlaschkeModelRealisation
variable {D : ModelInfiniteHoleData}

/-- The realised zero orbit, as a point of the actual wandering system. -/
def wanderingOrigin (R : BlaschkeModelRealisation D) :
    (R.map.wanderingModel (R.isWanderingDomain_domain 0)).U 0 :=
  R.map.wanderingPointEquiv (R.isWanderingDomain_domain 0)
    (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0))
    ⟨R.basePoint 0, R.basePoint_mem_domain 0⟩

@[simp] theorem wanderingOrigin_orbit_coe (R : BlaschkeModelRealisation D) (n : ℕ) :
    Subtype.val ((R.map.wanderingModel (R.isWanderingDomain_domain 0)).orbit R.wanderingOrigin n) =
      R.basePoint n := by
  rw [wanderingOrigin, R.map.wanderingModel_orbit_coe, R.iterate_basePoint]

/-- Source planar coordinates on the entire realised forward component. -/
def modelCoordinate (R : BlaschkeModelRealisation D) (n : ℕ)
    (x : (R.map.wanderingModel (R.isWanderingDomain_domain 0)).U n) : unitDisc :=
  ⟨R.inverseCoordinate n (Subtype.val x), D.domain_subset_disc n (R.inverseCoordinate_mem n
    ((R.forwardComponent_eq_domain
      (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n).subset x.property))⟩

theorem modelCoordinate_injective (R : BlaschkeModelRealisation D) (n : ℕ) :
    Injective (R.modelCoordinate n) := by
  intro x y h
  apply Subtype.ext
  exact R.inverseCoordinate_injective n (congrArg Subtype.val h)

theorem modelCoordinate_holomorphic (R : BlaschkeModelRealisation D) (n : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (R.modelCoordinate n) := by
  apply (mdifferentiable_subtypeVal_comp_iff unitDisc _).mp
  intro x
  change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
    (fun v : (R.map.wanderingModel (R.isWanderingDomain_domain 0)).U n =>
      R.inverseCoordinate n (Subtype.val v)) x
  apply mdifferentiableAt_subtype_iff.mpr
  have hx : Subtype.val x ∈ R.domain n :=
    (R.forwardComponent_eq_domain
      (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n).subset x.property
  exact ((R.differentiableOn_inverseCoordinate n (Subtype.val x) hx).differentiableAt
    ((R.isOpen_domain n).mem_nhds hx)).mdifferentiableAt

@[simp] theorem modelCoordinate_origin_orbit (R : BlaschkeModelRealisation D) (n : ℕ) :
    R.modelCoordinate n
      ((R.map.wanderingModel (R.isWanderingDomain_domain 0)).orbit R.wanderingOrigin n) =
      discZero := by
  apply Subtype.ext
  change R.inverseCoordinate n _ = 0
  rw [R.wanderingOrigin_orbit_coe, R.inverseCoordinate_basePoint]

theorem modelCoordinate_map (R : BlaschkeModelRealisation D) (n : ℕ)
    (x : (R.map.wanderingModel (R.isWanderingDomain_domain 0)).U n) :
    modelBlaschkeEval (D.parameter n) (R.modelCoordinate n x) =
      (R.modelCoordinate (n + 1)
        ((R.map.wanderingModel (R.isWanderingDomain_domain 0)).map n x) : ℂ) := by
  apply R.inverseCoordinate_map n
  exact (R.forwardComponent_eq_domain
    (R.map.wanderingBasePoint (R.isWanderingDomain_domain 0)).property n).subset x.property

/-- Theorem1.6's compact-uniform local isometry on the actual wandering
Fatou component. This instantiates the author's compact/lift argument with
the genuine realised source coordinates and Blaschke injectivity radii. -/
theorem wanderingLocallyEventuallyIsometric (R : BlaschkeModelRealisation D) :
    R.map.WanderingLocallyEventuallyIsometric (R.isWanderingDomain_domain 0) := by
  apply (R.map.wanderingLocallyEventuallyIsometric_iff (R.isWanderingDomain_domain 0)).mpr
  let F := R.map.wanderingModel (R.isWanderingDomain_domain 0)
  obtain ⟨P⟩ := nonempty_preferredDiscLift F R.wanderingOrigin
  let q : ℕ → unitDisc → unitDisc := fun n => R.modelCoordinate n ∘ (P.cover n).projection
  have hq : ∀ n, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (q n) := fun n =>
    (R.modelCoordinate_holomorphic n).comp (P.cover n).holomorphic
  have hq0 : ∀ n, q n discZero = discZero := by
    intro n
    change R.modelCoordinate n ((P.cover n).projection discZero) = discZero
    rw [P.cover_zero, R.modelCoordinate_origin_orbit]
  have hf : ∀ n a b, q n a = q n b ↔
      (P.cover n).projection a = (P.cover n).projection b := by
    intro n a b
    exact (R.modelCoordinate_injective n).eq_iff
  have hs : ∀ n a, modelBlaschkeEval (D.parameter n) (q n a) =
      (q (n + 1) (P.map n a) : ℂ) := by
    intro n a
    have H := R.modelCoordinate_map n ((P.cover n).projection a)
    have hp := (congrFun (P.intertwines n) a).symm
    change (P.cover (n + 1)).projection (P.map n a) =
      F.map n ((P.cover n).projection a) at hp
    change modelBlaschkeEval (D.parameter n) (R.modelCoordinate n ((P.cover n).projection a)) =
      (R.modelCoordinate (n + 1) ((P.cover (n + 1)).projection (P.map n a)) : ℂ)
    rw [hp]
    exact H
  exact P.locallyEventuallyIsometric_of_disc_models
    ((R.map.wanderingInfinitesimallyEventuallyIsometric_iff
      (R.isWanderingDomain_domain 0)).mp R.wanderingInfinitesimallyEventuallyIsometric)
    q hq hq0 hf (fun n => modelBlaschkeEval (D.parameter n)) D.radius D.radius_limit
    (fun n => (D.injective n).mono ball_subset_closedBall) hs

end MCWDClassification.BlaschkeModelRealisation
