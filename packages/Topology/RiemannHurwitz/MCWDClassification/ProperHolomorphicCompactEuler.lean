module
public import MCWDClassification.CoveringEulerOpenCore
public import MCWDClassification.PlanarEulerRestoration
public import MCWDClassification.ProperHolomorphicCoreSourceAssembly
public import MCWDClassification.JordanDomainDiscExcisionEuler

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Metric
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- The compact proper-holomorphic Euler equation before replacing hole
counts by ramification. The same actual analytic excision supplies all
source discs, target discs, and the covering; finite source homology is
proved by restoring those discs. The degree is the actual weighted
analytic degree, including at critical values. -/
theorem proper_holomorphic_compact_euler_disc_count
    (k : Type) [Field k] {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hB : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hBD : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ b, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ (s : Finset ℂ) (d : ℕ),
      (s : Set ℂ) = closure Ω ∩ planeCriticalValues f U ∧ 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      let J := Σ y : ↥(s : Set ℂ), ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
      Finite J ∧
      finiteHomologyType k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) ∧
      eulerChar k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) =
        (d : ℤ) * (eulerChar k (TopCat.of ↥(closure Ω)) - (s.card : ℤ)) +
          (Nat.card J : ℤ) := by
  classical
  obtain ⟨s, r, dold, hs, hdold, hr, hrΩ, hdis, hJfinite, O, hO, hOD,
      hClosed, hOpen, hFront, hcoreEq, hKcompact, hKV, hKreg, hSourceCompact,
      hcov, hproper, hOldSheets⟩ :=
    proper_holomorphic_compact_core_source_assembly U V hm hf hp ho Ω hΩ hΩc hΩV hreg
  let I := ↥(s : Set ℂ)
  let J := Σ y : I, ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})
  let : Finite J := hJfinite
  let : Fintype J := Fintype.ofFinite J
  let : Fintype I := Fintype.ofFinite I
  let Kset := closure Ω \ ⋃ y : I, ball (y : ℂ) (r y)
  let C : Set V := (Subtype.val : V → ℂ) ⁻¹' Kset
  let g : U → V := hm.restrict f U V
  let p := C.restrictPreimage g
  obtain ⟨d, hd, hdegree, _, hsheets⟩ :=
    exists_regular_covering_degree_of_proper_open U V hm hf hp ho
  have hSheets (y : C) : ENat.card (p ⁻¹' {y}) = (d : ℕ∞) :=
    (encard_fibre_restrictPreimage g C y).trans
      (hsheets y.val (fun h => disjoint_left.mp hKreg y.property h))
  obtain ⟨hHcover, hχcover⟩ := finite_covering_euler_round_disc_core_in_domain k
    hΩ hΩconn hΩc b hB hBD hΩfront (fun y : I => (y : ℂ)) r hr hrΩ hdis
    (V : Set ℂ) hKV p hcov d hSheets
  let M := (U : Set ℂ) ∩ f ⁻¹' closure Ω
  let A := (U : Set ℂ) ∩ f ⁻¹' Kset
  have hImage : (Subtype.val : U → ℂ) '' (g ⁻¹' C) = A := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  let e : ↥(g ⁻¹' C) ≃ₜ A :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (g ⁻¹' C)).trans (Homeomorph.setCongr hImage)
  have hHA : finiteHomologyType k (TopCat.of A) :=
    (finiteHomologyType_iff_of_homeomorph k
      (X := TopCat.of ↥(g ⁻¹' C)) (Y := TopCat.of A) e).mp hHcover
  have hχA : eulerChar k (TopCat.of A) = (d : ℤ) * eulerChar k (TopCat.of Kset) :=
    (eulerChar_eq_of_homeomorph k
      (X := TopCat.of ↥(g ⁻¹' C)) (Y := TopCat.of A) e).symm.trans hχcover
  let L : J → Set ℂ := fun a => closure (O a)
  have hL (a : J) : IsClosedTopologicalDisc (L a) := by
    obtain ⟨_, _, _, _, hdisc, _, _⟩ := hO a
    exact hdisc
  have hLM (a : J) : L a ⊆ M := by
    obtain ⟨_, _, _, hsub, _, _, _⟩ := hO a
    intro z hz
    exact ⟨(hsub hz).1, subset_closure (hsub hz).2⟩
  have hInt (a : J) : interior (L a) = O a := by
    obtain ⟨_, _, _, _, _, hInt, _⟩ := hO a
    exact hInt
  have hAeq : M \ ⋃ a : J, interior (L a) = A := by
    simp_rw [hInt]
    exact hcoreEq.symm
  have hHcore : finiteHomologyType k (TopCat.of ↥(M \ ⋃ a : J, interior (L a))) := by
    rw [hAeq]
    exact hHA
  obtain ⟨hHM, hχM⟩ := finite_plane_disc_euler_restoration k M L hL hOD hLM hHcore
  rw [hAeq] at hχM
  have hRound (y : I) : IsClosedTopologicalDisc (closedBall (y : ℂ) (r y)) :=
    isClosedTopologicalDisc_closedBall (y : ℂ) (hr y)
  obtain ⟨_, hχKraw⟩ := jordan_closure_disc_excision_euler_characteristic k hΩ hΩconn hΩc
    b hB hBD hΩfront (fun y : I => closedBall (y : ℂ) (r y)) hRound hdis hrΩ
  have hRoundInt (y : I) : interior (closedBall (y : ℂ) (r y)) = ball (y : ℂ) (r y) :=
    interior_closedBall _ (hr y).ne'
  have hRoundEq : (closure Ω \ ⋃ y : I, interior (closedBall (y : ℂ) (r y))) = Kset :=
    congrArg (fun T : Set ℂ => closure Ω \ T) (iUnion_congr hRoundInt)
  rw [hRoundEq] at hχKraw
  have hχK := hχKraw
  refine ⟨s, d, hs, hd, hdegree, hJfinite, hHM, ?_⟩
  change eulerChar k (TopCat.of M) =
    (d : ℤ) * (eulerChar k (TopCat.of ↥(closure Ω)) - (s.card : ℤ)) + (Nat.card J : ℤ)
  have hIcard : Fintype.card I = s.card := by simp [I]
  rw [hχM, hχA, hχK, hIcard, Nat.card_eq_fintype_card]

end MCWDClassification
