module
public import MCWDClassification.ProperHolomorphicCompactEuler
public import MCWDClassification.FiniteFibreDegreeRamification

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace MCWDClassification
open DifferentialGeometry.Homology

/-- Compact Riemann–Hurwitz for the actual full preimage of a relatively
compact Jordan-bordered plane region with regular frontier. Its degree
is the genuine weighted analytic degree; the correction is the actual
extended total ramification, proved finite. Finite source homology is a
conclusion. No connectivity/Euler formula is assumed for the source. -/
theorem proper_holomorphic_compact_riemann_hurwitz
    (k : Type) [Field k] {f : ℂ → ℂ} (U V : TopologicalSpace.Opens ℂ)
    [Nonempty U] [PreconnectedSpace V] (hm : MapsTo f U V)
    (hf : DifferentiableOn ℂ f U) (hp : IsProperMap (hm.restrict f U V))
    (ho : IsOpenMap (hm.restrict f U V)) (Ω : Set ℂ) (hΩ : IsOpen Ω)
    (hΩconn : IsConnected Ω) (hΩc : IsCompact (closure Ω)) (hΩV : closure Ω ⊆ V)
    (b : Finset (Set ℂ)) (hB : ∀ C ∈ b, TauCeti.IsJordanCurve C)
    (hBD : ∀ C ∈ b, ∀ D ∈ b, C ≠ D → Disjoint C D)
    (hΩfront : frontier Ω = ⋃ C ∈ b, C)
    (hreg : ∀ z ∈ U, f z ∈ frontier Ω → deriv f z ≠ 0) :
    ∃ d r : ℕ, 0 < d ∧
      (∀ y : V, fibreMultiplicity f U y = (d : ℕ∞)) ∧
      finiteHomologyType k (TopCat.of ↥(closure Ω)) ∧
      finiteHomologyType k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) ∧
      totalRamification f ((U : Set ℂ) ∩ f ⁻¹' closure Ω) = (r : ℕ∞) ∧
      eulerChar k (TopCat.of ↥((U : Set ℂ) ∩ f ⁻¹' closure Ω)) =
        (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) - (r : ℤ) := by
  classical
  obtain ⟨s, d, hs, hd, hdegree, hJfinite, hH, hχ⟩ :=
    proper_holomorphic_compact_euler_disc_count k U V hm hf hp ho Ω hΩ hΩconn hΩc hΩV
      b hB hBD hΩfront hreg
  let M := (U : Set ℂ) ∩ f ⁻¹' closure Ω
  have hscl : (s : Set ℂ) ⊆ closure Ω := by rw [hs]; exact inter_subset_left
  have hfin (y : ↥(s : Set ℂ)) : ((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)}).Finite :=
    plane_fibre_finite_of_proper_open U V hm hf hp ho ⟨y, hΩV (hscl y.property)⟩
  have hdeg (y : ↥(s : Set ℂ)) : fibreMultiplicity f U y = (d : ℕ∞) :=
    hdegree ⟨y, hΩV (hscl y.property)⟩
  have hsub : (U : Set ℂ) ∩ f ⁻¹' (s : Set ℂ) ⊆ M :=
    fun _ hz => ⟨hz.1, hscl hz.2⟩
  have hzero : ∀ z ∈ M, f z ∉ (s : Set ℂ) → ramificationMultiplicity f z = 0 := by
    intro z hz hzS
    apply (ramificationMultiplicity_eq_zero ((hf.analyticOnNhd U.isOpen) z hz.1)).mpr
    intro hcrit
    apply hzS
    rw [hs]
    exact ⟨hz.2, ⟨z, ⟨hz.1, hcrit⟩, rfl⟩⟩
  obtain ⟨r, hr, hcount⟩ := finite_fibre_degree_ramification_defect s d
    (hf.analyticOnNhd U.isOpen) hfin hdeg hsub inter_subset_left hzero
  refine ⟨d, r, hd, hdegree,
    finiteHomologyType_jordan_closure k hΩ hΩconn hΩc b hB hBD hΩfront, hH, hr, ?_⟩
  rw [hχ]
  calc
    _ = (d : ℤ) * eulerChar k (TopCat.of ↥(closure Ω)) +
        ((Nat.card (Σ y : ↥(s : Set ℂ), ↥((U : Set ℂ) ∩ f ⁻¹' {(y : ℂ)})) : ℤ) -
          (s.card : ℤ) * (d : ℤ)) := by ring
    _ = _ := by omega

end MCWDClassification
