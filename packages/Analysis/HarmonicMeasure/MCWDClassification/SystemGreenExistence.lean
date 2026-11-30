module
public import MCWDClassification.PositiveHarmonicGreenExistence

@[expose] public section
open Set RiemannDynamics
namespace MCWDClassification

/-- The positive-boundary part of Proposition 5.4 (update2 lines 1373--1379).
The positive nonconstant harmonic sequence is supplied by Theorem 5.1;
Green existence is proved, rather than assumed as a potential-theory axiom. -/
theorem HyperbolicSystem.hasGreenFunction_of_thin_noncontracting
    (F : HyperbolicSystem) (hF : ¬ F.InfinitesimallyContracting)
    (hthin : F.EssentiallyThin) (n : ℕ) (p : F.U n) :
    HasGreenFunction p := by
  obtain ⟨_, _, _, _, u, _, hu, _⟩ := theorem_5_1 F hF hthin
  exact hasGreenFunction_of_positive_nonconstant_harmonic (u n)
    (hu n).1 (hu n).2.1 (hu n).2.2.2.1 p

end MCWDClassification
