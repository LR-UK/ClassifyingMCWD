module
public import MCWDClassification.ContractingGlobalConvergence
public import MCWDClassification.PreferredLiftClassification

@[expose] public section
noncomputable section
namespace MCWDClassification

/-- The forward implication of Corollary 4.2, using the preferred lift
constructed in Lemma 2.6 and the contracting branch of Lemma 4.1. -/
theorem HyperbolicSystem.globallyContracting_of_infinitesimallyContracting
    (F : HyperbolicSystem) (hF : F.InfinitesimallyContracting) :
    F.GloballyContracting := by
  obtain ⟨L⟩ := nonempty_preferredDiscLift F (Classical.choice inferInstance)
  exact L.globallyContracting_of_infinitesimallyContracting hF

/-- Both global-contraction conclusions in the contracting branch of
Lemma 4.1, with the lift classification transferred by Proposition 3.3. -/
theorem PreferredDiscLift.globallyContracting_pair
    {F : HyperbolicSystem} {z : F.U 0} (L : PreferredDiscLift F z)
    (hF : F.InfinitesimallyContracting) :
    F.GloballyContracting ∧ L.toSystem.GloballyContracting :=
  ⟨F.globallyContracting_of_infinitesimallyContracting hF,
    L.toSystem.globallyContracting_of_infinitesimallyContracting
      (L.infinitesimallyContracting_iff.mpr hF)⟩

end MCWDClassification
