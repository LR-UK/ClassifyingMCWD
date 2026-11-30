module
/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
/- The original Betti-number definition and isomorphism invariance,
qinz1yang/differential-geometry at bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Apache-2.0. Definitions use actual Mathlib singular homology. -/
public import MCWDClassification.External.DifferentialGeometry.Topology.Homology.EulerCharacteristic
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology
namespace DifferentialGeometry.Homology
universe u
noncomputable def bettiNumber (k : Type u) [Field k] (X : TopCat.{u}) (n : ℕ) : ℕ :=
  Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)

theorem bettiNumber_eq_of_isIso (k : Type u) [Field k] {X Y : TopCat.{u}}
    (n : ℕ) (f : X ⟶ Y)
    [IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f)] :
    bettiNumber k X n = bettiNumber k Y n :=
  (asIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
      f)).toLinearEquiv.finrank_eq

end DifferentialGeometry.Homology
#print axioms DifferentialGeometry.Homology.bettiNumber
#print axioms DifferentialGeometry.Homology.bettiNumber_eq_of_isIso
