module
public import MCWDClassification.External.WanderingDynamics.TriangleStepReference

@[expose] public section

open Set

namespace WanderingDynamics

set_option autoImplicit false

/-- The forward-invariant compact subsets used in the boundary addendum. -/
structure InvariantCompacts (Φ : MarkedHolomorphicSystem) where
  compactSet : ℕ → Set ℂ
  isCompact : ∀ n, IsCompact (compactSet n)
  subset_model : ∀ n, compactSet n ⊆ Φ.compactSet n
  maps_compact : ∀ n z (hz : z ∈ compactSet n),
    Φ.map n ⟨z, Φ.compact_subset_domain n (subset_model n hz)⟩ ∈ compactSet (n + 1)

namespace InvariantCompacts

variable {Φ : MarkedHolomorphicSystem} {k : ℕ} {T : FiniteTriangle Φ k}

theorem mapsTo_eval (K : InvariantCompacts Φ) (n : ℕ) :
    MapsTo (Φ.eval n) (K.compactSet n) (K.compactSet (n + 1)) := by
  intro z hz
  rw [Φ.eval_apply n z (Φ.compact_subset_domain n (K.subset_model n hz))]
  exact K.maps_compact n z hz

/-- The image of the invariant compact set in a finite conjugacy state. -/
def currentSet (K : InvariantCompacts Φ) (S : TriangleState T) (n : ℕ) : Set ℂ :=
  S.coordinateAt n '' K.compactSet n

theorem isCompact_currentSet (K : InvariantCompacts Φ) (S : TriangleState T) (n : ℕ) :
    IsCompact (K.currentSet S n) :=
  (K.isCompact n).image (S.coordinateAt n).continuous

theorem currentSet_subset_modelImage
    (K : InvariantCompacts Φ) (S : TriangleState T) (n : ℕ) :
    K.currentSet S n ⊆ S.coordinateAt n '' Φ.compactSet n :=
  image_mono (K.subset_model n)

theorem currentSet_terminal (K : InvariantCompacts Φ) (S : TriangleState T) :
    K.currentSet S k = K.compactSet k := by
  simp only [currentSet, S.coordinateAt_terminal, Homeomorph.refl_apply, image_id]

theorem mapsTo_currentSet (K : InvariantCompacts Φ) (S : TriangleState T) (n : Fin k) :
    MapsTo (T.currentEval n) (K.currentSet S n) (K.currentSet S ((n : ℕ) + 1)) := by
  simp only [currentSet, S.coordinateAt_castSucc n, S.coordinateAt_succ n]
  rintro z ⟨a, ha, rfl⟩
  exact ⟨Φ.eval n a, K.mapsTo_eval n ha,
    (S.conjugacy n a (K.subset_model n ha)).eq_of_nhds.symm⟩

theorem currentSet_subset_domain (K : InvariantCompacts Φ) (S : TriangleState T) (n : Fin k) :
    K.currentSet S n ⊆ (T.neighborhood n).carrier := by
  apply (K.currentSet_subset_modelImage S n).trans
  simpa only [S.coordinateAt_castSucc n] using S.current_image_subset_domain n

end InvariantCompacts
end WanderingDynamics
