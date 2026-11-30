module
public import MCWDClassification.FiniteCoveringLoopReturn

@[expose] public section
open Set Function
noncomputable section
namespace MCWDClassification
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The returning lift is a loop on the covering space, and its projected
homotopy class is the positive power of the prescribed base loop. This
retains the projection identity, rather than only the return of the fibre
permutation. -/
theorem finite_covering_exists_closed_lift
    (p : X → Y) (hc : IsCoveringMap p) (y : Y)
    (hf : (p ⁻¹' {y}).Finite) (γ : FundamentalGroup Y y) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : p ⁻¹' {y},
      ∃ δ : FundamentalGroup X a.val,
        Path.Homotopic.Quotient.map δ ⟨p, hc.continuous⟩ =
          Path.Homotopic.Quotient.cast (γ ^ n) (mem_singleton_iff.mp a.property) (mem_singleton_iff.mp a.property) := by
  obtain ⟨n, hn, hr⟩ := finite_covering_loop_return p hc y hf γ
  refine ⟨n, hn, ?_⟩
  intro a
  have he : a.val = (hc.monodromy (γ ^ n) a).val :=
    (congrArg Subtype.val (hr a)).symm
  refine ⟨(hc.liftPathQuotient (γ ^ n) a).cast rfl he, ?_⟩
  rw [Path.Homotopic.Quotient.map_cast, hc.map_liftPathQuotient]
  exact Path.Homotopic.Quotient.cast_cast ..

/-- Proper coverings have closed lifts of positive powers of every loop.
The geometric simplicity of a lifted circle is not asserted here. -/
theorem proper_covering_exists_closed_lift
    (p : X → Y) (hc : IsCoveringMap p) (hp : IsProperMap p)
    (y : Y) (γ : FundamentalGroup Y y) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : p ⁻¹' {y},
      ∃ δ : FundamentalGroup X a.val,
        Path.Homotopic.Quotient.map δ ⟨p, hc.continuous⟩ =
          Path.Homotopic.Quotient.cast (γ ^ n) (mem_singleton_iff.mp a.property) (mem_singleton_iff.mp a.property) :=
  finite_covering_exists_closed_lift p hc y
    (finite_fibres_of_proper_localHomeomorph p hp hc.isLocalHomeomorph y) γ

end MCWDClassification
