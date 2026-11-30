module
public import TauCeti.Topology.Circle.Arc
public import Mathlib.Topology.Path
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- A genuine path contained in a proper circle subset supplies a literal
angular join between its ORIGINAL endpoints, staying in that same range and
using less than one full turn. The bound is derived from the existing closed
circle-arc classification, not from path connectedness alone. -/
theorem circle_path_exists_short_angular_join {x y : Circle} (q : Path x y)
    (hproper : Set.range q ≠ univ) :
    ∃ α β : ℝ,Circle.exp α = x ∧ Circle.exp β = y ∧ |β-α| < 2*Real.pi ∧
      ∀ t ∈ Icc (0 : ℝ) 1,Circle.exp (α+(β-α)*t) ∈ Set.range q := by
  have hK : IsCompact (Set.range q) := isCompact_range q.continuous
  have hc : IsConnected (Set.range q) := isConnected_range q.continuous
  obtain ⟨a,b,hab,hw,hT⟩ := TauCeti.exists_eq_circleExp_image_Icc hK.isClosed hc.isPreconnected hc.nonempty hproper
  have hx : x ∈ Circle.exp '' Icc a b := hT ▸ (show x ∈ Set.range q from ⟨0,q.source⟩)
  have hy : y ∈ Circle.exp '' Icc a b := hT ▸ (show y ∈ Set.range q from ⟨1,q.target⟩)
  obtain ⟨α,hα,hαx⟩ := hx
  obtain ⟨β,hβ,hβy⟩ := hy
  refine ⟨α,β,hαx,hβy,?_,?_⟩
  · rw [abs_lt]
    constructor <;> linarith [hα.1,hα.2,hβ.1,hβ.2]
  · intro t ht
    rw [hT]
    refine ⟨α+(β-α)*t,?_,rfl⟩
    have hh : (1-t)*α+t*β ∈ Icc a b :=
      convex_Icc a b hα hβ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    convert hh using 1; ring
end MCWDClassification
