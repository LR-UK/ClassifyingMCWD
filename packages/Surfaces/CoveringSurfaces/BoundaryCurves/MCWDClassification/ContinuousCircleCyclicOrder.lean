module
public import Schoenflies.SkeletonSectors
public import Mathlib.Topology.Connected.Clopen
@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- The existing determinant definition of cyclic order is open even when
ALL three actual direction points move. -/
theorem isOpen_moving_arcCCW
    {X : Type*} [TopologicalSpace X] (u v w : X → Schoenflies.Plane)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    IsOpen {x | v x ∈ Schoenflies.Plane.arcCCW (u x) (w x)} := by
  have hc (a b : X → Schoenflies.Plane) (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun x => Schoenflies.Plane.det (a x) (b x)) := by
    exact (((PiLp.continuous_apply _ _ 0).comp ha).mul
      ((PiLp.continuous_apply _ _ 1).comp hb)).sub
      (((PiLp.continuous_apply _ _ 1).comp ha).mul
      ((PiLp.continuous_apply _ _ 0).comp hb))
  have h1 := isOpen_lt (continuous_const (y := (0 : ℝ))) (hc u v hu hv)
  have h2 := isOpen_lt (continuous_const (y := (0 : ℝ))) (hc v w hv hw)
  have h3 := isOpen_lt (continuous_const (y := (0 : ℝ))) (hc w u hw hu)
  exact (h1.inter h2).union ((h2.inter h3).union (h3.inter h1))

/-- Actual distinct moving circle points preserve their cyclic order on
any connected parameter space. No limit directions or tangent separation
are used. -/
theorem continuous_distinct_directions_cyclic_order
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (u v w : X → Schoenflies.Plane)
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hdu : ∀ x,Schoenflies.Plane.IsDirection (u x))
    (hdv : ∀ x,Schoenflies.Plane.IsDirection (v x))
    (hdw : ∀ x,Schoenflies.Plane.IsDirection (w x))
    (huv : ∀ x,u x ≠ v x) (huw : ∀ x,u x ≠ w x) (hvw : ∀ x,v x ≠ w x)
    (x y : X) :
    v x ∈ Schoenflies.Plane.arcCCW (u x) (w x) ↔
      v y ∈ Schoenflies.Plane.arcCCW (u y) (w y) := by
  let A := {x | v x ∈ Schoenflies.Plane.arcCCW (u x) (w x)}
  have ho : IsOpen A := isOpen_moving_arcCCW u v w hu hv hw
  have hcompl : Aᶜ = {x | v x ∈ Schoenflies.Plane.arcCCW (w x) (u x)} := by
    ext z
    constructor
    · exact Schoenflies.Plane.mem_arcCCW_rev_of_notMem (hdu z) (hdw z) (huw z)
        (hdv z) (huv z).symm (hvw z)
    · intro hz hbad
      exact Schoenflies.Plane.notMem_arcCCW_swap hbad
        (Schoenflies.Plane.mem_arcCCW_rotate.mp hz)
  have hcl : IsClopen A := ⟨isOpen_compl_iff.mp (by
    rw [hcompl]
    exact isOpen_moving_arcCCW w v u hw hv hu),ho⟩
  constructor
  · intro hx
    have hA : A = univ := hcl.eq_univ ⟨x,hx⟩
    change y ∈ A
    rw [hA]
    trivial
  · intro hy
    have hA : A = univ := hcl.eq_univ ⟨y,hy⟩
    change x ∈ A
    rw [hA]
    trivial

/-- The consecutive ORIGINAL label pairs are independent of radius for a
continuous collision-free family of actual circle directions. -/
theorem continuous_distinct_directions_sector_pairs
    {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (d : ι → X → Schoenflies.Plane) (hc : ∀ i,Continuous (d i))
    (hd : ∀ i x,Schoenflies.Plane.IsDirection (d i x))
    (hi : ∀ x,Injective (fun i => d i x)) (i j : ι) (x y : X) :
    Schoenflies.Plane.IsSectorPair (range (fun k => d k x)) (d i x) (d j x) ↔
      Schoenflies.Plane.IsSectorPair (range (fun k => d k y)) (d i y) (d j y) := by
  have hforward (x y : X)
      (hp : Schoenflies.Plane.IsSectorPair (range (fun k => d k x)) (d i x) (d j x)) :
      Schoenflies.Plane.IsSectorPair (range (fun k => d k y)) (d i y) (d j y) := by
    have hij : i ≠ j := fun h => hp.2.2.1 (congrArg (fun k => d k x) h)
    refine ⟨mem_range_self i,mem_range_self j,(hi y).ne hij,?_⟩
    rintro v ⟨k,rfl⟩ hv
    by_cases hki : k = i
    · subst k
      exact Schoenflies.Plane.left_notMem_arcCCW _ _ hv
    by_cases hkj : k = j
    · subst k
      exact Schoenflies.Plane.right_notMem_arcCCW _ _ hv
    have hsame := continuous_distinct_directions_cyclic_order
      (d i) (d k) (d j) (hc i) (hc k) (hc j) (hd i) (hd k) (hd j)
      (fun z => (hi z).ne (Ne.symm hki)) (fun z => (hi z).ne hij)
      (fun z => (hi z).ne hkj) x y
    exact hp.2.2.2 _ (mem_range_self k) (hsame.mpr hv)
  exact ⟨hforward x y,hforward y x⟩
end MCWDClassification
