module
public import MCWDClassification.FiniteCurvedPolarSectors
public import MCWDClassification.OpenFamilyComponentRange
@[expose] public section
noncomputable section
open Set Function Metric Schoenflies
namespace MCWDClassification

/-- The finite consecutive-label gaps are exactly the connected components
of the actual curved branch complement. Component recognition reuses the
already checked open-family theorem; no component identification is input. -/
theorem finite_curved_polar_sector_components
    {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 < r)
    (d : ι → Ioo (0 : ℝ) r → Plane) (hc : ∀ i,Continuous (d i))
    (hd : ∀ i ρ,Plane.IsDirection (d i ρ)) (hi : ∀ ρ,Injective (fun i => d i ρ))
    (h2 : ∃ i j : ι,i ≠ j) :
    ∃ P : Set (ι × ι),P.Finite ∧
      (∀ ij,ij ∈ P ↔ ∀ ρ,Plane.IsSectorPair (range (fun k => d k ρ)) (d ij.1 ρ) (d ij.2 ρ)) ∧
      (∀ ij ∈ P,IsOpen (curvedPolarGap r (d ij.1) (d ij.2)) ∧
        IsConnected (curvedPolarGap r (d ij.1) (d ij.2)) ∧
        ∀ z ∈ curvedPolarGap r (d ij.1) (d ij.2),
          connectedComponentIn (ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d)) z =
            curvedPolarGap r (d ij.1) (d ij.2)) ∧
      (∀ ij ∈ P,∀ kl ∈ P,ij ≠ kl →
        Disjoint (curvedPolarGap r (d ij.1) (d ij.2)) (curvedPolarGap r (d kl.1) (d kl.2))) ∧
      (⋃ ij ∈ P,curvedPolarGap r (d ij.1) (d ij.2)) =
        ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d) := by
  obtain ⟨P,hfin,hP,htop,hdis,hcover⟩ := finite_curved_polar_sector_partition hr d hc hd hi h2
  let A : P → Set Plane := fun ij => curvedPolarGap r (d ij.val.1) (d ij.val.2)
  have hAo (ij : P) := (htop ij.val ij.property).1
  have hAc (ij : P) := (htop ij.val ij.property).2
  have hAd : Pairwise (fun ij kl : P => Disjoint (A ij) (A kl)) := by
    intro ij kl hne
    exact hdis ij.val ij.property kl.val kl.property (fun he => hne (Subtype.ext he))
  have hAcover : (⋃ ij : P,A ij) = ball (0 : Plane) r \ ({0} ∪ curvedPolarBranches r d) := by
    rw [←hcover]
    ext z
    constructor
    · intro hz
      obtain ⟨ij,hz'⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨ij.val,ij.property,hz'⟩
    · intro hz
      obtain ⟨ij,hij,hz'⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨⟨ij,hij⟩,hz'⟩
  refine ⟨P,hfin,hP,?_,hdis,hcover⟩
  intro ij hij
  refine ⟨(htop ij hij).1,(htop ij hij).2,?_⟩
  intro z hz
  rw [←hAcover]
  exact component_iUnion_disjoint_open_family A hAo hAc hAd ⟨ij,hij⟩ hz
end MCWDClassification
