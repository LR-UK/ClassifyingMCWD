module
public import MCWDClassification.Prop52FuchsianCyclicCentralizer
public import MCWDClassification.Prop52MinimizingPrimitiveGenerator

@[expose] public section
open Set Function AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData

/-- A deck map commuting with the SAME displacement-minimizing generator
is one of its integral powers. Cyclicity comes from the checked Fuchsian
centralizer and primitivity from the author's actual minimum. -/
theorem commuting_deck_is_minimizing_generator_power
    {F : HyperbolicSystem} {z : F.U 0} {P : PreferredDiscLift F z}
    {G : ℕ → unitDisc → unitDisc} {H : ClosedSubgroup DiscAut}
    {c : C(unitDisc, ℂ)} {A : AnnularCoordinateData P G H c}
    (C : Prop52FullCoordinateData A) (n : ℕ)
    (δ : discDeckGroup (P.cover (n+A.cutoff)))
    (hc : Commute (C.generator n).val δ.val) :
    ∃ k : ℤ, δ = (C.generator n)^k := by
  let p := P.cover (n+A.cutoff)
  let γ := C.generator n
  obtain ⟨K,hK,hcyc⟩ := prop52_fuchsian_centralizer_cyclic (discDeckClosedSubgroup p)
    ⟨discDeckGroup_discrete p,discDeckGroup_torsionFree p⟩ γ (C.generator_ne n)
  have hmem (g : DiscAut) : g ∈ K ↔ g ∈ discDeckGroup p ∧ Commute γ.val g := by
    change g ∈ (K : Set DiscAut) ↔ _
    rw [hK]
    rfl
  have hKp : K.toSubgroup ≤ discDeckGroup p := fun g hg => ((hmem g).mp hg).1
  let ι : K →* discDeckGroup p := Subgroup.inclusion hKp
  let γK : K := ⟨γ.val,(hmem γ.val).mpr ⟨γ.property,Commute.refl _⟩⟩
  let δK : K := ⟨δ.val,(hmem δ.val).mpr ⟨δ.property,hc⟩⟩
  let : IsCyclic K := hcyc
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨j,hj⟩ := hg γK
  obtain ⟨k,hk⟩ := hg δK
  have hroot : (ι g)^j = C.generator n := by
    have hh := congrArg ι hj
    exact (map_zpow ι g j).symm.trans (hh.trans (show ι γK = C.generator n from Subtype.ext rfl))
  have hδ : (ι g)^k = δ := by
    have hh := congrArg ι hk
    exact (map_zpow ι g k).symm.trans (hh.trans (show ι δK = δ from Subtype.ext rfl))
  rcases C.generator_zpow_root_exponent n (ι g) j hroot with hj1 | hjm
  · have heq : ι g = C.generator n := by simpa only [hj1,zpow_one] using hroot
    exact ⟨k,by rw [←heq]; exact hδ.symm⟩
  · have heq : ι g = (C.generator n)⁻¹ := by
      apply inv_eq_iff_eq_inv.mp
      simpa only [hjm,zpow_neg_one] using hroot
    refine ⟨-k,?_⟩
    rw [←hδ,heq,inv_zpow,zpow_neg]
end MCWDClassification.PreferredDiscLift.Prop52FullCoordinateData
