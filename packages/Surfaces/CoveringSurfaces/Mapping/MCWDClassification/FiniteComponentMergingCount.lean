module
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- Actual component merging gives a STRICT finite count decrease. The
map is CONSTRUCTED from actual component representatives, proved onto by
old-component coverage, and proved noninjective by the actual merged pair.
No cardinal/counting conclusion is supplied as a premise. -/
theorem finite_component_count_increase_of_merging
    {X : Type*} [TopologicalSpace X] {V U : Set X} (hVU : V ⊆ U)
    (hfinite : (connectedComponentIn V '' V).Finite)
    (hcover : ∀ p ∈ U,∃ x,x ∈ V ∧ connectedComponentIn U x = connectedComponentIn U p)
    (hmerge : ∃ x y,x ∈ V ∧ y ∈ V ∧ connectedComponentIn U x = connectedComponentIn U y ∧
      connectedComponentIn V x ≠ connectedComponentIn V y) :
    (connectedComponentIn U '' U).Finite ∧
      (connectedComponentIn U '' U).ncard + 1 ≤ (connectedComponentIn V '' V).ncard := by
  classical
  let F := connectedComponentIn V '' V
  let H := connectedComponentIn U '' U
  have hrep (R : F) : ∃ x,x ∈ V ∧ connectedComponentIn V x = R.val := R.property
  choose a ha hea using hrep
  let f : F → H := fun R => ⟨connectedComponentIn U (a R),⟨a R,hVU (ha R),rfl⟩⟩
  have hspec (x : X) (hx : x ∈ V) :
      (f ⟨connectedComponentIn V x,⟨x,hx,rfl⟩⟩).val = connectedComponentIn U x := by
    let R : F := ⟨connectedComponentIn V x,⟨x,hx,rfl⟩⟩
    have hxR : x ∈ connectedComponentIn V (a R) := (hea R).symm ▸ mem_connectedComponentIn hx
    exact connectedComponentIn_eq (connectedComponentIn_mono (a R) hVU hxR)
  have hsurj : Surjective f := by
    intro R
    obtain ⟨p,hp,hpR⟩ := R.property
    obtain ⟨x,hx,hxp⟩ := hcover p hp
    refine ⟨⟨connectedComponentIn V x,⟨x,hx,rfl⟩⟩,Subtype.ext ?_⟩
    exact (hspec x hx).trans (hxp.trans hpR)
  have hnotinj : ¬ Injective f := by
    intro hi
    obtain ⟨x,y,hx,hy,hxy,hne⟩ := hmerge
    have heq : f ⟨connectedComponentIn V x,⟨x,hx,rfl⟩⟩ =
        f ⟨connectedComponentIn V y,⟨y,hy,rfl⟩⟩ :=
      Subtype.ext ((hspec x hx).trans (hxy.trans (hspec y hy).symm))
    exact hne (congrArg Subtype.val (hi heq))
  let : Fintype F := hfinite.fintype
  let : Fintype H := Fintype.ofSurjective f hsurj
  have hlt := Fintype.card_lt_of_surjective_not_injective f hsurj hnotinj
  have hn : H.ncard < F.ncard := by simpa only [Set.fintypeCard_eq_ncard] using hlt
  exact ⟨Set.toFinite H,hn⟩

end MCWDClassification
