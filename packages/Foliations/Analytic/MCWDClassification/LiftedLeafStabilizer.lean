module
public import MCWDClassification.DeckOrbitQuotient
public import MCWDClassification.LevelComponents

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- Deck transformations preserving a specified lifted region. This is a
subgroup of the ambient deck group, not the full deck group in general. -/
def discRegionStabilizer (p : DiscCover M) (V : Set unitDisc) :
    Subgroup (discDeckGroup p) where
  carrier := {γ | γ.val.val '' V = V}
  one_mem' := by change (fun x : unitDisc => x) '' V = V; exact image_id V
  mul_mem' := by
    intro γ δ hγ hδ
    change (fun x => γ.val.val (δ.val.val x)) '' V = V
    rw [← image_image, hδ, hγ]
  inv_mem' := by
    intro γ hγ
    change γ.val.val.symm '' V = V
    calc
      γ.val.val.symm '' V = γ.val.val.symm '' (γ.val.val '' V) := by rw [hγ]
      _ = V := by
        simp only [image_image, Homeomorph.symm_apply_apply]
        exact image_id V

/-- Deck transformations permute the connected leaves of a lifted scalar
coordinate, because the coordinate descends to the surface. -/
theorem image_lifted_levelComponent {Z : Type*} (p : DiscCover M) (u : M → Z)
    (γ : discDeckGroup p) (a : unitDisc) :
    γ.val.val '' levelComponent (u ∘ p.projection) a =
      levelComponent (u ∘ p.projection) (γ.val.val a) := by
  apply image_levelComponent_homeomorph (u ∘ p.projection) (u ∘ p.projection) γ.val.val
  intro x
  simp only [comp_apply, γ.property x]

/-- Two points of one lifted leaf lie in the same covering fibre exactly
when a deck transformation preserving that leaf carries one to the other.
This identifies the subgroup whose periods enter the annular quotient. -/
theorem lifted_leaf_fibre_iff_stabilizer_orbit
    {Z : Type*} (p : DiscCover M) (u : M → Z) (a b c : unitDisc)
    (hb : b ∈ levelComponent (u ∘ p.projection) a)
    (hc : c ∈ levelComponent (u ∘ p.projection) a) :
    p.projection b = p.projection c ↔
      ∃ γ : discRegionStabilizer p (levelComponent (u ∘ p.projection) a),
        γ.val.val.val b = c := by
  constructor
  · intro hbc
    obtain ⟨γ, hγ⟩ := exists_discDeckGroup_element p b c hbc
    have hstab : γ ∈ discRegionStabilizer p (levelComponent (u ∘ p.projection) a) := by
      change γ.val.val '' levelComponent (u ∘ p.projection) a =
        levelComponent (u ∘ p.projection) a
      calc
        γ.val.val '' levelComponent (u ∘ p.projection) a =
            γ.val.val '' levelComponent (u ∘ p.projection) b := by
          rw [levelComponent_eq_of_mem (u ∘ p.projection) hb]
        _ = levelComponent (u ∘ p.projection) (γ.val.val b) :=
          image_lifted_levelComponent p u γ b
        _ = levelComponent (u ∘ p.projection) a := by
          rw [hγ]
          exact (levelComponent_eq_of_mem (u ∘ p.projection) hc).symm
    exact ⟨⟨γ, hstab⟩, hγ⟩
  · rintro ⟨γ, hγ⟩
    have h := γ.val.property b
    rw [hγ] at h
    exact h.symm

/-- On a connected component of the preimage of a surface region, the
covering fibres are precisely the orbits of its stabilizer. In particular,
this applies to the lifted open band used in the annulus construction. -/
theorem lifted_region_component_fibre_iff_stabilizer_orbit
    (p : DiscCover M) (A : Set M) (a b c : unitDisc)
    (ha : p.projection a ∈ A)
    (hb : b ∈ connectedComponentIn (p.projection ⁻¹' A) a)
    (hc : c ∈ connectedComponentIn (p.projection ⁻¹' A) a) :
    p.projection b = p.projection c ↔
      ∃ γ : discRegionStabilizer p (connectedComponentIn (p.projection ⁻¹' A) a),
        γ.val.val.val b = c := by
  have hset : {x : unitDisc | (p.projection x ∈ A) = (p.projection a ∈ A)} =
      p.projection ⁻¹' A := by
    ext x
    change ((p.projection x ∈ A) = (p.projection a ∈ A)) ↔ p.projection x ∈ A
    constructor
    · intro h; exact h.symm ▸ ha
    · intro hx; exact propext ⟨fun _ => ha, fun _ => hx⟩
  have hL : levelComponent ((fun y => y ∈ A) ∘ p.projection) a =
      connectedComponentIn (p.projection ⁻¹' A) a := by
    unfold levelComponent
    change connectedComponentIn {x : unitDisc | (p.projection x ∈ A) = (p.projection a ∈ A)} a = _
    rw [hset]
  rw [← hL] at hb hc ⊢
  exact lifted_leaf_fibre_iff_stabilizer_orbit p (fun y => y ∈ A) a b c hb hc

end MCWDClassification
