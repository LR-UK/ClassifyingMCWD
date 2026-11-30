module
public import MCWDClassification.TwoConnectedCompactCoreModels
public import MCWDClassification.PuncturedClosedDiscLoopCommutation

@[expose] public section
noncomputable section
open Set Function
namespace MCWDClassification

/-- The actual closure of a two-boundary Jordan domain has commuting loop classes. -/
theorem two_boundary_jordan_core_fundamentalGroup_commute
    {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hUk : IsCompact (closure U)) (s : Finset (Set ℂ))
    (hJ : ∀ C ∈ s, TauCeti.IsJordanCurve C)
    (hdis : ∀ C ∈ s, ∀ D ∈ s, C ≠ D → Disjoint C D)
    (hfront : frontier U = ⋃ C ∈ s, C) (hcard : s.card = 2)
    (x : closure U) (a b : FundamentalGroup (closure U) x) : Commute a b := by
  obtain ⟨P, p, hP, hp, e, _⟩ :=
    two_boundary_jordan_core_puncture_model hU hUc hUk s hJ hdis hfront hcard
  exact fundamentalGroup_commute_of_homotopyEquiv e
    (hP.punctured_fundamentalGroup_commute hp) x a b

/-- Two arbitrary loops fit inside one of the actual cofinal two-boundary
 compact cores, so their classes commute in the original plane domain. -/
theorem two_connected_plane_fundamentalGroup_commute
    {G : Set ℂ} (hG : IsOpen G) (hGc : IsConnected G)
    (hGtwo : sphereConnectivity G = 2) (x : G)
    (a b : FundamentalGroup G x) : Commute a b := by
  obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨β, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  let Q : Set ℂ := range (fun t => (α t : ℂ)) ∪ range (fun t => (β t : ℂ))
  have hQ : IsCompact Q :=
    (isCompact_range (continuous_subtype_val.comp α.continuous)).union
      (isCompact_range (continuous_subtype_val.comp β.continuous))
  have hQG : Q ⊆ G := by
    rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact (α t).property
    · exact (β t).property
  obtain ⟨U, s, ho, hc, hk, hUG, hQU, hs, hJ, hd, hf, _⟩ :=
    exists_two_boundary_jordan_core_containing_compact hG hGc hGtwo hQ hQG
  have hα (t) : (α t : ℂ) ∈ closure U := subset_closure (hQU (Or.inl ⟨t, rfl⟩))
  have hβ (t) : (β t : ℂ) ∈ closure U := subset_closure (hQU (Or.inr ⟨t, rfl⟩))
  have hx : (x : ℂ) ∈ closure U := by simpa only [α.source] using hα 0
  let y : closure U := ⟨x, hx⟩
  let α' : Path y y :=
    { toFun := fun t => ⟨α t, hα t⟩
      continuous_toFun := (continuous_subtype_val.comp α.continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        change (α 0 : ℂ) = (x : ℂ)
        exact congrArg Subtype.val α.source
      target' := by
        apply Subtype.ext
        change (α 1 : ℂ) = (x : ℂ)
        exact congrArg Subtype.val α.target }
  let β' : Path y y :=
    { toFun := fun t => ⟨β t, hβ t⟩
      continuous_toFun := (continuous_subtype_val.comp β.continuous).subtype_mk _
      source' := by
        apply Subtype.ext
        change (β 0 : ℂ) = (x : ℂ)
        exact congrArg Subtype.val β.source
      target' := by
        apply Subtype.ext
        change (β 1 : ℂ) = (x : ℂ)
        exact congrArg Subtype.val β.target }
  let f : C(closure U, G) := ⟨fun z => ⟨z, hUG z.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have heα : FundamentalGroup.map f y (FundamentalGroup.fromPath ⟦α'⟧) =
      FundamentalGroup.fromPath ⟦α⟧ := by
    change ⟦α'.map f.continuous⟧ = ⟦α⟧
    rfl
  have heβ : FundamentalGroup.map f y (FundamentalGroup.fromPath ⟦β'⟧) =
      FundamentalGroup.fromPath ⟦β⟧ := by
    change ⟦β'.map f.continuous⟧ = ⟦β⟧
    rfl
  have hh := (two_boundary_jordan_core_fundamentalGroup_commute ho hc hk s hJ hd hf hs y
    (FundamentalGroup.fromPath ⟦α'⟧) (FundamentalGroup.fromPath ⟦β'⟧)).map
      (FundamentalGroup.map f y)
  rwa [heα, heβ] at hh

end MCWDClassification
