module
public import MCWDClassification.HolomorphicTranslationQuotient
public import MCWDClassification.StripQuotientModulus

@[expose] public section
open Set Function Filter Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification

/-- Holomorphic descent through a surjective holomorphic local
homeomorphism, including the restricted covering of an annular band. -/
theorem mdifferentiable_of_local_homeomorph_descent
    {X M : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (p : X → M) (hp : Surjective p) (hl : IsLocalHomeomorph p)
    (hhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    (h : X → ℂ) (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (f : M → ℂ) (hf : ∀ x, f (p x) = h x) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro y
  obtain ⟨a, rfl⟩ := hp y
  obtain ⟨e, ha, hep⟩ := hl a
  have he : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := by
    rw [← hep]
    exact hhp.mdifferentiableOn
  have hi := AreaDeficit.Surfaces.mdifferentiableOn_symm he
  have hay : p a ∈ e.target := by simpa only [hep] using e.map_source ha
  have hlocal := (hh (e.symm (p a))).comp (p a)
    ((hi _ hay).mdifferentiableAt (e.open_target.mem_nhds hay))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hay] with w hw
  have hpw : p (e.symm w) = w := by rw [hep]; exact e.right_inv hw
  simpa only [hpw, comp_apply] using hf (e.symm w)

/-- The exponential coordinate descends through an open-domain quotient
with the translation-period fibres. The source need not be the full disc. -/
theorem open_domain_translation_quotient_coordinate
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    (Ω : TopologicalSpace.Opens ℂ) (A : Set ℂ)
    (hne : (Ω : Set ℂ).Nonempty)
    (p : C(Ω, M)) (hp : IsQuotientMap p) (hl : IsLocalHomeomorph p)
    (hhp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p)
    (t : ℝ) (ht : t ≠ 0) (him : translationExp t '' Ω = A)
    (hperiod : ∀ a b : Ω, p a = p b ↔
      ∃ n : ℤ, (b : ℂ) = (a : ℂ) + ((n • t : ℝ) : ℂ)) :
    ∃ e : OpenPartialHomeomorph M ℂ,
      e.source = univ ∧ e.target = A ∧
      (∀ a : Ω, e (p a) = translationExp t a) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  have hΩ : IsOpen (Ω : Set ℂ) := Ω.isOpen
  obtain ⟨g, hg, hquot⟩ := translationExp_domain_isQuotientMap t ht Ω A hΩ him
  have hrel : ∀ a b : Ω, p a = p b ↔ g a = g b := by
    intro a b
    rw [Subtype.ext_iff, hg a, hg b]
    rw [eq_comm (a := translationExp t (a : ℂ)), translationExp_eq_iff t ht]
    exact hperiod a b
  obtain ⟨Q, hQ⟩ := exists_homeomorph_of_quotientMaps_same_fibres p g hp hquot hrel
  have hcomm : ∀ a : Ω, (Q (p a) : ℂ) = translationExp t a := by
    intro a
    exact (congrArg (fun w : A => (w : ℂ)) (hQ a)).trans (hg a)
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun y : M => (Q y : ℂ)) :=
    mdifferentiable_of_local_homeomorph_descent p hp.surjective hl hhp
      (fun a : Ω => translationExp t a)
      ((differentiable_translationExp t).mdifferentiable.comp (mdifferentiable_subtype_val Ω))
      (fun y => (Q y : ℂ)) hcomm
  have hA : IsOpen A := by rw [← him]; exact isOpenMap_translationExp t ht Ω hΩ
  let f : M → ℂ := fun y => (Q y : ℂ)
  have hf : IsOpenEmbedding f := hA.isOpenEmbedding_subtypeVal.comp Q.isOpenEmbedding
  let : Nonempty M := ⟨p ⟨hne.choose, hne.choose_spec⟩⟩
  let e := hf.toOpenPartialHomeomorph f
  have het : e.target = A := by
    change f '' univ = A
    rw [image_univ]
    ext z
    constructor
    · rintro ⟨y, rfl⟩; exact (Q y).property
    · intro hz; exact ⟨Q.symm ⟨z, hz⟩, by simp [f]⟩
  have hehol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source := hhol.mdifferentiableOn
  exact ⟨e, rfl, het, hcomm, hehol, AreaDeficit.Surfaces.mdifferentiableOn_symm hehol⟩

end MCWDClassification
