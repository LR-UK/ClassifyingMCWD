module
public import MCWDClassification.External.RiemannDynamics.InjectiveEntireAffine
public import FunctionTheory.Conformal.LittlePicardBloch
public import TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open Set Function Complex
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- A univalent punctured-plane map omits a finite value. If it were onto,
its holomorphic inverse would be entire and injective, hence affine, which
cannot have all its values in the punctured plane. -/
theorem exists_omitted_value_of_univalent_punctured_plane
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) :
    ∃ b : ℂ, ∀ z : ℂ, z ≠ 0 → f z ≠ b := by
  classical
  have hns : ¬ Surjective (fun z : ({0}ᶜ : Set ℂ) => f z) := by
    intro hs
    let e := hf.toOpenPartialHomeomorph isClosed_singleton.isOpen_compl hi
    have ht : e.target = univ := by
      rw [DifferentiableOn.toOpenPartialHomeomorph_target]
      apply eq_univ_of_forall
      intro w
      obtain ⟨z, hz⟩ := hs w
      exact ⟨z, z.property, hz⟩
    have hed : Differentiable ℂ e.symm := by
      apply differentiableOn_univ.mp
      rw [← ht]
      have heimage : f '' ({0}ᶜ : Set ℂ) = e.target :=
        (hf.toOpenPartialHomeomorph_target isClosed_singleton.isOpen_compl hi).symm
      exact heimage ▸ hf.differentiableOn_toOpenPartialHomeomorph_symm isClosed_singleton.isOpen_compl hi
    have hei : Injective e.symm := by
      intro x y hxy
      have hx := e.right_inv (ht.symm ▸ mem_univ x)
      have hy := e.right_inv (ht.symm ▸ mem_univ y)
      exact hx.symm.trans ((congrArg e hxy).trans hy)
    obtain ⟨a, c, ha, hform⟩ := External.RiemannDynamics.eq_affine_of_differentiable_of_injective hed hei
    have hin := e.map_target (ht.symm ▸ mem_univ ((-c) / a))
    have hz : e.symm ((-c) / a) = 0 := by
      rw [hform]
      field_simp
      ring
    have hs : e.source = ({0}ᶜ : Set ℂ) :=
      hf.toOpenPartialHomeomorph_source isClosed_singleton.isOpen_compl hi
    rw [hs] at hin
    exact hin (mem_singleton_iff.mpr hz)
  obtain ⟨b, hb⟩ := not_forall.mp hns
  exact ⟨b, fun z hz heq => hb ⟨⟨z, hz⟩, heq⟩⟩

/-- The image of an injective holomorphic punctured-plane map is exactly a
once-punctured plane. Surjectivity onto this image model is PROVED, using
the existing kernel-checked Little Picard theorem on f∘exp, before any
inverse exponential-cover lift is considered. -/
theorem image_univalent_punctured_plane_eq_compl_singleton
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ))
    (hi : InjOn f ({0}ᶜ : Set ℂ)) :
    ∃ b : ℂ, f '' ({0}ᶜ : Set ℂ) = {b}ᶜ := by
  obtain ⟨b, hb⟩ := exists_omitted_value_of_univalent_punctured_plane f hf hi
  refine ⟨b, Subset.antisymm ?_ ?_⟩
  · rintro w ⟨z, hz, rfl⟩
    exact hb z hz
  · intro w hw
    by_contra hnot
    have hwb : w ≠ b := hw
    have hfw : ∀ z : ℂ, z ≠ 0 → f z ≠ w := by
      intro z hz he
      exact hnot ⟨z, hz, he⟩
    have hF : Differentiable ℂ (fun z => f (Complex.exp z)) := by
      intro z
      exact (hf.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds
        (Complex.exp_ne_zero z))).comp z (Complex.differentiable_exp z)
    obtain ⟨c, hc⟩ := FunctionTheory.exists_eq_const_of_two_omitted_values hF hwb.symm
      (fun z => hb _ (Complex.exp_ne_zero z)) (fun z => hfw _ (Complex.exp_ne_zero z))
    have h1 : f 1 = c := by simpa only [Complex.exp_zero] using congrFun hc 0
    have h2 : f 2 = c := by
      simpa only [Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)] using congrFun hc (Complex.log 2)
    have h12 := hi (by simp : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ))
      (by norm_num : (2 : ℂ) ∈ ({0}ᶜ : Set ℂ)) (h1.trans h2.symm)
    norm_num at h12

end MCWDClassification
