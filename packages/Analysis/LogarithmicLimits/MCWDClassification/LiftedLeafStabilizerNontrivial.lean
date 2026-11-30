module
public import MCWDClassification.LiftedLeafStabilizer
public import MCWDClassification.AnnularProjectedLeafLoops

@[expose] public section
open Set Function Topology AreaDeficit.Surfaces
open scoped Manifold
noncomputable section
namespace MCWDClassification
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) 1 M]

/-- A deck transformation preserves a lifted leaf exactly when it sends
one point of that leaf back into the same connected leaf. -/
theorem mem_lifted_leaf_stabilizer_iff {Z : Type*}
    (p : DiscCover M) (u : M → Z) (a : unitDisc) (γ : discDeckGroup p) :
    γ ∈ discRegionStabilizer p (levelComponent (u ∘ p.projection) a) ↔
      γ.val.val a ∈ levelComponent (u ∘ p.projection) a := by
  constructor
  · intro h
    change γ.val.val '' levelComponent (u ∘ p.projection) a =
      levelComponent (u ∘ p.projection) a at h
    exact h ▸ mem_image_of_mem γ.val.val (mem_levelComponent (u ∘ p.projection) a)
  · intro h
    change γ.val.val '' levelComponent (u ∘ p.projection) a = _
    rw [image_lifted_levelComponent p u γ a]
    exact (levelComponent_eq_of_mem (u ∘ p.projection) h).symm

/-- An injective joining arc with equal projected endpoints supplies a
nonidentity element of the lifted leaf's stabilizer. -/
theorem nonidentity_leaf_stabilizer_of_joining_arc
    (p : DiscCover M) (u : M → ℝ) (a : unitDisc)
    (β : C(Icc (0 : ℝ) 1, unitDisc)) (hi : Injective β)
    (h0 : β ⟨0, by simp⟩ = a)
    (h1 : p.projection (β ⟨1, by simp⟩) = p.projection a)
    (hlevel : ∀ t, u (p.projection (β t)) = u (p.projection a)) :
    ∃ γ : discRegionStabilizer p (levelComponent (u ∘ p.projection) a), γ ≠ 1 := by
  have hleaf : range β ⊆ levelComponent (u ∘ p.projection) a := by
    apply (isPreconnected_range β.continuous).subset_connectedComponentIn
      (show a ∈ range β from ⟨⟨0, by simp⟩, h0⟩)
    rintro x ⟨t, rfl⟩
    exact hlevel t
  obtain ⟨γ, hγ⟩ := (lifted_leaf_fibre_iff_stabilizer_orbit p u a a
    (β ⟨1, by simp⟩) (mem_levelComponent (u ∘ p.projection) a)
    (hleaf ⟨⟨1, by simp⟩, rfl⟩)).mp h1.symm
  refine ⟨γ, ?_⟩
  intro he
  have ha : a = β ⟨1, by simp⟩ := by simpa [he] using hγ
  have hb := hi (h0.trans ha)
  have hbad := congrArg (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) hb
  norm_num at hbad

/-- A faithful coordinate on the lifted region assigns a nonzero shift
to a nonidentity stabilizer element. Injectivity outside the region is
not required, unlike a coordinate on the entire ambient disc. -/
theorem stabilizer_translation_shift_ne_zero
    (p : DiscCover M) (V : Set unitDisc) (a : unitDisc) (ha : a ∈ V)
    (q : unitDisc → ℂ) (hq : InjOn q V)
    (γ : discRegionStabilizer p V) (hne : γ ≠ 1)
    (t : ℝ) (ht : ∀ x ∈ V, q (γ.val.val.val x) = q x + (t : ℂ)) : t ≠ 0 := by
  intro hz
  have hstab : γ.val.val.val '' V = V := γ.property
  have hga : γ.val.val.val a ∈ V := by
    exact hstab.subset (mem_image_of_mem γ.val.val.val ha)
  have heq : γ.val.val.val a = a := hq hga ha (by simpa only [hz, Complex.ofReal_zero, add_zero] using ht a ha)
  apply hne
  apply Subtype.ext
  exact discDeckGroup_eval_injective p a (by simpa using heq)

end MCWDClassification
