module
public import MCWDClassification.LevelComponents
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
open Set Function
namespace MCWDClassification

/-- Connected slices of the seed identify seed points at the same height
with the same whole level component. -/
theorem levelComponent_eq_of_connected_seed_slice
    {X : Type*} [TopologicalSpace X] (u : X → ℝ) (K : Set X)
    (hc : ∀ t, IsPreconnected ({x | u x = t} ∩ K))
    {a b : X} (ha : a ∈ K) (hb : b ∈ K) (he : u a = u b) :
    levelComponent u a = levelComponent u b := by
  have hba : b ∈ levelComponent u a := by
    apply (hc (u a)).subset_connectedComponentIn
      (show a ∈ {x | u x = u a} ∩ K from ⟨rfl, ha⟩)
      (show {x | u x = u a} ∩ K ⊆ {x | u x = u a} from inter_subset_left)
    exact ⟨he.symm, hb⟩
  exact levelComponent_eq_of_mem u hba

/-- Leafwise injectivity gives injectivity on the whole lifted band once
connected seed slices identify any leaves with the same height. -/
theorem injOn_coordinate_level_saturation
    {X : Type*} [TopologicalSpace X] (q : X → ℂ) (K : Set X)
    (hc : ∀ t, IsPreconnected ({x | (q x).im = t} ∩ K))
    (hi : ∀ a ∈ K, InjOn q (levelComponent (fun x => (q x).im) a)) :
    InjOn q (⋃ a ∈ K, levelComponent (fun x => (q x).im) a) := by
  intro x hx y hy he
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.mp hy
  have hxa' := levelComponent_subset (fun x => (q x).im) a hxa
  have hyb' := levelComponent_subset (fun x => (q x).im) b hyb
  have hab : (q a).im = (q b).im := hxa'.symm.trans ((congrArg Complex.im he).trans hyb')
  have hleaves := levelComponent_eq_of_connected_seed_slice (fun x => (q x).im) K hc ha hb hab
  apply hi a ha hxa
  · rw [hleaves]; exact hyb
  · exact he

/-- Surjectivity of the real coordinate on each lifted leaf determines
the full band image exactly from the heights attained on the seed. -/
theorem image_coordinate_level_saturation
    {X : Type*} [TopologicalSpace X] (q : X → ℂ) (K : Set X)
    (hs : ∀ a ∈ K, SurjOn (fun x => (q x).re)
      (levelComponent (fun x => (q x).im) a) univ) :
    q '' (⋃ a ∈ K, levelComponent (fun x => (q x).im) a) =
      {w : ℂ | w.im ∈ (fun x => (q x).im) '' K} := by
  apply Subset.antisymm
  · rintro w ⟨x, hx, rfl⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
    exact ⟨a, ha, (levelComponent_subset (fun x => (q x).im) a hxa).symm⟩
  · rintro w ⟨a, ha, hwa⟩
    obtain ⟨x, hx, hre⟩ := hs a ha (mem_univ w.re)
    refine ⟨x, mem_iUnion₂.mpr ⟨a, ha, hx⟩, ?_⟩
    exact Complex.ext hre ((levelComponent_subset (fun x => (q x).im) a hx).trans hwa)

/-- An interval of seed heights produces the full horizontal strip. -/
theorem image_coordinate_level_saturation_strip
    {X : Type*} [TopologicalSpace X] (q : X → ℂ) (K : Set X)
    (hs : ∀ a ∈ K, SurjOn (fun x => (q x).re)
      (levelComponent (fun x => (q x).im) a) univ)
    (l r : ℝ) (hheight : (fun x => (q x).im) '' K = Ioo l r) :
    q '' (⋃ a ∈ K, levelComponent (fun x => (q x).im) a) =
      {w : ℂ | l < w.im ∧ w.im < r} := by
  rw [image_coordinate_level_saturation q K hs, hheight]
  rfl

end MCWDClassification
