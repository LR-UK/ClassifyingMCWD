module
public import MCWDClassification.CoordinateBandInterior

@[expose] public section
open Set Function
open scoped Topology
namespace MCWDClassification

/-- An open coordinate band with connected full slices is connected when
its coordinate interval is connected and every level is attained. -/
theorem isConnected_open_coordinate_band
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (u : X → Y) (hu : Continuous u) (ho : IsOpenMap u)
    (W : Set X) (hW : IsOpen W) (T : Set Y) (hT : IsOpen T)
    (hc : IsConnected T) (hTW : T ⊆ u '' W)
    (hfibre : ∀ t ∈ T, IsPreconnected ({x | u x = t} ∩ W)) :
    IsConnected (W ∩ u ⁻¹' T) := by
  have hU : IsOpen (W ∩ u ⁻¹' T) := hW.inter (hT.preimage hu)
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := hc.nonempty
    obtain ⟨x, hx, rfl⟩ := hTW ht
    exact ⟨x, hx, ht⟩
  · intro A B hA hB hcover hAn hBn
    have himcover : T ⊆ u '' ((W ∩ u ⁻¹' T) ∩ A) ∪
        u '' ((W ∩ u ⁻¹' T) ∩ B) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := hTW ht
      rcases hcover ⟨hx, ht⟩ with ha | hb
      · exact Or.inl ⟨x, ⟨⟨hx, ht⟩, ha⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨⟨hx, ht⟩, hb⟩, rfl⟩
    have hia : (T ∩ u '' ((W ∩ u ⁻¹' T) ∩ A)).Nonempty := by
      obtain ⟨x, hx, ha⟩ := hAn
      exact ⟨u x, hx.2, ⟨x, ⟨hx, ha⟩, rfl⟩⟩
    have hib : (T ∩ u '' ((W ∩ u ⁻¹' T) ∩ B)).Nonempty := by
      obtain ⟨x, hx, hb⟩ := hBn
      exact ⟨u x, hx.2, ⟨x, ⟨hx, hb⟩, rfl⟩⟩
    obtain ⟨t, ht, ⟨x, ⟨hx, hxA⟩, hxt⟩, ⟨y, ⟨hy, hyB⟩, hyt⟩⟩ :=
      hc.isPreconnected _ _ (ho _ (hU.inter hA)) (ho _ (hU.inter hB))
        himcover hia hib
    have hfc : {x | u x = t} ∩ W ⊆ A ∪ B := by
      intro v hv
      apply hcover
      exact ⟨hv.2, by simpa only [mem_preimage, show u v = t from hv.1] using ht⟩
    obtain ⟨v, hv, hvA, hvB⟩ := (hfibre t ht) A B hA hB hfc
      ⟨x, ⟨hxt, hx.1⟩, hxA⟩ ⟨y, ⟨hyt, hy.1⟩, hyB⟩
    exact ⟨v, ⟨hv.2, by simpa only [mem_preimage, show u v = t from hv.1] using ht⟩, hvA, hvB⟩

/-- The interior of a nondegenerate closed band is connected, using the
same slices and coordinate as the closed-band construction. -/
theorem isConnected_interior_coordinate_band
    {X : Type*} [TopologicalSpace X] (u : X → ℝ)
    (hu : Continuous u) (ho : IsOpenMap u)
    (A W : Set X) (hA : IsClosed A) (hW : IsOpen W)
    {a b : ℝ} (hab : a < b) (hband : A = W ∩ u ⁻¹' Icc a b)
    (him : u '' A = Icc a b)
    (hfibre : ∀ t : ℝ, IsPreconnected ({x | u x = t} ∩ W)) :
    IsConnected (interior A) := by
  rw [(coordinate_band_interior_and_closure u hu ho A W hA hW hab hband).1]
  apply isConnected_open_coordinate_band u hu ho W hW (Ioo a b) isOpen_Ioo
    ⟨nonempty_Ioo.mpr hab, isPreconnected_Ioo⟩ _ (fun t _ => hfibre t)
  intro t ht
  have htA : t ∈ u '' A := him.symm ▸ (show t ∈ Icc a b from ⟨ht.1.le, ht.2.le⟩)
  obtain ⟨x, hx, rfl⟩ := htA
  exact ⟨x, (hband ▸ hx).1, rfl⟩

end MCWDClassification
