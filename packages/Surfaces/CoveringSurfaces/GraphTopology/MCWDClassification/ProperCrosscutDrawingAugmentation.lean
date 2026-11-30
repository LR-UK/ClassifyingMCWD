module
public import MCWDClassification.NamedArcGraphConstruction
public import MCWDClassification.CompactFrontierSeparation

@[expose] public section
noncomputable section
open Set Function Schoenflies unitInterval
open scoped Graph
namespace MCWDClassification

/-- Augment the SAME actual boundary drawing by actual disjoint proper
crosscut edges. All crosscut endpoints are already vertices of the supplied
boundary subdivision; the boundary splitting is a separate constructed
step. No polygonalization, dual graph or face count is assumed. Original
edge labels are tagged left, and literal crosscut carriers are tagged right. -/
theorem exists_named_drawing_adjoining_proper_crosscuts
    {β : Type*} {G : Graph Plane β} [G.Finite] {d : β → ℝ → Plane}
    (hd : G.IsDrawing d) {C : Set Plane} (hC : IsOpen C)
    (hboundary : Graph.pointSet G d = frontier C)
    (T : Finset (Set Plane))
    (hcuts : ∀ B ∈ T,∃ p q,p ≠ q ∧ IsArcBetween B p q ∧
      p ∈ V(G) ∧ q ∈ V(G) ∧ B \ {p,q} ⊆ C)
    (hpair : ∀ B ∈ T,∀ D ∈ T,B ≠ D → Disjoint B D) :
    ∃ (J : Graph Plane (β ⊕ Set Plane)) (e : (β ⊕ Set Plane) → ℝ → Plane),
      J.Finite ∧ J.IsDrawing e ∧ V(J) = V(G) ∧
      E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set (Set Plane)) ∧
      Graph.pointSet J e = frontier C ∪ ⋃ B ∈ T,B ∧
      (∀ a t,e (Sum.inl a) t = d a t) ∧
      (∀ B ∈ T,e (Sum.inr B) '' I = B) ∧
      (∀ B ∈ T,e (Sum.inr B) 0 ∈ V(G) ∧ e (Sum.inr B) 1 ∈ V(G) ∧
        B \ {e (Sum.inr B) 0,e (Sum.inr B) 1} ⊆ C) := by
  classical
  have hparams : ∀ B ∈ T,∃ γ : ℝ → Plane,ContinuousOn γ I ∧ InjOn γ I ∧
      γ '' I = B ∧ γ 0 ∈ V(G) ∧ γ 1 ∈ V(G) ∧ B \ {γ 0,γ 1} ⊆ C := by
    intro B hB
    obtain ⟨p,q,_,harc,hp,hq,hint⟩ := hcuts B hB
    obtain ⟨γ,hc,hi,himage,h0,h1⟩ := harc
    exact ⟨γ,hc,hi,himage,h0.symm ▸ hp,h1.symm ▸ hq,by simpa only [h0,h1] using hint⟩
  choose γ hγ using hparams
  let dc : Set Plane → ℝ → Plane := fun B t => if h : B ∈ T then γ B h t else 0
  let e : (β ⊕ Set Plane) → ℝ → Plane := Sum.elim d dc
  let F : Finset (β ⊕ Set Plane) := G.edgeFinset.image Sum.inl ∪ T.image Sum.inr
  have hFl (a : β) : Sum.inl a ∈ F ↔ a ∈ E(G) := by simp [F]
  have hFr (B : Set Plane) : Sum.inr B ∈ F ↔ B ∈ T := by simp [F]
  have hel (a : β) (t : ℝ) : e (Sum.inl a) t = d a t := rfl
  have her (B : Set Plane) (hB : B ∈ T) (t : ℝ) : e (Sum.inr B) t = γ B hB t := by
    simp [e,dc,hB]
  have hrange (B : Set Plane) (hB : B ∈ T) : e (Sum.inr B) '' I = B := by
    have heq := funext (her B hB)
    rw [heq]
    exact (hγ B hB).2.2.1
  have hv : ∀ a ∈ F,e a 0 ∈ G.vertexFinset ∧ e a 1 ∈ G.vertexFinset := by
    intro a ha
    cases a with
    | inl a =>
      have hp := (hd.edge_param ((hFl a).mp ha)).2.2
      exact ⟨Graph.mem_vertexFinset.mpr hp.left_mem,Graph.mem_vertexFinset.mpr hp.right_mem⟩
    | inr B =>
      have hB := (hFr B).mp ha
      rw [her B hB 0,her B hB 1]
      exact ⟨Graph.mem_vertexFinset.mpr (hγ B hB).2.2.2.1,
        Graph.mem_vertexFinset.mpr (hγ B hB).2.2.2.2.1⟩
  let J := namedArcGraph G.vertexFinset F e hv
  have hBfront (B : Set Plane) (hB : B ∈ T) (x : Plane)
      (hxB : x ∈ B) (hxF : x ∈ frontier C) :
      x = e (Sum.inr B) 0 ∨ x = e (Sum.inr B) 1 := by
    by_contra hn
    have hn' : x ∉ ({e (Sum.inr B) 0,e (Sum.inr B) 1} : Set Plane) := by
      simpa only [mem_insert_iff,mem_singleton_iff] using hn
    have hxC : x ∈ C := by
      have hh := (hγ B hB).2.2.2.2.2
      rw [←her B hB 0,←her B hB 1] at hh
      exact hh ⟨hxB,hn'⟩
    exact hxF.2 (hC.interior_eq.symm ▸ hxC)
  have hparam : ∀ a ∈ F,ContinuousOn (e a) I ∧ InjOn (e a) I := by
    intro a ha
    cases a with
    | inl a => exact ⟨(hd.edge_param ((hFl a).mp ha)).1,(hd.edge_param ((hFl a).mp ha)).2.1⟩
    | inr B =>
      have hB := (hFr B).mp ha
      rw [funext (her B hB)]
      exact ⟨(hγ B hB).1,(hγ B hB).2.1⟩
  have hvertex : ∀ a ∈ F,∀ x ∈ (G.vertexFinset : Set Plane),
      x ∈ e a '' I → x = e a 0 ∨ x = e a 1 := by
    intro a ha x hx hxa
    have hxG : x ∈ V(G) := Graph.mem_vertexFinset.mp hx
    cases a with
    | inl a => exact hd.vertex_mem_edgeArc (hd.edge_param ((hFl a).mp ha)).2.2 hxG hxa
    | inr B =>
      have hB := (hFr B).mp ha
      rw [hrange B hB] at hxa
      exact hBfront B hB x hxa (hboundary ▸ Graph.vertexSet_subset_pointSet hxG)
  have hinter : ∀ a ∈ F,∀ b ∈ F,a ≠ b → e a '' I ∩ e b '' I ⊆ (G.vertexFinset : Set Plane) := by
    intro a ha b hb hne x hx
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hab : a ≠ b := fun he => hne (congrArg Sum.inl he)
        exact Graph.mem_vertexFinset.mpr
          (hd.edge_inter ((hFl a).mp ha) ((hFl b).mp hb) hab hx.1 hx.2).1
      | inr B =>
        have hB := (hFr B).mp hb
        have hxF : x ∈ frontier C := hboundary ▸
          Graph.edgeArc_subset_pointSet ((hFl a).mp ha) hx.1
        have hxB : x ∈ B := hrange B hB ▸ hx.2
        rcases hBfront B hB x hxB hxF with he | he
        · exact he.symm ▸ (hv _ hb).1
        · exact he.symm ▸ (hv _ hb).2
    | inr B =>
      have hB := (hFr B).mp ha
      cases b with
      | inl a =>
        have hxF : x ∈ frontier C := hboundary ▸
          Graph.edgeArc_subset_pointSet ((hFl a).mp hb) hx.2
        have hxB : x ∈ B := hrange B hB ▸ hx.1
        rcases hBfront B hB x hxB hxF with he | he
        · exact he.symm ▸ (hv _ ha).1
        · exact he.symm ▸ (hv _ ha).2
      | inr D =>
        have hD := (hFr D).mp hb
        have hBD : B ≠ D := fun he => hne (congrArg Sum.inr he)
        exact False.elim (disjoint_left.mp (hpair B hB D hD hBD)
          (hrange B hB ▸ hx.1) (hrange D hD ▸ hx.2))
  have hdraw : J.IsDrawing e := namedArcGraph_isDrawing G.vertexFinset F e hv hparam hvertex hinter
  have hfin : J.Finite := ⟨G.vertexFinset.finite_toSet,F.finite_toSet⟩
  have hV : V(J) = V(G) := by simp only [J,namedArcGraph,Graph.coe_vertexFinset]
  have hE : E(J) = Sum.inl '' E(G) ∪ Sum.inr '' (T : Set (Set Plane)) := by
    simp only [J,namedArcGraph,F,Finset.coe_union,Finset.coe_image,Graph.coe_edgeFinset]
  have hpoint : Graph.pointSet J e = Graph.pointSet G d ∪ ⋃ B ∈ T,B := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact Or.inl (Graph.vertexSet_subset_pointSet (hV ▸ hx))
      · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
        cases a with
        | inl a => exact Or.inl (Graph.edgeArc_subset_pointSet ((hFl a).mp ha) hxa)
        | inr B => exact Or.inr (mem_iUnion₂.mpr ⟨B,(hFr B).mp ha,hrange B ((hFr B).mp ha) ▸ hxa⟩)
    · rintro x (hx | hx)
      · rcases hx with hx | hx
        · exact Graph.vertexSet_subset_pointSet (hV.symm ▸ hx)
        · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
          exact Graph.edgeArc_subset_pointSet (G := J) (e := Sum.inl a)
            ((hFl a).mpr ha) (show x ∈ e (Sum.inl a) '' I from hxa)
      · obtain ⟨B,hB,hxB⟩ := mem_iUnion₂.mp hx
        have hxe : x ∈ e (Sum.inr B) '' I := by rw [hrange B hB];exact hxB
        exact Graph.edgeArc_subset_pointSet (G := J) (e := Sum.inr B) ((hFr B).mpr hB) hxe
  refine ⟨J,e,hfin,hdraw,hV,hE,by rwa [hboundary] at hpoint,hel,hrange,?_⟩
  intro B hB
  rw [her B hB 0,her B hB 1]
  exact ⟨(hγ B hB).2.2.2.1,(hγ B hB).2.2.2.2.1,(hγ B hB).2.2.2.2.2⟩

end MCWDClassification

