module
public import MCWDClassification.DeckHomomorphisms
public import MCWDClassification.Systems

@[expose] public section
open Set Function
open scoped Manifold
noncomputable section
namespace MCWDClassification
open AreaDeficit.Surfaces

/-- The successive deck homomorphisms for a lifted non-autonomous system. -/
theorem exists_system_deck_homs (F : HyperbolicSystem)
    (p : ∀ n, DiscCover (F.U n)) (g : ℕ → unitDisc → unitDisc)
    (hg : ∀ n, Continuous (g n))
    (hfac : ∀ n, F.map n ∘ (p n).projection = (p (n + 1)).projection ∘ g n) :
    ∃ ψ : ∀ n, discDeckGroup (p n) →* discDeckGroup (p (n + 1)),
      ∀ n γ z, (ψ n γ).val.val (g n z) = g n (γ.val.val z) := by
  choose ψ hψ using fun n =>
    exists_intertwining_deck_hom (p n) (p (n + 1)) (F.map n) (g n) (hg n) (hfac n).symm
  exact ⟨ψ, hψ⟩

/-- Iteration of the lifted disc maps, with starting time k and length n. -/
def liftedDiscIterate (g : ℕ → unitDisc → unitDisc) (k : ℕ) :
    ℕ → unitDisc → unitDisc
  | 0 => id
  | n + 1 => g (k + n) ∘ liftedDiscIterate g k n

/-- The composition ψ_k^n in the proof of Lemma 4.3, line 725. -/
def deckHomIterate (F : HyperbolicSystem) (p : ∀ n, DiscCover (F.U n))
    (ψ : ∀ n, discDeckGroup (p n) →* discDeckGroup (p (n + 1))) (k : ℕ) :
    (n : ℕ) → discDeckGroup (p k) →* discDeckGroup (p (k + n))
  | 0 => MonoidHom.id _
  | n + 1 => (ψ (k + n)).comp (deckHomIterate F p ψ k n)

/-- The covering intertwining relation is retained under every finite iterate. -/
theorem deckHomIterate_intertwines (F : HyperbolicSystem)
    (p : ∀ n, DiscCover (F.U n)) (g : ℕ → unitDisc → unitDisc)
    (ψ : ∀ n, discDeckGroup (p n) →* discDeckGroup (p (n + 1)))
    (hψ : ∀ n γ z, (ψ n γ).val.val (g n z) = g n (γ.val.val z))
    (k n : ℕ) (γ : discDeckGroup (p k)) (z : unitDisc) :
    (deckHomIterate F p ψ k n γ).val.val (liftedDiscIterate g k n z) =
      liftedDiscIterate g k n (γ.val.val z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ψ (k + n) (deckHomIterate F p ψ k n γ)).val.val
      (g (k + n) (liftedDiscIterate g k n z)) =
        g (k + n) (liftedDiscIterate g k n (γ.val.val z))
    rw [hψ, ih]

/-- The iterated lifted maps project to the original non-autonomous iterates. -/
theorem liftedDiscIterate_projects (F : HyperbolicSystem)
    (p : ∀ n, DiscCover (F.U n)) (g : ℕ → unitDisc → unitDisc)
    (hfac : ∀ n, F.map n ∘ (p n).projection = (p (n + 1)).projection ∘ g n)
    (k n : ℕ) (z : unitDisc) :
    (p (k + n)).projection (liftedDiscIterate g k n z) =
      F.iterate k n ((p k).projection z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (p (k + n + 1)).projection (g (k + n) (liftedDiscIterate g k n z)) =
      F.map (k + n) (F.iterate k n ((p k).projection z))
    calc
      _ = F.map (k + n) ((p (k + n)).projection (liftedDiscIterate g k n z)) :=
        (congrFun (hfac (k + n)) (liftedDiscIterate g k n z)).symm
      _ = _ := congrArg (F.map (k + n)) ih

end MCWDClassification
