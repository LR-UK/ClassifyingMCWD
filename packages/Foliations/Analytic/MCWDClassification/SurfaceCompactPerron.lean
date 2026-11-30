module
/-
The local Perron proof below is adapted from RiemannDynamics,
Uniformization/Perron/BipolarGreen/Pieces.lean, by Will (Ziang) Li.
Copyright (c) 2026 Will (Ziang) Li. Apache 2.0 license.
-/
public import RiemannDynamics.Uniformization.Perron.BipolarGreen.Pieces

@[expose] public section
open Metric InnerProductSpace MeasureTheory Topology Filter TopologicalSpace
open scoped Real Manifold ContDiff
namespace MCWDClassification
open RiemannDynamics

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Subharmonic competitors bounded by one on an open region and vanishing
there outside a compact subset of the ambient surface. -/
def compactSupportPerronFamily (W : Set M) : Set (M → ℝ) :=
  {u | MSubharmonicOn u W ∧ (∀ y ∈ W, u y ≤ 1) ∧
    ∃ K : Set M, IsCompact K ∧ ∀ y ∈ W, y ∉ K → u y = 0}

noncomputable def compactSupportPerronEnvelope (W : Set M) (x : M) : ℝ :=
  sSup ((fun u => u x) '' compactSupportPerronFamily W)

/-- Harmonicity of the compact-support Perron envelope on any open region.
The compact support is measured in the ambient surface, not the region.
This is the exterior harmonic-measure construction used for Green existence. -/
theorem compactSupportPerronEnvelope_harmonic
    [T2Space M] [IsManifold 𝓘(ℂ) ω M]
    (Wset : Set M) (hWopen : IsOpen Wset) :
    MHarmonicOn (compactSupportPerronEnvelope Wset) Wset ∧
      ∀ x ∈ Wset, 0 ≤ compactSupportPerronEnvelope Wset x ∧
        compactSupportPerronEnvelope Wset x ≤ 1 := by
  classical
  have transfer : ∀ (F G : ℂ → ℝ) (U W : Set ℂ), SubharmonicOn F U → W ⊆ U →
      Set.EqOn F G W → SubharmonicOn G W := by
    intro F G U W hF hWU hFG
    refine ⟨(hF.1.mono hWU).congr hFG.symm, ?_⟩
    intro a ha ρ hρ hb
    have h1 : G a = F a := (hFG ha).symm
    have h2 : Real.circleAverage F a ρ = Real.circleAverage G a ρ := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hρ] at hz
      exact hFG (hb (sphere_subset_closedBall hz))
    rw [h1, ← h2]
    exact hF.2 a (hWU ha) ρ hρ (hb.trans hWU)
  -- Restriction of plane subharmonicity.
  have subMono : ∀ (F : ℂ → ℝ) (U W : Set ℂ), SubharmonicOn F U → W ⊆ U →
      SubharmonicOn F W :=
    fun F U W hF hWU ↦
      ⟨hF.1.mono hWU, fun c hc ρ hρ hball ↦ hF.2 c (hWU hc) ρ hρ (hball.trans hWU)⟩
  -- Subharmonicity at a point transfers along local equality.
  have msubCongr : ∀ (f g : M → ℝ) (y : M), MSubharmonicAt f y →
      (∀ᶠ z in 𝓝 y, f z = g z) → MSubharmonicAt g y := by
    intro f g y hf hev
    obtain ⟨r, hr, hrsub, hsh⟩ := hf
    have hyy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
    have hcont : ContinuousAt (chartAt ℂ y).symm (chartAt ℂ y y) :=
      (chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)
    have hev2 : ∀ᶠ w in 𝓝 (chartAt ℂ y y),
        f ((chartAt ℂ y).symm w) = g ((chartAt ℂ y).symm w) :=
      hcont.eventually (p := fun z ↦ f z = g z) (by rw [hyy]; exact hev)
    obtain ⟨r2, hr2, hball2⟩ := Metric.eventually_nhds_iff_ball.mp hev2
    refine ⟨min r r2, lt_min hr hr2, (ball_subset_ball (min_le_left _ _)).trans hrsub, ?_⟩
    exact transfer _ _ _ _ hsh (ball_subset_ball (min_le_left _ _))
      (fun w hw ↦ hball2 w (ball_subset_ball (min_le_right _ _) hw))
  -- ## The harmonic-measure family and its envelope
  set Fam : Set (M → ℝ) := {u | MSubharmonicOn u Wset ∧ (∀ y ∈ Wset, u y ≤ 1)
      ∧
    ∃ K : Set M, IsCompact K ∧ ∀ y ∈ Wset, y ∉ K → u y = 0} with hFam
  have h0Fam : (fun _ : M ↦ (0 : ℝ)) ∈ Fam := by
    refine ⟨fun y _ ↦ ?_, fun y _ ↦ by norm_num, ∅, isCompact_empty, fun y _ _ ↦ rfl⟩
    exact (mharmonicAt_const (a := (0 : ℝ))).msubharmonicAt
  set omeg : M → ℝ := fun y ↦ sSup ((fun u ↦ u y) '' Fam) with homeg
  have hFamne : ∀ y : M, ((fun u ↦ u y) '' Fam).Nonempty :=
    fun y ↦ ⟨0, (fun _ : M ↦ (0 : ℝ)), h0Fam, rfl⟩
  have hFamBdd : ∀ y ∈ Wset, BddAbove ((fun u ↦ u y) '' Fam) := by
    intro y hy
    refine ⟨1, ?_⟩
    rintro b ⟨u, hu, rfl⟩
    exact hu.2.1 y hy
  have homegle1 : ∀ y ∈ Wset, omeg y ≤ 1 := by
    intro y hy
    refine csSup_le (hFamne y) ?_
    rintro b ⟨u, hu, rfl⟩
    exact hu.2.1 y hy
  have homegge : ∀ y ∈ Wset, ∀ u ∈ Fam, u y ≤ omeg y :=
    fun y hy u hu ↦ le_csSup (hFamBdd y hy) ⟨u, hu, rfl⟩
  have homegge0 : ∀ y ∈ Wset, 0 ≤ omeg y :=
    fun y hy ↦ homegge y hy _ h0Fam
  -- Max-closure of the family.
  have hFammax : ∀ u₁ ∈ Fam, ∀ u₂ ∈ Fam, (fun y ↦ max (u₁ y) (u₂ y)) ∈ Fam := by
    rintro u₁ ⟨hs₁, hb₁, K₁, hK₁, hz₁⟩ u₂ ⟨hs₂, hb₂, K₂, hK₂, hz₂⟩
    refine ⟨fun y hy ↦ (hs₁ y hy).max (hs₂ y hy), fun y hy ↦ max_le (hb₁ y hy) (hb₂ y
        hy),
      K₁ ∪ K₂, hK₁.union hK₂, ?_⟩
    intro y hy hyK
    change max (u₁ y) (u₂ y) = 0
    rw [hz₁ y hy (fun h ↦ hyK (Or.inl h)), hz₂ y hy (fun h ↦ hyK (Or.inr h))]
    exact max_self 0
  -- ## Perron: the envelope is harmonic on the region
  have homegHarm : MHarmonicOn omeg Wset := by
    intro x hx
    set ex : OpenPartialHomeomorph M ℂ := chartAt ℂ x with hex
    have hxsrc : x ∈ ex.source := by rw [hex]; exact mem_chart_source ℂ x
    have hexatlas : ex ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M := by
      rw [hex]; exact IsManifold.chart_mem_maximalAtlas x
    set cx : ℂ := ex x with hcx
    have hop : IsOpen (ex.target ∩ ex.symm ⁻¹' Wset) := ex.isOpen_inter_preimage_symm hWopen
    have hmem : cx ∈ ex.target ∩ ex.symm ⁻¹' Wset := by
      refine ⟨by rw [hcx]; exact ex.map_source hxsrc, ?_⟩
      rw [Set.mem_preimage, hcx, ex.left_inv hxsrc]
      exact hx
    obtain ⟨ρb, hρb, hρbsub⟩ := nhds_basis_closedBall.mem_iff.1 (hop.mem_nhds hmem)
    set ρ : ℝ := ρb / 2 with hρdef
    have hρ : 0 < ρ := by positivity
    have hρlt : ρ < ρb := by rw [hρdef]; linarith
    have hballtgt : ball cx ρb ⊆ ex.target :=
      fun w hw ↦ (hρbsub (ball_subset_closedBall hw)).1
    have hballW : ∀ w ∈ ball cx ρb, ex.symm w ∈ Wset := by
      intro w hw
      have := (hρbsub (ball_subset_closedBall hw)).2
      rwa [Set.mem_preimage] at this
    have hcbρ : closedBall cx ρ ⊆ ball cx ρb := closedBall_subset_ball hρlt
    have hsphρ : sphere cx ρ ⊆ ball cx ρb := sphere_subset_closedBall.trans hcbρ
    -- (P1) chart reading of a family member is subharmonic on the chart ball.
    have hread : ∀ u : M → ℝ, MSubharmonicOn u Wset →
        SubharmonicOn (u ∘ ex.symm) (ball cx ρb) := by
      intro u hu
      have hkey : ∀ w ∈ ball cx ρb, ∃ r' > 0,
          SubharmonicOn (u ∘ ex.symm) (ball w r') := by
        intro w hw
        have hwt : w ∈ ex.target := hballtgt hw
        have hwsrc : ex.symm w ∈ ex.source := ex.map_target hwt
        have hws : ex.symm w ∈ Wset := hballW w hw
        obtain ⟨r', hr', -, hsh⟩ :=
          (msubharmonicAt_iff_of_mem_maximalAtlas hexatlas hwsrc).mp (hu _ hws)
        rw [ex.right_inv hwt] at hsh
        exact ⟨r', hr', hsh⟩
      apply subharmonicOn_of_locally isOpen_ball
      · intro w hw
        obtain ⟨r', hr', hsh⟩ := hkey w hw
        exact (hsh.1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).continuousWithinAt
      · intro w hw
        obtain ⟨r', hr', hsh⟩ := hkey w hw
        refine ⟨r', hr', ?_⟩
        intro r hr0 hrr' _
        exact hsh.2 w (mem_ball_self hr') r hr0 (closedBall_subset_ball hrr')
    -- (P2) Poisson modification is monotone in the boundary data.
    have hpmono : ∀ pf qf : ℂ → ℝ, ContinuousOn pf (sphere cx ρ) →
        ContinuousOn qf (sphere cx ρ) → (∀ s ∈ sphere cx ρ, pf s ≤ qf s) →
        ∀ w ∈ ball cx ρ,
          RiemannDynamics.poissonModify pf cx ρ w ≤ RiemannDynamics.poissonModify qf cx ρ w := by
      intro pf qf hpc hqc hpq w hw
      simp only [RiemannDynamics.poissonModify, ite_eq_left hw, poissonIntegral]
      have hwlt : ‖w - cx‖ < ρ := by rw [← dist_eq_norm]; exact mem_ball.1 hw
      have hkcont : ContinuousOn (fun s ↦ poissonKernel cx w s) (sphere cx ρ) := by
        rw [poissonKernel_eq_re_herglotzRieszKernel]
        apply Complex.continuous_re.comp_continuousOn
        rw [herglotzRieszKernel_fun_def]
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro s hs
        have hsn : ‖s - cx‖ = ρ := by
          rw [← dist_eq_norm]; simpa using (Metric.mem_sphere.1 hs)
        intro hcontra
        have : s - cx = w - cx := by linear_combination (norm := ring_nf) hcontra
        rw [this] at hsn; rw [hsn] at hwlt; linarith
      have hci_p : CircleIntegrable (fun s ↦ poissonKernel cx w s * pf s) cx ρ :=
        (hkcont.mul hpc).circleIntegrable hρ.le
      have hci_q : CircleIntegrable (fun s ↦ poissonKernel cx w s * qf s) cx ρ :=
        (hkcont.mul hqc).circleIntegrable hρ.le
      have hker_nn : ∀ s ∈ sphere cx |ρ|, 0 ≤ poissonKernel cx w s := by
        intro s hs
        rw [abs_of_pos hρ] at hs
        have hzc : ‖s - cx‖ = ρ := by
          rw [← dist_eq_norm]; simpa using (Metric.mem_sphere.1 hs)
        rw [poissonKernel_def]
        apply div_nonneg _ (by positivity)
        have : ‖w - cx‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwlt.le 2
        rw [hzc]; linarith
      apply Real.circleAverage_mono hci_p hci_q
      intro s hs
      apply mul_le_mul_of_nonneg_left _ (hker_nn s hs)
      exact hpq s (by rwa [abs_of_pos hρ] at hs)
    -- Plane bound: the modification of data `≤ 1` stays `≤ 1` inside the disk.
    have hPMle1 : ∀ u : M → ℝ, MSubharmonicOn u Wset → (∀ y ∈ Wset, u y ≤ 1)
        →
        ∀ w ∈ ball cx ρ, RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ w ≤ 1 := by
      intro u husub hule w hw
      have hPMsub : SubharmonicOn
          (RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ) (ball cx ρb) :=
        (hread u husub).poissonModify hρ hcbρ
      have hcont : ContinuousOn (RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ)
          (closure (ball cx ρ)) := by
        rw [closure_ball cx hρ.ne']
        exact hPMsub.1.mono (closedBall_subset_ball hρlt)
      have hfr : ∀ ζ ∈ frontier (ball cx ρ),
          RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ ζ ≤ 1 := by
        intro ζ hζ
        rw [frontier_ball cx hρ.ne'] at hζ
        have hnb : ζ ∉ ball cx ρ := by
          rw [mem_ball, Metric.mem_sphere.1 hζ]; exact lt_irrefl _
        have h1 : RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ ζ = u (ex.symm ζ) := by
          simp only [RiemannDynamics.poissonModify, ite_eq_right hnb]; rfl
        rw [h1]
        exact hule _ (hballW ζ (hsphρ hζ))
      exact (subMono _ _ _ hPMsub (ball_subset_ball hρlt.le)).le_of_frontier_le
        isOpen_ball isBounded_ball hcont hfr w hw
    -- (P3) the surface transplant of the Poisson modification.
    set Breg : Set M := ex.symm '' ball cx ρ with hBreg
    set Bcl : Set M := ex.symm '' closedBall cx ρ with hBcl
    have hcbtgt : closedBall cx ρ ⊆ ex.target := hcbρ.trans hballtgt
    have hBclcomp : IsCompact Bcl :=
      (isCompact_closedBall cx ρ).image_of_continuousOn (ex.continuousOn_symm.mono hcbtgt)
    have hBclW : Bcl ⊆ Wset := by
      rintro y ⟨w, hw, rfl⟩
      exact hballW w (hcbρ hw)
    have hBregBcl : Breg ⊆ Bcl := Set.image_mono ball_subset_closedBall
    set mdf : (M → ℝ) → M → ℝ := fun u y ↦
      if y ∈ ex.source ∧ ex y ∈ ball cx ρ then
        RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ (ex y) else u y with hmdf
    -- `mdf u = u` off the compact `Bcl`.
    have hmdfoff : ∀ u : M → ℝ, ∀ y : M, y ∉ Bcl → mdf u y = u y := by
      intro u y hy
      rw [hmdf]
      simp only
      rw [ite_eq_right]
      rintro ⟨hys, hyb⟩
      exact hy ⟨ex y, ball_subset_closedBall hyb, ex.left_inv hys⟩
    -- Value of the transplant inside the modified region.
    have hmdfval : ∀ u : M → ℝ, ∀ w ∈ ball cx ρ,
        mdf u (ex.symm w) = RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ w := by
      intro u w hw
      have hwt : w ∈ ex.target := hballtgt (ball_subset_ball hρlt.le hw)
      have h1 : ex.symm w ∈ ex.source := ex.map_target hwt
      rw [hmdf]
      simp only
      rw [ite_eq_left ⟨h1, by rwa [ex.right_inv hwt]⟩, ex.right_inv hwt]
    -- The transplant reading agrees with the plane modification.
    have hmdfread : ∀ u : M → ℝ, Set.EqOn (mdf u ∘ ex.symm)
        (RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ) (ball cx ρb) := by
      intro u w hw
      have hwt : w ∈ ex.target := hballtgt hw
      have h1 : ex.symm w ∈ ex.source := ex.map_target hwt
      by_cases hwb : w ∈ ball cx ρ
      · exact hmdfval u w hwb
      · have h2 : mdf u (ex.symm w) = u (ex.symm w) := by
          rw [hmdf]
          simp only
          rw [ite_eq_right]
          rintro ⟨-, hyb⟩
          rw [ex.right_inv hwt] at hyb
          exact hwb hyb
        have h3 : RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ w = u (ex.symm w) := by
          simp only [RiemannDynamics.poissonModify, ite_eq_right hwb]; rfl
        rw [Function.comp_apply, h2, h3]
    -- Membership of the transplant in the family.
    have hmdfmem : ∀ u ∈ Fam, mdf u ∈ Fam := by
      rintro u ⟨husub, hule, Ku, hKu, hKuz⟩
      have hPMsub : SubharmonicOn
          (RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ) (ball cx ρb) :=
        (hread u husub).poissonModify hρ hcbρ
      refine ⟨?_, ?_, Ku ∪ Bcl, hKu.union hBclcomp, ?_⟩
      · -- subharmonicity of the transplant
        intro y hy
        by_cases hyB : y ∈ Bcl
        · obtain ⟨wy, hwy, rfl⟩ := hyB
          have hwyt : wy ∈ ex.target := hcbtgt hwy
          have hysrc : ex.symm wy ∈ ex.source := ex.map_target hwyt
          rw [msubharmonicAt_iff_of_mem_maximalAtlas hexatlas hysrc]
          have hwyb : ex (ex.symm wy) ∈ ball cx ρb := by
            rw [ex.right_inv hwyt]
            exact hcbρ hwy
          set r' : ℝ := ρb - dist (ex (ex.symm wy)) cx with hr'
          have hr'pos : 0 < r' := by
            rw [hr']
            have := mem_ball.1 hwyb
            linarith
          have hr'sub : ball (ex (ex.symm wy)) r' ⊆ ball cx ρb := by
            apply ball_subset_ball'
            rw [hr']
            ring_nf
            exact le_rfl
          refine ⟨r', hr'pos, hr'sub.trans hballtgt, ?_⟩
          exact transfer _ _ _ _ hPMsub hr'sub (fun w hw ↦ (hmdfread u (hr'sub hw)).symm)
        · have hbase := husub y hy
          apply msubCongr u (mdf u) y hbase
          filter_upwards [hBclcomp.isClosed.isOpen_compl.mem_nhds hyB] with z hz
          exact (hmdfoff u z hz).symm
      · -- the transplant stays `≤ 1`
        intro y hy
        by_cases hyc : y ∈ ex.source ∧ ex y ∈ ball cx ρ
        · have h1 : mdf u y = RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ (ex y) := by
            rw [hmdf]; simp only; rw [ite_eq_left hyc]
          rw [h1]
          exact hPMle1 u husub hule (ex y) hyc.2
        · have h1 : mdf u y = u y := by
            rw [hmdf]; simp only; rw [ite_eq_right hyc]
          rw [h1]
          exact hule y hy
      · -- vanishing off a compact set
        intro y hy hyK
        rw [hmdfoff u y (fun h ↦ hyK (Or.inr h))]
        exact hKuz y hy (fun h ↦ hyK (Or.inl h))
    -- The transplant dominates the member.
    have hmdfge : ∀ u ∈ Fam, ∀ y ∈ Wset, u y ≤ mdf u y := by
      rintro u ⟨husub, -, -⟩ y hy
      by_cases hyc : y ∈ ex.source ∧ ex y ∈ ball cx ρ
      · have h1 : mdf u y = RiemannDynamics.poissonModify (u ∘ ex.symm) cx ρ (ex y) := by
          rw [hmdf]; simp only; rw [ite_eq_left hyc]
        rw [h1]
        have h2 := poissonModify_ge (hread u husub) hρ hcbρ (ex y)
          (ball_subset_ball hρlt.le hyc.2)
        rwa [Function.comp_apply, ex.left_inv hyc.1] at h2
      · have h1 : mdf u y = u y := by rw [hmdf]; simp only; rw [ite_eq_right hyc]
        rw [h1]
    -- (P4) running maxima.
    set rmax : (ℕ → M → ℝ) → ℕ → M → ℝ :=
      fun g ↦ fun k ↦ Nat.rec (g 0) (fun n acc ↦ fun y ↦ max (acc y) (g (n + 1) y)) k
      with hrmax
    have hrmax_mem : ∀ (g : ℕ → M → ℝ), (∀ n, g n ∈ Fam) →
        ∀ k, rmax g k ∈ Fam := by
      intro g hg k
      induction k with
      | zero => exact hg 0
      | succ n ih => exact hFammax _ ih _ (hg (n + 1))
    have hrmax_ge : ∀ (g : ℕ → M → ℝ) (k : ℕ) (y : M),
        g k y ≤ rmax g k y := by
      intro g k y
      cases k with
      | zero => simp [hrmax]
      | succ n => exact le_max_right _ _
    have hrmax_mono : ∀ (g : ℕ → M → ℝ) (y : M),
        Monotone (fun k ↦ rmax g k y) := by
      intro g y
      apply monotone_nat_of_le_succ
      intro n
      exact le_max_left _ _
    have hrmax_data_mono : ∀ (g₁ g₂ : ℕ → M → ℝ), (∀ n y, g₁ n y ≤ g₂
        n y) →
        ∀ k y, rmax g₁ k y ≤ rmax g₂ k y := by
      intro g₁ g₂ hle k y
      induction k with
      | zero => exact hle 0 y
      | succ n ih => exact max_le_max ih (hle (n + 1) y)
    -- (P5) maximizing sequences.
    have hmaxseq : ∀ q ∈ Wset, ∃ s : ℕ → M → ℝ, (∀ n, s n ∈ Fam) ∧
        Tendsto (fun n ↦ s n q) atTop (𝓝 (omeg q)) := by
      intro q hq
      obtain ⟨a, -, hatends, hamem⟩ :=
        exists_seq_tendsto_sSup (hFamne q) (hFamBdd q hq)
      have hchoose : ∀ n, ∃ v ∈ Fam, v q = a n := fun n ↦ hamem n
      choose s hs hsval using hchoose
      refine ⟨s, hs, ?_⟩
      have : (fun n ↦ s n q) = a := funext fun n ↦ hsval n
      rw [this]
      exact hatends
    -- (P6) the harmonic limit construction on the chart disk.
    have hbuild : ∀ (g : ℕ → M → ℝ), (∀ n, g n ∈ Fam) →
        ∃ V : ℂ → ℝ, HarmonicOnNhd V (ball cx ρ) ∧
          (∀ y : M, y ∈ ex.source → ex y ∈ ball cx ρ →
            V (ex y) ≤ omeg y ∧ ∀ k, g k y ≤ V (ex y)) ∧
          V = fun w ↦ ⨆ k, RiemannDynamics.poissonModify (rmax g k ∘ ex.symm) cx ρ w := by
      intro g hg
      set Vseq : ℕ → ℂ → ℝ :=
        fun k ↦ RiemannDynamics.poissonModify (rmax g k ∘ ex.symm) cx ρ with hVseq
      have hrm_mem : ∀ k, rmax g k ∈ Fam := hrmax_mem g hg
      have hrm_read : ∀ k, SubharmonicOn (rmax g k ∘ ex.symm) (ball cx ρb) :=
        fun k ↦ hread _ (hrm_mem k).1
      have hVharm : ∀ k, HarmonicOnNhd (Vseq k) (ball cx ρ) :=
        fun k ↦ poissonModify_harmonicOn (hrm_read k) hρ hcbρ
      -- the plane value equals the surface transplant inside the disk
      have hVsurf : ∀ k, ∀ w ∈ ball cx ρ, Vseq k w = mdf (rmax g k) (ex.symm w) :=
        fun k w hw ↦ (hmdfval (rmax g k) w hw).symm
      have hVle : ∀ k, ∀ w ∈ ball cx ρ, Vseq k w ≤ omeg (ex.symm w) := by
        intro k w hw
        rw [hVsurf k w hw]
        exact homegge _ (hballW w (ball_subset_ball hρlt.le hw)) _
          (hmdfmem _ (hrm_mem k))
      have hVmono : ∀ w ∈ ball cx ρ, Monotone (fun k ↦ Vseq k w) := by
        intro w hw
        apply monotone_nat_of_le_succ
        intro k
        exact hpmono _ _ ((hrm_read k).1.mono hsphρ) ((hrm_read (k + 1)).1.mono hsphρ)
          (fun s _ ↦ hrmax_mono g (ex.symm s) (Nat.le_succ k)) w hw
      have hVbdd : ∀ w ∈ ball cx ρ, BddAbove (Set.range fun k ↦ Vseq k w) := by
        intro w hw
        exact ⟨omeg (ex.symm w), by rintro b ⟨k, rfl⟩; exact hVle k w hw⟩
      set V : ℂ → ℝ := fun w ↦ ⨆ k, Vseq k w with hV
      have htends : ∀ w ∈ ball cx ρ, Tendsto (fun k ↦ Vseq k w) atTop (𝓝 (V w)) :=
        fun w hw ↦ tendsto_atTop_ciSup (hVmono w hw) (hVbdd w hw)
      have hbddV : ∀ w ∈ ball cx ρ, ∀ k, Vseq k w ≤ V w :=
        fun w hw k ↦ le_ciSup (hVbdd w hw) k
      have hVlim : HarmonicOnNhd V (ball cx ρ) :=
        harmonicOnNhd_of_monotone_tendsto hVharm hVmono hbddV htends
      refine ⟨V, hVlim, ?_, rfl⟩
      intro y hysrc hyball
      have hywt : y = ex.symm (ex y) := (ex.left_inv hysrc).symm
      have hyW : y ∈ Wset := by
        rw [hywt]
        exact hballW _ (ball_subset_ball hρlt.le hyball)
      constructor
      · refine ciSup_le fun k ↦ ?_
        have := hVle k (ex y) hyball
        rwa [← hywt] at this
      · intro k
        calc g k y ≤ rmax g k y := hrmax_ge g k y
          _ ≤ mdf (rmax g k) y := hmdfge _ (hrm_mem k) y hyW
          _ = Vseq k (ex y) := by rw [hVsurf k (ex y) hyball, ← hywt]
          _ ≤ V (ex y) := hbddV (ex y) hyball k
    -- assemble: the envelope agrees with a harmonic function near `x`.
    obtain ⟨g0, hg0mem, hg0t⟩ := hmaxseq x hx
    obtain ⟨V, hVharm, hVprop, hVeq⟩ := hbuild g0 hg0mem
    have hcxball : ex x ∈ ball cx ρ := by rw [← hcx]; exact mem_ball_self hρ
    have hVcx : V (ex x) = omeg x := by
      apply le_antisymm (hVprop x hxsrc hcxball).1
      refine le_of_tendsto_of_tendsto hg0t tendsto_const_nhds ?_
      filter_upwards with k using (hVprop x hxsrc hcxball).2 k
    have hVeqomeg : ∀ y : M, y ∈ ex.source → ex y ∈ ball cx ρ →
        V (ex y) = omeg y := by
      intro q hqsrc hqball
      rcases lt_or_eq_of_le (hVprop q hqsrc hqball).1 with hlt | heq
      · exfalso
        have hqW : q ∈ Wset := by
          have : q = ex.symm (ex q) := (ex.left_inv hqsrc).symm
          rw [this]
          exact hballW _ (ball_subset_ball hρlt.le hqball)
        obtain ⟨g1, hg1mem, hg1t⟩ := hmaxseq q hqW
        set gc : ℕ → M → ℝ := fun n y ↦ max (g0 n y) (g1 n y) with hgc
        have hgcmem : ∀ n, gc n ∈ Fam := fun n ↦ hFammax _ (hg0mem n) _ (hg1mem n)
        obtain ⟨Q, hQharm, hQprop, hQeq⟩ := hbuild gc hgcmem
        have hQcx : Q (ex x) = omeg x := by
          apply le_antisymm (hQprop x hxsrc hcxball).1
          refine le_of_tendsto_of_tendsto hg0t tendsto_const_nhds ?_
          filter_upwards with k using
            le_trans (le_max_left _ _) ((hQprop x hxsrc hcxball).2 k)
        have hQq : Q (ex q) = omeg q := by
          apply le_antisymm (hQprop q hqsrc hqball).1
          refine le_of_tendsto_of_tendsto hg1t tendsto_const_nhds ?_
          filter_upwards with k using
            le_trans (le_max_right _ _) ((hQprop q hqsrc hqball).2 k)
        have hQgeV : ∀ w ∈ ball cx ρ, V w ≤ Q w := by
          intro w hw
          rw [hVeq, hQeq]
          have hbdd2 : BddAbove (Set.range fun k ↦
              RiemannDynamics.poissonModify (rmax gc k ∘ ex.symm) cx ρ w) := by
            refine ⟨omeg (ex.symm w), ?_⟩
            rintro b ⟨k, rfl⟩
            change RiemannDynamics.poissonModify (rmax gc k ∘ ex.symm) cx ρ w
              ≤ omeg (ex.symm w)
            rw [← hmdfval (rmax gc k) w hw]
            exact homegge _ (hballW w (ball_subset_ball hρlt.le hw)) _
              (hmdfmem _ (hrmax_mem gc hgcmem k))
          refine ciSup_mono hbdd2 fun k ↦ ?_
          apply hpmono _ _ ((hread _ (hrmax_mem g0 hg0mem k).1).1.mono hsphρ)
            ((hread _ (hrmax_mem gc hgcmem k).1).1.mono hsphρ) _ w hw
          intro s _
          exact hrmax_data_mono g0 gc (fun n y ↦ le_max_left _ _) k (ex.symm s)
        have hDharm : HarmonicOnNhd (fun w ↦ Q w - V w) (ball cx ρ) := by
          exact hQharm.sub hVharm
        have hDnn : ∀ w ∈ ball cx ρ, 0 ≤ Q w - V w := fun w hw ↦ by
          linarith [hQgeV w hw]
        have hD0 : Q (ex x) - V (ex x) = 0 := by rw [hQcx, hVcx, sub_self]
        have hzero := harmonic_eq_zero_of_nonneg_eq_zero isOpen_ball
          (convex_ball cx ρ).isPreconnected hDharm hDnn hcxball hD0
        have := hzero (ex q) hqball
        have hQV : Q (ex q) = V (ex q) := by linarith
        rw [← hQq, hQV] at hlt
        exact lt_irrefl _ hlt
      · exact heq
    -- transfer harmonicity to the envelope through the chart.
    have hev : V =ᶠ[𝓝 cx] (omeg ∘ ex.symm) := by
      have hb1 : ball cx ρ ∈ 𝓝 cx := isOpen_ball.mem_nhds (mem_ball_self hρ)
      filter_upwards [hb1] with w hw
      have hwt : w ∈ ex.target := hballtgt (ball_subset_ball hρlt.le hw)
      have h1 : ex.symm w ∈ ex.source := ex.map_target hwt
      have h2 : ex (ex.symm w) ∈ ball cx ρ := by rwa [ex.right_inv hwt]
      have := hVeqomeg (ex.symm w) h1 h2
      rw [ex.right_inv hwt] at this
      exact this
    have hgoal : HarmonicAt (omeg ∘ ex.symm) cx :=
      (harmonicAt_congr_nhds hev).mp (hVharm cx (mem_ball_self hρ))
    rw [hex, hcx] at hgoal
    exact hgoal
  exact ⟨homegHarm, fun x hx => ⟨homegge0 x hx, homegle1 x hx⟩⟩

end MCWDClassification
