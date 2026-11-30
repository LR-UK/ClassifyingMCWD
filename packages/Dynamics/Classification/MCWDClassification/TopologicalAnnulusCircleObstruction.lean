module
public import MCWDClassification.AnnularTopology
public import MCWDClassification.CircleRealNonembedding
public import MCWDClassification.PuncturedRadialCircle

@[expose] public section
open Set Function Metric
open scoped Topology
noncomputable section
namespace MCWDClassification

/-- Annular topology supplies an actual circle retract. The existing real
circle-cover obstruction therefore excludes simple connectivity, including
the punctured-disc case r=0. -/
theorem not_simplyConnectedSpace_of_isDoublyConnected
    (X : Type*) [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (hX : IsDoublyConnected X) : ¬ SimplyConnectedSpace X := by
  intro hsc
  let : SimplyConnectedSpace X := hsc
  obtain ⟨r,hr,hr1,⟨e⟩⟩ := hX
  let ρ : ℝ := (r+1)/2
  have hρ : 0 < ρ := by dsimp only [ρ];linarith
  have hrρ : r < ρ := by dsimp only [ρ];linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ];linarith
  have hnorm (c : Circle) : ‖ρ • (c : ℂ)‖ = ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,Circle.norm_coe,mul_one]
  let s : Circle → X := fun c => e.symm ⟨ρ • (c : ℂ),by
    change r < ‖ρ • (c : ℂ)‖ ∧ ‖ρ • (c : ℂ)‖ < 1
    rw [hnorm];exact ⟨hrρ,hρ1⟩⟩
  have hsmul : Continuous (fun c : Circle => ρ • (c : ℂ)) :=
    (continuous_const : Continuous (fun _ : Circle => ρ)).smul continuous_subtype_val
  have hs : Continuous s := e.symm.continuous.comp (hsmul.subtype_mk _)
  have hne (x : X) : ((e x : {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}) : ℂ) ≠ 0 := by
    exact norm_pos_iff.mp (hr.trans_lt (e x).property.1)
  let f : X → Circle := fun x => puncturedRadialCircle 0 ⟨(e x : ℂ),hne x⟩
  have hf : Continuous f := (continuous_puncturedRadialCircle 0).comp
    ((continuous_subtype_val.comp e.continuous).subtype_mk _)
  have hfs (c : Circle) : f (s c) = c := by
    apply Subtype.ext
    change ‖((e (s c) : ℂ))-0‖⁻¹ • (((e (s c) : ℂ))-0) = (c : ℂ)
    have he : (e (s c) : ℂ) = ρ • (c : ℂ) := congrArg Subtype.val (e.apply_symm_apply _)
    rw [he,sub_zero,hnorm,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
  exact no_circle_embedding_through_simplyConnected f s hf hs (fun a b h => by
    change f (s a) = f (s b) at h
    simpa only [hfs] using h)
end MCWDClassification
