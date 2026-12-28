/-
AEGIS Ω. Evaluation at the actual Research Lanes notion of continuation.
Copy the AEGIS off_one_ext argument from AegisScaleCyclotomicV1.
Transport arbitrary universe levels by bijections on ideal norm fibres.
-/
module

public import AegisERH.Reduction
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

@[expose] public section
open Complex NumberField Ideal AegisERH
open OAI.NumberTheory.ExtendedRiemannHypothesis
noncomputable section
namespace AegisOmega.Moving
lemma off_one_ext {V W : ℂ → ℂ}
    (hV : DifferentiableOn ℂ V {1}ᶜ) (hW : DifferentiableOn ℂ W {1}ᶜ)
    (he : ∀ z : ℂ, 1 < z.re → V z = W z) :
    Set.EqOn V W {1}ᶜ := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (hV.analyticOnNhd isOpen_compl_singleton) (hW.analyticOnNhd isOpen_compl_singleton)
    hpc (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_
  refine Filter.eventually_of_mem (U := {z : ℂ | 1 < z.re}) ?_ (fun t ht => he t ht)
  exact (continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
    (show (2 : ℂ).re ∈ Set.Ioi 1 by norm_num)

theorem norm_fibre {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
    (e : k ≃+* K) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 k) // absNorm I = n} =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  let f := RingOfIntegers.mapRingEquiv e
  apply Nat.card_congr
  refine Equiv.subtypeEquiv f.idealComapOrderIso.symm.toEquiv ?_
  intro I
  have hm : absNorm I = absNorm (f.idealComapOrderIso.symm I) := by
    rw [absNorm_apply, absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    apply Nat.card_congr
    apply RingEquiv.toEquiv
    apply Ideal.quotientEquiv _ _ f
    rw [RingEquiv.idealComapOrderIso_symm_apply]
    rfl
  exact iff_of_eq (congrArg (· = n) hm)

theorem transport {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K]
    (e : k ≃+* K) : dedekindZeta k = dedekindZeta K := by
  unfold dedekindZeta
  simp only [norm_fibre e]

theorem canonical {k : Type} [Field k] [NumberField k] {f : ℂ → ℂ}
    (hf : IsContinuation k f) : IsDedekindZeta k (meromorphicZeta f) := by
  refine ⟨fun z hz => (hf.analyticAt hz).differentiableAt.differentiableWithinAt, ?_⟩
  intro s h
  have hn : s ≠ 1 := fun q => by simp [q] at h
  rw [meromorphicZeta,hf.eqOn s h,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]

theorem agrees {k : Type} [Field k] [NumberField k] {f Z : ℂ → ℂ}
    (hf : IsContinuation k f) (hZ : IsDedekindZeta k Z) :
    Set.EqOn Z (meromorphicZeta f) {1}ᶜ :=
  off_one_ext hZ.1 (canonical hf).1 fun z hz => (hZ.2 z hz).trans ((canonical hf).2 z hz).symm

#print axioms norm_fibre
#print axioms transport
#print axioms agrees
end AegisOmega.Moving
