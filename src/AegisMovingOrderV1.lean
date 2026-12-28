/-
AEGIS Ω. Shift the residue from the pointwise stabilizer to its complement.
The subgroup identity frobZeta and zeta_hasResidues are from OpenAI's
openai/math 0a7d702b, Apache-2.0. Keep the actual meromorphic order.
-/
module

public import AegisMovingMassV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobZeta
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Zeta

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField Module Finset
open scoped Classical
noncomputable section
namespace AegisOmega.Moving
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K] [Fintype Gal(K/ℚ)]

def Fix (i : k →+* K) (g : Gal(K/ℚ)) : Prop := ∀ x, g (i x) = i x
abbrev Movers (i : k →+* K) := {g : Gal(K/ℚ) // ¬Fix i g}

omit [NumberField k] [IsGalois ℚ K] [Fintype Gal(K/ℚ)] in
theorem never_identity {i : k →+* K} (g : Movers i) : g.val ≠ 1 := by
  intro h
  exact g.property (fun x => by rw [h]; rfl)

variable {r : Gal(K/ℚ) → ℂ → ℂ}
    (hr : ∀ g, PrimeAnalytic (primeWeight g) (r g) (finrank ℚ K))
    (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)

include hr hf in
theorem shifted_order {z : ℂ} (hl : 1/2 < z.re) :
    (finrank ℚ k : ℂ) * ((∑ g : Movers i, r g.val z) - Inert.zres z) =
      ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) := by
  have h := (frobZeta i hr).unique (zeta_hasResidues hf) hl
  change (finrank ℚ k : ℂ) * (∑ g, if Fix i g then r g z else 0) =
    -((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) at h
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ g, g ∈ univ.filter (Fix i) ↔ Fix i g)] at h
  rw [← total_residue hr hl,
    ← Fintype.sum_subtype_add_sum_subtype (Fix i) (fun g => r g z)]
  change (finrank ℚ k : ℂ) * (_ - ((∑ g : {g // Fix i g}, r g.val z) +
    (∑ g : Movers i, r g.val z))) = _
  rw [sub_add_cancel_right, mul_neg, h, neg_neg]

include hr hf in
theorem real_moving_order {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hi : z.im = 0) :
    (finrank ℚ k : ℂ) * (∑ g : Movers i, r g.val z) =
      ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) := by
  have h := shifted_order hr i hf hl
  rw [real_zero hl hu hi, sub_zero] at h
  exact h

include hr hf in
theorem real_sum_nonneg {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) (hi : z.im = 0) :
    0 ≤ (∑ g : Movers i, r g.val z).re := by
  have hv : z ≠ 1 := fun e => by simp [e] at hu
  have h := congrArg Complex.re (real_moving_order hr i hf hl hu hi)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.intCast_re] at h
  have hd : 0 < (finrank ℚ k : ℝ) := by exact_mod_cast finrank_pos
  apply nonneg_of_mul_nonneg_right _ hd
  rw [h]
  exact_mod_cast (WithTop.untop₀_nonneg.mpr (hf.analyticAt hv).meromorphicOrderAt_nonneg)

#print axioms shifted_order
#print axioms real_moving_order
#print axioms real_sum_nonneg
end AegisOmega.Moving

