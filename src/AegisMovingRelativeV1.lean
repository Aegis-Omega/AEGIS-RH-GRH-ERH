/-
AEGIS Ω. Remove all Frobenius elements fixing the embedded field.
Only the moving classes pay. The base order stays symbolic here.
-/
module

public import AegisMovingCapV1
public import AegisMovingOrderV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Continuation

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField Module
open scoped Classical
noncomputable section
namespace AegisOmega.Moving
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [IsGalois ℚ K]

open Inert

/-- Relative order identity in the open right half of the strip.
The rational order is *not* assumed zero, nor is an RH theorem imported. -/
theorem relative_order (i : k →+* K) {f : ℂ → ℂ} (hf : IsContinuation k f)
    (hK : FrobAnalytic K) {z : ℂ} (hl : 1/2 < z.re) (hu : z.re < 1) :
    ((meromorphicOrderAt (meromorphicZeta f) z).untop₀ : ℂ) =
      (finrank ℚ k : ℂ) * ordL trivial z := by
  let := Fintype.ofFinite Gal(K/ℚ)
  let u : Movers i → Gal(K/ℚ) := Subtype.val
  obtain ⟨q,hq,cap⟩ := moving_cap hK u
  choose r hr using hK
  have hv : ∀ g : Movers i, r g.val z = 0 :=
    family_vanish u (r := fun g => r g.val) (fun g => hr g.val)
      (fun _ a b c => real_sum_nonneg hr i hf a b c) hq cap hl hu
  have hn : z ≠ 1 := fun h => by simp [h] at hu
  simpa only [hv, Finset.sum_const_zero, zres, pole, ite_eq_right hn, zero_sub, neg_neg] using
    (shifted_order hr i hf hl).symm

#print axioms relative_order
end AegisOmega.Moving
