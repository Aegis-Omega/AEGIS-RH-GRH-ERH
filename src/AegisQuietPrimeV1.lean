/-
AEGIS Ω. Discharge the arithmetic subsequence condition. The heavy
finite geometry and adelic estimate are due to OpenAI, openai/math
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0): specifically
hasDigitPrimes, arithmeticBound, gainLowerBound and the elementary
Chebotarev deduction from the prime analytic hypotheses. No critical
line theorem is imported. See also their finite comparison argument.
-/
module

public import AegisPersistentBandV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

@[expose] public section

open Filter NumberField
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
namespace AegisOmega.Inert
variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

theorem finite_cap (hK : Chebotarev K) (Q : DigitPrime K)
    (hq : 1000000 ≤ Q.q) (g : Gal(K/ℚ)) (P : ScaleParams) :
    ∀ᶠ b : ℕ in atTop, ∀ s : Scale Q.q P, s.b = b → ¬s.Excess g⁻¹ := by
  obtain ⟨H, J, hprice⟩ := arithmeticBound K hK Q
  obtain ⟨C, grow⟩ := gainLowerBound K Q hq P H J
  obtain ⟨B, cap⟩ := hprice P g⁻¹ C
  rw [← eventually_comap]
  filter_upwards [grow (B+1), cap] with s witness bound he
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, ha, high⟩ := witness
  exact (lt_add_one B).not_ge (high.trans (bound he ha))

theorem auxiliary (hK : FrobAnalytic K) :
    ∃ q : ℕ, 1 < q ∧ ∀ g : Gal(K/ℚ), Quiet K q g := by
  obtain ⟨Q,hQ⟩ := hasDigitPrimes K 1000000
  have hq := Q.prime_q.one_lt
  refine ⟨Q.q, hq, fun g => Eventually.frequently (Eventually.of_forall fun _ P _ => ?_)⟩
  exact ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
    (finite_cap K (chebotarev K hK) Q hQ.le g P)).frequently

#print axioms finite_cap
#print axioms auxiliary
end AegisOmega.Inert
