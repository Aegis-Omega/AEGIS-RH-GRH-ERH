/-
AEGIS Ω. The pointwise stabilizer of k is omitted from the family.
Unconditional continuation and Frobenius input from openai/math
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache 2.0). The normal
closure construction follows the one used there. No CriticalLine,
PrimeTarget or final ERH, GRH or RH declaration from that library.
-/
module

public import AegisMovingTransportV1
public import Aegis437MovingZeroV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobHecke

@[expose] public section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField IntermediateField AegisERH
noncomputable section
namespace AegisOmega.Moving

theorem degree_free (k : Type) [Field k] [NumberField k] :
    (∃ Z, IsDedekindZeta k Z) ∧ ExtendedRiemannHypothesis k := by
  obtain ⟨f,hf,hreflect⟩ := existsContinuation k
  refine ⟨⟨_,canonical hf⟩,?_⟩
  let K := normalClosure ℚ k ℂ
  have : IsNormalClosure ℚ k K :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ K := IsNormalClosure.normal (K := k)
  have : NumberField K := of_module_finite ℚ K
  have : IsGalois ℚ K := ⟨⟩
  let i : k →+* K := ((normalClosure.algHomEquiv ℚ k ℂ).symm IsAlgClosed.lift).toRingHom
  intro Z hZ z hl hu hz
  have hn : z ≠ 1 := fun h => by simp [h] at hu
  rw [agrees hf hZ hn, meromorphicZeta_zero_iff hn] at hz
  exact moving_line i hf hreflect (frobAnalytic K) hl hu hz

theorem continued_erh (k : Type*) [Field k] [NumberField k] :
    (∃ Z, IsDedekindZeta k Z) ∧ ExtendedRiemannHypothesis k := by
  let j : k →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : k ≃+* j.fieldRange := (AlgEquiv.ofInjectiveField j).toRingEquiv
  have : NumberField j.fieldRange := NumberField.of_ringEquiv k _ e
  have he (Z : ℂ → ℂ) : IsDedekindZeta k Z ↔ IsDedekindZeta j.fieldRange Z := by
    unfold IsDedekindZeta
    rw [transport e]
  obtain ⟨⟨Z,hZ⟩,h⟩ := degree_free j.fieldRange
  exact ⟨⟨Z,(he Z).mpr hZ⟩, fun F hF => h F ((he F).mp hF)⟩

theorem extended_riemann_hypothesis (k : Type*) [Field k] [NumberField k] :
    AegisERH.ExtendedRiemannHypothesis k := (continued_erh k).2

#check @AegisOmega.Moving.continued_erh
#check @AegisOmega.Moving.extended_riemann_hypothesis
#print axioms degree_free
#print axioms continued_erh
#print axioms AegisOmega.Moving.extended_riemann_hypothesis
end AegisOmega.Moving
