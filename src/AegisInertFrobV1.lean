/-
AEGIS Ω. Matching the AEGIS minus sign to the *actual* local price.
Uses the unconditional finite place API from OpenAI, openai/math, at
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0, port in #106).
-/
module

public import AegisInertFieldV1

@[expose] public section

set_option maxHeartbeats 850000
noncomputable section
namespace AegisOmega.Inert
open GqAnalytic NumberField Filter ArithmeticFunction
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped NumberTheorySymbols

variable {d : ℕ} [Fact d.Prime]

lemma frob_sign (h8 : d % 8 = 7) {p : Nat.Primes} (hp : p.val ≠ 2) (hpd : p.val ≠ d)
    {v : FinPlace (FieldD d)} (hv : v.resPrime = p)
    {g : Gal(FieldD d/ℚ)} (hg : IsFrob v g) : g = 1 ↔ chiK d p.val = 1 := by
  let k := 𝓞 (FieldD d) ⧸ v.asIdeal
  let : Field k := Ideal.Quotient.field _
  let m := Ideal.Quotient.mk v.asIdeal
  let : CharP k p.val := ⟨fun n => by
    rw [← map_natCast m, Ideal.Quotient.eq_zero_iff_mem, v.natCast_mem, hv]⟩
  let j : ZMod p.val →+* k := ZMod.castHom (dvd_refl _) k
  let y : k := m (root d)
  have hy : y^2 = -(d:k) := by
    rw [show y = m (root d) from rfl, ← map_pow, root_sq_int, map_neg, map_natCast]
  have hdy : (d:k) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff k p.val, Nat.prime_dvd_prime_iff_eq p.property
      (Fact.out : d.Prime)]
    exact hpd
  have htwo : (2:k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (show ((2:ℕ):k) ≠ 0 by
      rw [ne_eq, CharP.cast_eq_zero_iff k p.val, Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two]
      exact hp)
  have hneg : y ≠ - y := fun e => (mul_ne_zero htwo (show y ≠ 0 from fun h => by
    rw [h, zero_pow (by decide), eq_comm, neg_eq_zero] at hy
    exact hdy hy)) (by rw [two_mul, add_eq_zero_iff_eq_neg]; exact e)
  have hj : (chiK d p.val : k) = y^(2*(p.val/2)) := by
    have hh := congrArg j (legendreSym.eq_pow p.val (-(d:ℤ)))
    rw [map_intCast, map_pow, map_intCast, Int.cast_neg, Int.cast_natCast] at hh
    rw [legendre d h8 p hp, hh, pow_mul, hy]
  have hpow : y ^ p.val = (chiK d p.val : k) * y := by
    have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two p.property).mpr hp
    rw [hj, ← pow_succ, show 2*(p.val/2)+1 = p.val by omega]
  have he := Ideal.Quotient.eq.mpr (hg.2 (root d))
  rw [hv, map_pow] at he
  change m (g • root d) = y ^ p.val at he
  rw [hpow] at he
  by_cases h : g = 1
  · rw [h, one_smul] at he
    refine iff_of_true h ?_
    rcases char_sign (d := d) p.property hpd with e|e
    · exact e
    · rw [e, Int.cast_neg, Int.cast_one, neg_one_mul] at he
      exact (hneg he).elim
  · rw [action_neg d g h, map_neg] at he
    exact iff_of_false h fun e => by
      rw [e, Int.cast_one, one_mul] at he
      exact hneg he.symm

def dwork (a : ℕ → ℝ) (p : Nat.Primes) := a p.val * ((p.val:ℝ) - 1) / (p.val:ℝ)^2

theorem frob_weights (h8 : d % 8 = 7) {g : Gal(FieldD d/ℚ)} (hg : g ≠ 1)
    (hall : ∀ h : Gal(FieldD d/ℚ), h = 1 ∨ h = g) :
    ∀ᶠ p : Nat.Primes in cofinite,
      primeWeight g p = dwork (lamK d 1) p / 2 ∧
      primeWeight (1 : Gal(FieldD d/ℚ)) p =
        dwork (fun n => Λ n) p - dwork (lamK d 1) p / 2 := by
  classical
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [eventually_unramified (FieldD d), ht.eventually (eventually_gt_atTop d),
    ht.eventually (eventually_gt_atTop 2)] with p hu hd hp
  have hm (h : Gal(FieldD d/ℚ)) :
      mass h p = if h = 1 ↔ chiK d p.val = 1 then 1 else 0 := by
    unfold mass frobPlaces
    rw [Finset.sum_filter, ← sum_weight_pPlaces (FieldD d) p, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hx := mem_pPlaces_iff.mp hv
    have he : IsFrob v h ↔ (h = 1 ↔ chiK d p.val = 1) := by
      refine ⟨frob_sign h8 hp.ne' hd.ne' hx, fun hh => ?_⟩
      obtain ⟨u,hu'⟩ := exists_isFrob (hu v hv)
      have hiff := hh.trans (frob_sign h8 hp.ne' hd.ne' hx hu').symm
      have eq : h = u := by rcases hall h with rfl|rfl <;> rcases hall u with rfl|rfl <;> tauto
      exact eq.symm ▸ hu'
    simp only [he]
  have hres : vonMangoldt.residueClass (1 : ZMod 1) p.val = Real.log p.val := by
    rw [vonMangoldt.residueClass, Set.indicator_of_mem (by exact Subsingleton.elim _ _),
      vonMangoldt_apply_prime p.property]
  unfold primeWeight
  rw [hm, hm, dwork, dwork, lamK, hres, vonMangoldt_apply_prime p.property]
  rcases char_sign (d := d) p.property hd.ne' with hh|hh <;>
    simp [hh, hg, dLog] <;> (try constructor) <;> ring

#print axioms frob_sign
#print axioms frob_weights
end AegisOmega.Inert
