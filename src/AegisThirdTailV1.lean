/-
AEGIS Ω · The quadratic inert channel.  The indexing of prime powers uses
Mathlib.NumberTheory.LSeries.PrimesInAP. The cutoff after the square,
the uniform majorant, and the signed Dwork remainder are used below.
-/
module

public import AegisGqLaplaceV1

@[expose] public section

noncomputable section
open ArithmeticFunction Finset Filter
set_option maxHeartbeats 680000
namespace AegisOmega.Inert
open GqAnalytic

/-- What is removed to leave exactly the Dwork-weighted prime part. -/
def loss (a : ℕ → ℝ) (n : ℕ) : ℝ := if n.Prime then a n / n else a n

def series (a : ℕ → ℝ) : ℕ → ℂ := fun n => (a n : ℂ)

def normMass (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ := |a n| / (n:ℝ)^x

lemma normMass_nonneg (a : ℕ → ℝ) (x : ℝ) (n : ℕ) : 0 ≤ normMass a x n :=
  div_nonneg (abs_nonneg _) (by positivity)

lemma summable_iff {a : ℕ → ℝ} {s : ℂ} :
    LSeriesSummable (series a) s ↔ Summable (normMass a s.re) := by
  rw [LSeriesSummable, ← summable_norm_iff]
  have he : (fun n => ‖LSeries.term (series a) s n‖) =ᶠ[cofinite] normMass a s.re := by
    filter_upwards [eventually_cofinite_ne (0:ℕ)] with n hn
    rw [LSeries.norm_term_eq, ite_eq_right hn, series, Complex.norm_real, Real.norm_eq_abs, normMass]
  exact ⟨fun h => h.congr_cofinite he, fun h => h.congr_cofinite he.symm⟩

lemma prime_sum {t : ℝ} (ht : 1 < t) :
    Summable (fun p : Nat.Primes => 2 * Λ p / (p:ℝ)^t) := by
  have hs : Summable (normMass (fun n => Λ n) t) :=
    (summable_iff (a := fun n => Λ n) (s := t)).mp
      (LSeriesSummable_vonMangoldt (by simpa using ht))
  refine ((hs.comp_injective Nat.Primes.coe_nat_injective).mul_left 2).congr fun p => ?_
  simp only [Function.comp_apply, normMass, abs_of_nonneg vonMangoldt_nonneg, mul_div_assoc]

variable {d q : ℕ} [Fact d.Prime]

lemma char_sign {p : ℕ} (hp : p.Prime) (hne : p ≠ d) :
    chiK d p = 1 ∨ chiK d p = -1 := by
  have hz : ((p : ℤ) : ZMod d) ≠ 0 := by
    rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff, hp.dvd_iff_eq
      (Fact.out : d.Prime).ne_one]
    exact hne
  simpa only [chiK, legendreSym, Int.cast_natCast] using legendreSym.eq_one_or_neg_one d hz

lemma even_cancel (q : ℕ) {p : ℕ} (hp : p.Prime) (hne : p ≠ d) (j : ℕ) :
    lamK d q (p^(2*j)) = 0 := by
  have he : chiK d p ^ 2 = 1 := by rcases char_sign hp hne with h|h <;> simp [h]
  simp [lamK, Nat.cast_pow, map_pow, pow_mul, he]

lemma ramified (j : ℕ) : lamK d 1 (d^(j+1)) = Real.log d := by
  have he : chiK d d = 0 := by simp [chiK]
  rw [lamK, vonMangoldt.residueClass, Set.indicator_of_mem (by exact Subsingleton.elim _ _),
    vonMangoldt_apply_pow (Nat.succ_ne_zero _), vonMangoldt_apply_prime (Fact.out : d.Prime)]
  rw [Nat.cast_pow, map_pow, he, zero_pow (by omega : j+1 ≠ 0)]
  simp

/-- It suffices to check the prime layer, the square layer and a geometric tail. -/
lemma summable_layers {F : Nat.Primes × ℕ → ℝ}
    (h0 : Summable fun p => F (p,0)) (h1 : Summable fun p => F (p,1))
    (h2 : Summable fun x : Nat.Primes × ℕ => F (x.1,x.2+2)) :
    Summable F := by
  have step (j : ℕ) (hj : Summable (fun p => F (p,j))) :
      Summable (fun x : Nat.Primes × ℕ => if x.2 = j then F (x.1,j) else 0) := by
    have hi : Function.Injective (fun p : Nat.Primes => (p,j)) :=
      fun _ _ he => (Prod.mk.inj he).1
    refine (hi.summable_iff ?_).mp ?_
    · rintro ⟨p,k⟩ h
      exact ite_eq_right (fun hkj => h ⟨p, by simp [show k=j from hkj]⟩)
    · exact hj.congr fun p => by simp
  let G (x : Nat.Primes × ℕ) := if 2 ≤ x.2 then F x else 0
  have ht : Summable G := by
    let f (x : Nat.Primes × ℕ) : Nat.Primes × ℕ := (x.1, x.2+2)
    have hfi : Function.Injective f := by rintro ⟨p,k⟩ ⟨p',k'⟩; simp [f]
    refine (hfi.summable_iff (f := G) ?_).mp ?_
    · rintro ⟨p,k⟩ hk
      exact ite_eq_right (fun h => hk ⟨(p,k-2), by simp [f, Nat.sub_add_cancel h]⟩)
    · exact h2.congr fun x => by simp [f, G]
  refine (((step 0 h0).add (step 1 h1)).add ht).congr ?_
  rintro ⟨p,k⟩
  rcases k with _|(_|k) <;> simp [G]


/-- This part is independent of the character, with the same majorant for every level. -/
lemma high_layers {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 2 * Λ n)
    {x : ℝ} (hx : 1 / 3 < x) :
    Summable (fun t : Nat.Primes × ℕ =>
      normMass (loss a) x (t.1.val ^ (t.2+3))) := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 < (2:ℝ)^x := by positivity
  have h1 : 1 < (2:ℝ)^x := Real.one_lt_rpow (by norm_num) hx0
  have hp := prime_sum (t := 3*x) (by linarith)
  have hg := summable_geometric_of_lt_one (inv_nonneg.mpr h0.le)
    ((inv_lt_one₀ h0).mpr h1)
  have hs := hp.mul_of_nonneg hg
    (fun p => div_nonneg (mul_nonneg (by norm_num) vonMangoldt_nonneg) (by positivity))
    (fun k => pow_nonneg (inv_nonneg.mpr h0.le) k)
  refine hs.of_nonneg_of_le (fun _ => normMass_nonneg _ _ _) ?_
  rintro ⟨p,k⟩
  have hp2 : (2:ℝ) ≤ (p.val:ℝ) := by exact_mod_cast p.property.two_le
  have hpt : 0 < (p.val:ℝ) := by linarith
  change normMass _ _ (p.val ^ (k+3)) ≤
    2 * Λ p.val / (p.val:ℝ)^(3*x) * ((2:ℝ)^x)⁻¹ ^ k
  rw [normMass, loss, ite_eq_right (Nat.Prime.not_prime_pow (by omega : 2 ≤ k + 3))]
  apply (div_le_div_of_nonneg_right (ha _) (by positivity)).trans
  have hpow : (((p.val ^ (k+3) : ℕ) : ℝ)) ^ x =
      (p.val:ℝ)^(3*x) * ((p.val:ℝ)^x)^k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hpt.le, Nat.cast_add, Nat.cast_ofNat,
      add_mul, add_comm, Real.rpow_add hpt, mul_comm (k:ℝ), Real.rpow_mul_natCast hpt.le]
  rw [hpow, vonMangoldt_apply_pow (by omega : k + 3 ≠ 0), ← div_div, div_eq_mul_inv _ (_ ^ k), ← inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (by norm_num) vonMangoldt_nonneg) (by positivity))
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ h0 (Real.rpow_le_rpow (by norm_num) hp2 hx0.le)) _

lemma abscissa {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 2 * Λ n)
    {b : ℝ} (hb : 1/3 ≤ b)
    (hsq : ∀ x : ℝ, b < x → Summable (fun p : Nat.Primes =>
      normMass (loss a) x (p.val ^ 2))) :
    LSeries.abscissaOfAbsConv (series (loss a)) ≤ (b : EReal) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
  rw [summable_iff, Complex.ofReal_re]
  let f := normMass (loss a) x
  refine (summable_subtype_iff_indicator (f := f) (s := {n | IsPrimePow n})).mp ?_ |>.congr
    fun n => Set.indicator_apply_eq_self.mpr fun (hn : ¬ IsPrimePow n) => ?_
  swap
  · have hn' := ha n
    rw [vonMangoldt_eq_zero_iff.mpr hn, mul_zero, abs_nonpos_iff] at hn'
    simp [f, normMass, loss, hn']
  let F (t : Nat.Primes × ℕ) := f (t.1.val ^ (t.2+1))
  apply (Nat.Primes.prodNatEquiv.symm.summable_iff (f := F)).mpr
    (summable_layers (F := F) ?_ (hsq x hx) (high_layers ha (hb.trans_lt hx))) |>.congr
  · intro n
    obtain ⟨⟨p,k⟩,rfl⟩ := Nat.Primes.prodNatEquiv.surjective n
    rw [Function.comp_apply, Equiv.symm_apply_apply, Function.comp_apply, Nat.Primes.prodNatEquiv_apply]
  · refine (prime_sum (t := 1+x) (by linarith)).of_nonneg_of_le (fun _ => normMass_nonneg _ _ _) ?_
    intro p
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
    dsimp [F, f, normMass, loss]
    rw [pow_one, ite_eq_left p.property, abs_div, abs_of_pos hp, Real.rpow_add hp,
      Real.rpow_one, div_div]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)

theorem third_abscissa (d : ℕ) [Fact d.Prime] (q : ℕ) :
    LSeries.abscissaOfAbsConv (series (loss (lamK d q))) ≤ ((1/3 : ℝ) : EReal) := by
  refine abscissa (abs_lamK_le d) le_rfl fun x _ => ?_
  refine summable_of_ne_finset_zero (s := {⟨d,Fact.out⟩}) ?_
  intro p hp
  have hn : p.val ≠ d := fun e => hp (Finset.mem_singleton.mpr (Subtype.ext e))
  have hz : lamK d q (p.val^2) = 0 := even_cancel q p.property hn 1
  simp [normMass,loss,hz]

/-- The corresponding bound with no cancellation assumption. -/
lemma half_abscissa {a : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 2 * Λ n) :
    LSeries.abscissaOfAbsConv (series (loss a)) ≤ ((1/2 : ℝ) : EReal) := by
  refine abscissa ha (by norm_num) fun x hx => ?_
  refine (prime_sum (t := 2*x) (by linarith)).of_nonneg_of_le (fun _ => normMass_nonneg _ _ _) ?_
  intro p
  rw [normMass, loss, ite_eq_right (Nat.Prime.not_prime_pow le_rfl)]
  apply (div_le_div_of_nonneg_right (ha _) (by positivity)).trans
  rw [vonMangoldt_apply_pow (by decide : (2:ℕ) ≠ 0), Nat.cast_pow,
    ← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat]

#print axioms even_cancel
#print axioms ramified
#print axioms third_abscissa
#print axioms half_abscissa
end AegisOmega.Inert
