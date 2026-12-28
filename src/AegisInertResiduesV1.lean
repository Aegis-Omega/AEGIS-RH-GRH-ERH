/-
AEGIS Ω. Two weights of a single quadratic extension. Computed entirely
from the AEGIS ZL channel at level 1, including the sign of its residual
on the real axis. No assumption about exceptional real quadratic zeros.
-/
module

public import AegisDworkInterfaceV1
public import AegisEdgeRealNegV1

@[expose] public section

set_option maxHeartbeats 800000
noncomputable section
namespace AegisOmega.Inert
open GqAnalytic ZLShim Complex Filter Topology ArithmeticFunction DirichletCharacter
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

abbrev trivial : DirichletCharacter ℂ 1 := 1

def pole (s : ℂ) : ℂ := if s = 1 then 1 else 0

def ordL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (analyticOrderNatAt (entL χ) s : ℂ)

def zres (s : ℂ) : ℂ := pole s - ordL trivial s

def zfun (s : ℂ) : ℂ := 1 / (s-1) - logDeriv (entL trivial) s

lemma merge {f g r t : ℂ → ℂ} (h : Principal f r) (k : Principal g t) :
    Principal (fun s => f s + g s) (fun s => r s + t s) := by
  intro s hs
  exact ⟨(h s hs).1.add (k s hs).1, by
    simpa only [mul_add] using (h s hs).2.add (k s hs).2⟩

lemma log_principal {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Principal (logDeriv (entL χ)) (ordL χ) := by
  intro s _
  have h := analyticAt_entireL χ s
  exact ⟨h.deriv.meromorphicAt.div h.meromorphicAt, tendsto_sub_mul_logDeriv_entireL χ s⟩

lemma zprincipal : Principal zfun zres := by
  intro s hs
  have hi : Tendsto (fun t => (t-s) * (1/(t-1))) (𝓝[≠] s) (𝓝 (pole s)) := by
    by_cases he : s = 1
    · subst s
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hn := sub_ne_zero.mpr (show t ≠ 1 from ht)
      simp [pole, hn]
    · have ha : ContinuousAt (fun t => (t-s) * (1/(t-1))) s := by
        have h := sub_ne_zero.mpr he
        fun_prop (disch := assumption)
      simpa [pole, he] using continuousAt_iff_punctured_nhds.mp ha
  have hh := log_principal trivial s hs
  refine ⟨(show MeromorphicAt (fun t => 1 / (t-1)) s by fun_prop).sub hh.1, ?_⟩
  simpa only [zfun, zres, mul_sub] using hi.sub hh.2

lemma zseries (s : ℂ) (hs : 1 < s.re) :
    AnalyticAt ℂ zfun s ∧ LSeries (series (fun n => Λ n)) s = zfun s := by
  constructor
  · apply AnalyticAt.sub _ (analyticAt_logDeriv_entL trivial hs.le)
    exact analyticAt_const.div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun h => by simp [h] at hs)
  · unfold zfun trivial series
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_entL_one hs, LFunction_modOne_eq]
    ring

theorem zweight : HasResidues (fun p => (dwork (fun n => Λ n) p : ℂ)) zres := by
  have ha : ∀ n, |Λ n| ≤ 2 * Λ n := fun n => by
    rw [abs_of_nonneg vonMangoldt_nonneg]
    linarith [vonMangoldt_nonneg (n:=n)]
  exact transfer ha (half_abscissa ha) zprincipal zseries

variable (d : ℕ) [Fact d.Prime]

abbrev twist := quadTwist trivial d

def minus_res (s : ℂ) : ℂ := zres s + ordL (twist d) s

theorem minus_weight (hd : d ≠ 2) :
    HasResidues (fun p => (dwork (lamK d 1) p : ℂ)) (minus_res d) := by
  refine transfer (abs_lamK_le d) ((third_abscissa d 1).trans
    (EReal.coe_le_coe_iff.mpr (by norm_num))) (merge zprincipal (log_principal (twist d))) ?_
  intro s hs
  refine ⟨(zseries s hs).1.add (analyticAt_logDeriv_entL (twist d) hs.le), ?_⟩
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => by simp [h] at hs
  unfold series
  rw [LSeries_lamK d hd (Nat.coprime_one_left d) hs, Gq, Fintype.sum_unique,
    show (default : DirichletCharacter ℂ 1) = trivial from Subsingleton.elim _ _,
    Nat.totient_one, Nat.cast_one, div_one, one_mul]
  unfold zfun twist
  field_simp
  ring

def inert_res (s : ℂ) := (1/2:ℂ) * minus_res d s

lemma ord_boundary {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 1) : ordL χ s = 0 := by
  simp only [ordL, (analyticOrderNatAt_entireL_eq_zero_iff χ s).mpr
    (entL_ne_zero χ hs.ge), Nat.cast_zero]

theorem both_weights (h8 : d % 8 = 7) {g : Gal(FieldD d/ℚ)} (hg : g ≠ 1)
    (hall : ∀ h : Gal(FieldD d/ℚ), h = 1 ∨ h = g) :
    PrimeAnalytic (primeWeight g) (inert_res d) (Module.finrank ℚ (FieldD d)) ∧
    FrobAnalytic (FieldD d) := by
  have hh := (minus_weight d (by omega)).mul (1/2)
  have hj := frob_weights h8 hg hall
  have ha : PrimeAnalytic (primeWeight g) (inert_res d) (Module.finrank ℚ (FieldD d)) := by
    refine ⟨hh.congr_cofinite ?_, ?_, primeWeight_nonneg g, primeWeight_le g⟩
    · filter_upwards [hj] with p he
      rw [he.1, ofReal_div, ofReal_ofNat]
      ring
    · intro s hs
      rw [degree, inert_res, minus_res, zres, ord_boundary _ hs, ord_boundary _ hs]
      by_cases he : s = 1 <;> simp [he, pole]
  refine ⟨ha, fun h => ?_⟩
  obtain rfl | rfl := hall h
  · refine ⟨_, (zweight.add (hh.mul (-1))).congr_cofinite ?_, ?_,
      primeWeight_nonneg _, primeWeight_le _⟩
    · filter_upwards [hj] with p he
      rw [he.2, ofReal_sub, ofReal_div, ofReal_ofNat]
      ring
    · intro s hs
      rw [degree, minus_res, zres, ord_boundary _ hs, ord_boundary _ hs]
      by_cases he : s = 1 <;> norm_num [he, pole]
  · exact ⟨_,ha⟩

lemma trivial_eq {s : ℂ} (hs : s ≠ 1) :
    entL trivial s = (s-1)*riemannZeta s := by
  rw [entL, ite_eq_left (show trivial = 1 from rfl),
    LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]

theorem real_inert (s : ℂ) (hs : 1/2 < s.re) (hu : s.re < 1) (h : s.im = 0) :
    0 ≤ (inert_res d s).re := by
  have hn : s ≠ 1 := fun he => by simp [he] at hu
  have hz : riemannZeta s ≠ 0 := by
    rw [← (show (s.re:ℂ) = s by apply Complex.ext <;> simp [h])]
    exact ZetaReal.riemannZeta_ofReal_ne_zero (by linarith) hu
  have hc := (analyticOrderNatAt_entireL_eq_zero_iff trivial s).mpr (by
    rw [trivial_eq hn]; exact mul_ne_zero (sub_ne_zero.mpr hn) hz)
  simp [inert_res, minus_res, zres, ordL, pole, hn, hc]

#print axioms minus_weight
#print axioms both_weights
#print axioms real_inert
end AegisOmega.Inert
