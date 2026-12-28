/-
AEGIS Ω. Recover the Dwork-weighted prime series by subtracting the true
L-series remainder. The target interface, not its prime theorem, is from
OpenAI openai/math, OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet.
-/
module

public import AegisInertFrobV1
public import AegisFinitePartV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI

@[expose] public section

noncomputable section
namespace AegisOmega.Inert
open Filter Topology ArithmeticFunction Complex
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {a : ℕ → ℝ} {F r : ℂ → ℂ}

lemma full_sum (ha : ∀ n, |a n| ≤ 2 * Λ n) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (series a) s := by
  rw [summable_iff]
  have hz := (summable_iff (a:=fun n => Λ n)).mp (LSeriesSummable_vonMangoldt hs)
  refine (hz.mul_left 2).of_nonneg_of_le (fun _ => normMass_nonneg ..) fun n => ?_
  rw [normMass, normMass, abs_of_nonneg vonMangoldt_nonneg, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (ha n) (by positivity)

lemma remove_loss (s : ℂ) (p : Nat.Primes) :
    (dwork a p : ℂ) * exp ((1-s)*↑(Real.log p.val)) =
      LSeries.term (series a) s p.val - LSeries.term (series (loss a)) s p.val := by
  have hp : (p.val:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [LSeries.term_of_ne_zero p.property.ne_zero, LSeries.term_of_ne_zero p.property.ne_zero,
    dwork, series, series, loss, ite_eq_left p.property, ofReal_log (by positivity),
    sub_mul, one_mul, exp_sub, ofReal_natCast, exp_log hp, cpow_def_of_ne_zero hp, mul_comm s]
  push_cast
  field_simp

lemma dwork_hasSum (ha : ∀ n, |a n| ≤ 2 * Λ n) {s : ℂ} (hs : 1 < s.re)
    (hl : LSeriesSummable (series (loss a)) s) :
    HasSum (fun p => (dwork a p : ℂ) * exp ((1-s)*↑(Real.log p.val)))
      (LSeries (series a) s - LSeries (series (loss a)) s) := by
  have hf : HasSum (LSeries.term (series a) s) (LSeries (series a) s) :=
    (show Summable _ from full_sum ha hs).hasSum
  have hh : HasSum (LSeries.term (series (loss a)) s) (LSeries (series (loss a)) s) :=
    (show Summable _ from hl).hasSum
  refine ((Nat.Primes.coe_nat_injective.hasSum_iff ?_).mpr (hf.sub hh)).congr_fun (remove_loss s)
  intro n hn
  have he : ¬ n.Prime := fun h => hn ⟨⟨n,h⟩, rfl⟩
  simp only [LSeries.term_def, series, loss, ite_eq_right he, sub_self]

theorem transfer (ha : ∀ n, |a n| ≤ 2 * Λ n)
    (hl : LSeries.abscissaOfAbsConv (series (loss a)) ≤ ((1/2:ℝ):EReal))
    (hp : Principal F r) (hc : ∀ s : ℂ, 1 < s.re →
      AnalyticAt ℂ F s ∧ LSeries (series a) s = F s) :
    HasResidues (fun p => (dwork a p : ℂ)) r := by
  have hab {s : ℂ} (hs : 1/2 < s.re) :
      LSeries.abscissaOfAbsConv (series (loss a)) < (s.re:EReal) :=
    hl.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  refine ⟨fun t => part F r t - LSeries (series (loss a)) t, fun s hs => ?_, fun s hs => ?_⟩
  · refine ((analytic_part hp hs).sub (LSeries_analyticOnNhd _ _ (hab hs))).congr ?_
    exact Eventually.of_forall fun t => sub_right_comm _ _ _
  · have hv : 1/2 < s.re := by linarith
    obtain ⟨hz,he⟩ := part_eq (hc s hs).1 (hp s hv).2
    refine ⟨hz, ?_⟩
    dsimp only
    rw [he, ← (hc s hs).2]
    exact dwork_hasSum ha hs (LSeriesSummable_of_abscissaOfAbsConv_lt_re (hab hv))

#print axioms transfer
end AegisOmega.Inert
