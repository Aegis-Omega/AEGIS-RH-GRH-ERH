/-
AEGIS Ω · the exceptional class 9239 forces a *signed* detector.
Selection uses one common d from the AEGIS Pure box, and descends to level one.
-/
module

public import AegisInertResiduesV1
public import AegisBaguaLevelsV1
public import AegisPersistentBandV1

@[expose] public section

noncomputable section
namespace AegisOmega.Inert
open GqAnalytic ZLShim DiscreteZL.Lift KernelMean.Packet.Dyadic
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

theorem exact_detector (s : ℂ) (hl : 1/2 < s.re) (hu : s.re < 1) :
    ∃ d : Nat.Primes, d.val % 18480 = 9239 ∧
      inert_res d.val s = -(ordL trivial s)/2 := by
  obtain ⟨β,hβ,hβs⟩ := exists_between hl
  obtain ⟨d,hd,_,hpoint⟩ := joint_selection s hβ hβs
  have hcl := in_class hd
  have hn := (Bagua.divisors_free (by omega : d.val ≠ 2) (residue_class hcl).2
    (one_dvd _) hpoint) trivial
  have hz := (analyticOrderNatAt_entireL_eq_zero_iff (twist d.val) s).mpr hn
  have hs : s ≠ 1 := fun h => by simp [h] at hu
  refine ⟨d,hcl,?_⟩
  rw [inert_res, minus_res, zres, pole, ite_eq_right hs, ordL, ordL, hz, Nat.cast_zero]
  ring

theorem detects_zero (s : ℂ) (hl : 1/2 < s.re) (hu : s.re < 1) (hz : riemannZeta s = 0) :
    ∃ d : Nat.Primes, d.val % 18480 = 9239 ∧ (inert_res d.val s).re < 0 := by
  obtain ⟨d,hd,he⟩ := exact_detector s hl hu
  have ho : 0 < analyticOrderNatAt (entL trivial) s := by
    refine Nat.pos_of_ne_zero fun h =>
      (analyticOrderNatAt_entireL_eq_zero_iff trivial s).mp h ?_
    rw [trivial_eq (by intro e; simp [e] at hu), hz, mul_zero]
  refine ⟨d,hd,?_⟩
  rw [he, ordL]
  rw [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast ho)) (by norm_num)

/-- The same conjugacy class is used in both the detector and the finite comparison. -/
theorem detected_channel (s : ℂ) (hl : 1/2 < s.re) (hu : s.re < 1) (hz : riemannZeta s = 0) :
    ∃ d : Nat.Primes, d.val % 18480 = 9239 ∧
    ∃ g : Gal(FieldD d.val/ℚ), g ≠ 1 ∧ FrobAnalytic (FieldD d.val) ∧
      ∀ q : ℕ, 1 < q → ¬Quiet (FieldD d.val) q g := by
  obtain ⟨d,hd,hr⟩ := detects_zero s hl hu hz
  obtain ⟨g,hg,hall⟩ := involution d.val
  obtain ⟨hw,hf⟩ := both_weights d.val (residue_class hd).1 hg hall
  refine ⟨d,hd,g,hg,hf,fun q hq h => ?_⟩
  rw [quiet_excludes hw (real_inert d.val) hq h hl hu] at hr
  exact lt_irrefl _ hr

#print axioms exact_detector
#print axioms detects_zero
#print axioms detected_channel
end AegisOmega.Inert
