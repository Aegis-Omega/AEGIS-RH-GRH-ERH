/-
AEGIS Ω · The quadratic test field chosen by Pure.
The sign is determined by the same Legendre symbol as in the measured channel.
-/
module

public import AegisTwistDensityV1
public import AegisThirdTailV1
public import AegisLandauZLShimV1
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobRestrict

@[expose] public section

set_option maxHeartbeats 850000
noncomputable section
namespace AegisOmega.Inert
open GqAnalytic NumberField QuadraticAlgebra Filter
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open scoped NumberTheorySymbols

variable (d : ℕ) [Fact d.Prime]
abbrev FieldD (d : ℕ) := QuadraticAlgebra ℚ (-(d:ℚ)) 0

instance nonsquare : Fact (¬IsSquare (-(d:ℚ))) := by
  have h : 0 < (d : ℚ) := by exact_mod_cast (Fact.out : d.Prime).pos
  exact ⟨fun ⟨a, ha⟩ => by nlinarith [sq_nonneg a]⟩

omit [Fact d.Prime] in
theorem degree : Module.finrank ℚ (FieldD d) = 2 := by
  rw [Module.finrank_eq_card_basis (basis _ _)]
  simp

instance isQuad : Algebra.IsQuadraticExtension ℚ (FieldD d) where
  finrank_eq_two' := degree d

instance number : NumberField (FieldD d) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

theorem root_sq : (omega : FieldD d) ^ 2 = -(d:FieldD d) := by
  rw [omega_pow_two_eq_add, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
  simp

def root : 𝓞 (FieldD d) :=
  ⟨omega, IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [root_sq]; exact (isIntegral_natCast (R:=ℤ) _).neg)⟩

theorem root_sq_int : root d ^ 2 = -(d:𝓞 (FieldD d)) := by
  apply Subtype.ext
  change algebraMap (𝓞 (FieldD d)) (FieldD d) (root d ^ 2) =
    algebraMap (𝓞 (FieldD d)) (FieldD d) (-(d:𝓞 (FieldD d)))
  rw [map_pow, map_neg, map_natCast]
  exact root_sq d

lemma action_eq (g : Gal(FieldD d/ℚ)) (h : g (omega : FieldD d) = omega) : g = 1 := by
  have he : g.toAlgHom = (1 : Gal(FieldD d/ℚ)).toAlgHom := algHom_ext h
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun he x

theorem action_neg (g : Gal(FieldD d/ℚ)) (hg : g ≠ 1) : g • root d = -root d := by
  have hsq : g (omega : FieldD d) ^ 2 = (omega : FieldD d)^2 := by
    rw [← map_pow, root_sq, map_neg, map_natCast]
  apply Subtype.ext
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left (fun h => hg (action_eq d g h))

theorem two_aut : Nat.card Gal(FieldD d/ℚ) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, degree]

theorem involution : ∃ g : Gal(FieldD d/ℚ), g ≠ 1 ∧ ∀ h, h = 1 ∨ h = g := by
  classical
  let :=  Fintype.ofFinite Gal(FieldD d/ℚ)
  have hn : Fintype.card Gal(FieldD d/ℚ) = 2 := by rw [← Nat.card_eq_fintype_card, two_aut]
  have : Nontrivial Gal(FieldD d/ℚ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1 : Gal(FieldD d/ℚ))
  have heq : ({1,g} : Finset Gal(FieldD d/ℚ)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hn, Ne.symm hg]
  exact ⟨g,hg, fun h => by
    have hm := show h ∈ ({1,g} : Finset Gal(FieldD d/ℚ)) by simp [heq]
    simpa using hm⟩

lemma legendre (h8 : d % 8 = 7) (p : Nat.Primes) (hp : p.val ≠ 2) :
    chiK d p.val = legendreSym p.val (-(d:ℤ)) := by
  rw [TwistBox.legendre_odd h8 p.property.ne_zero,
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p.val Nat.prime_two).mpr
      (.inr (by rw [p.property.dvd_iff_eq (by decide : (2:ℕ) ≠ 1)]; exact hp)),
    jacobiSym.legendreSym.to_jacobiSym]

#print axioms involution
#print axioms action_neg
#print axioms legendre
end AegisOmega.Inert
