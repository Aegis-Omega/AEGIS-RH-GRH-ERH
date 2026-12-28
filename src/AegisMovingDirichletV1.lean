/-
Use the Research Lanes witness IsDedekindZeta(∏ L(χ*)), coming from
TauCeti's factorization on Re > 1. Only its forward analytic identity
is used. The strip theorem is supplied by Moving.continued_erh.
This file supplies exactly AegisDenseComparisonV1's dirichlet_strip
interface for the existing AegisPrimitiveV1 consumer, on a separate path.
-/
module

public import AegisMovingERHV1
public import AegisERH.Cyclotomic
public import FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1

@[expose] public section

open AegisERH DirichletCharacter
noncomputable section
namespace AegisOmega

theorem Moving.dirichlet_strip {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s : ℂ} (hs : 0 < s.re) (ht : s.re < 1) (hz : χ.LFunction s = 0) :
    s.re = 1/2 := by
  have hne : s ≠ 1 := fun h => by simp [h] at ht
  have hprim : χ.primitiveCharacter.LFunction s = 0 := by
    have hchange := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
      (s := s) (.inr hne)
    rw [χ.changeLevel_primitiveCharacter, hz] at hchange
    exact (mul_eq_zero.mp hchange.symm).resolve_right
      (Twist.prod_euler_factor_ne_zero _ hs.ne')
  let K := CyclotomicField m ℚ
  have hK : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  apply Moving.extended_riemann_hypothesis K _ (isDedekindZeta_prod_primitive m K) s hs ht
  exact Finset.prod_eq_zero (Finset.mem_univ χ) hprim

theorem Moving.lines : AegisERH.DirichletLZerosOnLine :=
  fun _ _ χ _ hl hu hz => Moving.dirichlet_strip χ hl hu hz

#check @AegisOmega.Moving.dirichlet_strip
#print axioms AegisOmega.Moving.dirichlet_strip
#print axioms AegisOmega.Moving.lines
end AegisOmega
