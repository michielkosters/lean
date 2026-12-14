module

public import Mathlib
public import FormalConjecturesProofs.SchanuelInterface
public import FormalConjecturesProofs.Transcendental

@[expose] public section

/-!
# Conditional Proofs of Schanuel Irrationality and Independence Conjectures

Proves all 7 Schanuel-related conjectures from `FormalConjectures/Wikipedia/Irrational.lean`
assuming `SchanuelConjecture`.
-/

namespace FormalConjecturesProofs

/-- `e` and `π` are algebraically independent over `ℚ`. -/
theorem algebraicIndependent_e_pi (hS : SchanuelConjecture) :
    AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] := by
  apply algebraicIndependent_of_complex
  convert algebraicIndependent_e_pi_complex hS using 1
  ext i
  fin_cases i <;> rfl

/-- `e + π` is irrational. -/
theorem irrational_e_plus_pi (hS : SchanuelConjecture) :
    Irrational (Real.exp 1 + Real.pi) :=
  (exp_add_pi_transcendental hS).irrational

/-- `e * π` is irrational. -/
theorem irrational_e_times_pi (hS : SchanuelConjecture) :
    Irrational (Real.exp 1 * Real.pi) :=
  (exp_mul_pi_transcendental hS).irrational

/-- `e ^ e` is irrational. -/
theorem irrational_e_to_e (hS : SchanuelConjecture) :
    Irrational (Real.exp 1 ^ Real.exp 1) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  exact (exp_exp_transcendental hS).irrational

/-- `π ^ e` is irrational. -/
theorem irrational_pi_to_e (hS : SchanuelConjecture) :
    Irrational (Real.pi ^ Real.exp 1) :=
  (pi_pow_exp_transcendental hS).irrational

/-- `π ^ π` is irrational. -/
theorem irrational_pi_to_pi (hS : SchanuelConjecture) :
    Irrational (Real.pi ^ Real.pi) :=
  (pi_pow_pi_transcendental hS).irrational

/-- `log π` is irrational. -/
theorem irrational_ln_pi (hS : SchanuelConjecture) :
    Irrational (Real.log Real.pi) :=
  (rlog_pi_transcendental hS).irrational

end FormalConjecturesProofs
