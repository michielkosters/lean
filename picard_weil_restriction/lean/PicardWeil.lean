module

public import PicardWeil.ShapeParameter
public import PicardWeil.FourierGeneration
public import PicardWeil.GenusAndOptimization

/-!
# PicardWeil: Root Module & Axiom Audit

Imports all three modules of the `PicardWeil` formalization and verifies that every main theorem
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

#print axioms PicardWeil.sh_univ_le_one
#print axioms PicardWeil.sh_singleton_zero_le_one
#print axioms PicardWeil.sh_translate
#print axioms PicardWeil.sh_fejer_le
#print axioms PicardWeil.sh_prod_le
#print axioms PicardWeil.sh_zmod_interval_le_two
#print axioms PicardWeil.sh_box_le_two
#print axioms PicardWeil.fourier_generation
#print axioms PicardWeil.fourier_generation_of_sh
#print axioms PicardWeil.genus_conductor_cancellation
#print axioms PicardWeil.hyperelliptic_ramified_cancellation
#print axioms PicardWeil.bad_shift_count_le
#print axioms PicardWeil.subexp_exponent_eq
#print axioms PicardWeil.subexp_factor_le
#print axioms PicardWeil.subexp_exponent_bound
