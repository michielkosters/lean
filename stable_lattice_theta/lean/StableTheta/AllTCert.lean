import StableTheta.CylindricalCert

/-!
# Exact All-`t` Cylindrical `(2, 1)` Certificates for `n ∈ {8, 9, 10}`

This module extends `StableTheta.CylindricalCert` to all `t ≥ 1` for dimensions
`n ∈ {8, 9, 10}`, using ONLY standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound` — zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms).

Contents:
1. **Interval square root & `t^{n/2}`** (`Ival.sqrt`, `powHalfIval`) on top of
   `CylindricalCert.Ival` (`S = 10^12`).
2. **Exact `t`-rescaled `(2, 1)` certificate verifier** (`CertAllT`, `checkCertAllT`)
   with fixed dual-packing radius `Rd2 ≤ c_n = π / (√((n-1)/n) + √((n+2)/(2n)))²`,
   and its **Master Soundness Theorem** (`cert21_all_t_sound`).
3. **All 11 exact rational certificates** (`1` for `n = 8`, `2` for `n = 9`, `8` for `n = 10`),
   all kernel-checked via `decide`, covering every `(t, L̃)` with
   `1 ≤ t ≤ L̃² ≤ (n + 2) / (2π)`, plus the unified theorem
   `no_interior_global_max_all_t_8_to_10`.
-/

namespace StableTheta.AllTCert

open Real
open StableTheta.CylindricalCert

/-! ## Section 1: Fixed-Point Square Root & `t^{n/2}` Intervals -/

/-- Fast kernel-reducible Newton iteration for integer square root of `target` starting at `g`. -/
def newtonSqrtAux : ℕ → ℤ → ℤ → ℤ
  | 0, _, g => g
  | fuel + 1, target, g =>
    if g ≤ 0 then 1
    else newtonSqrtAux fuel target ((g + target / g) / 2)

/-- Sound, kernel-fast interval enclosure for `√x` when `x ∈ [a.lo / S, a.hi / S]` and `0 ≤ a.lo`. -/
@[inline] def sqrtIval (a : Ival) : Ival :=
  let tLo := a.lo * S
  let tHi := a.hi * S
  let gLo := newtonSqrtAux 8 tLo S
  let sLo := if 0 ≤ gLo ∧ gLo * gLo ≤ tLo then gLo
             else if 0 ≤ gLo - 1 ∧ (gLo - 1) * (gLo - 1) ≤ tLo then gLo - 1
             else 0
  let gHi := newtonSqrtAux 8 tHi S
  let sHi := if 0 ≤ gHi ∧ tHi ≤ gHi * gHi then gHi
             else if 0 ≤ gHi + 1 ∧ tHi ≤ (gHi + 1) * (gHi + 1) then gHi + 1
             else a.hi + S
  ⟨sLo, sHi⟩

lemma sqrtIval_mem {a : Ival} {x : ℝ} (hx : a.mem x) (hlo : 0 ≤ a.lo) :
    (sqrtIval a).mem (Real.sqrt x) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  have hS_nn : (0 : ℤ) ≤ S := le_of_lt S_pos
  have hle : a.lo ≤ a.hi := by
    have : (a.lo : ℝ) / (S : ℝ) ≤ (a.hi : ℝ) / (S : ℝ) := le_trans hx.1 hx.2
    exact_mod_cast (div_le_div_iff_of_pos_right hS).mp this
  have hhi : 0 ≤ a.hi := le_trans hlo hle
  simp only [Ival.mem, sqrtIval]
  constructor
  · apply Real.le_sqrt_of_sq_le
    set gLo := newtonSqrtAux 8 (a.lo * S) S
    set sLo : ℤ := if 0 ≤ gLo ∧ gLo * gLo ≤ a.lo * S then gLo
      else if 0 ≤ gLo - 1 ∧ (gLo - 1) * (gLo - 1) ≤ a.lo * S then gLo - 1 else 0
    have hsLo : (0 : ℤ) ≤ sLo ∧ sLo * sLo ≤ a.lo * S := by
      dsimp only [sLo]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · exact ⟨le_rfl, by simpa using mul_nonneg hlo hS_nn⟩
    have hsqR : (sLo : ℝ) ^ 2 ≤ (a.lo : ℝ) * (S : ℝ) := by
      have : (sLo : ℝ) * (sLo : ℝ) ≤ (a.lo : ℝ) * (S : ℝ) := by exact_mod_cast hsLo.2
      rwa [← sq] at this
    have hdiv : (sLo : ℝ) ^ 2 / (S : ℝ) ^ 2 ≤ (a.lo : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hS]
      nlinarith
    rw [div_pow]
    exact le_trans hdiv hx.1
  · set gHi := newtonSqrtAux 8 (a.hi * S) S
    set sHi : ℤ := if 0 ≤ gHi ∧ a.hi * S ≤ gHi * gHi then gHi
      else if 0 ≤ gHi + 1 ∧ a.hi * S ≤ (gHi + 1) * (gHi + 1) then gHi + 1 else a.hi + S
    have hsHi : (0 : ℤ) ≤ sHi ∧ a.hi * S ≤ sHi * sHi := by
      dsimp only [sHi]
      split_ifs with h1 h2
      · exact h1
      · exact h2
      · exact ⟨by linarith, by nlinarith⟩
    have hsHi_nn : (0 : ℝ) ≤ (sHi : ℝ) / (S : ℝ) :=
      div_nonneg (by exact_mod_cast hsHi.1) (le_of_lt hS)
    rw [Real.sqrt_le_left hsHi_nn]
    have hsqR : (a.hi : ℝ) * (S : ℝ) ≤ (sHi : ℝ) ^ 2 := by
      have : (a.hi : ℝ) * (S : ℝ) ≤ (sHi : ℝ) * (sHi : ℝ) := by exact_mod_cast hsHi.2
      rwa [← sq] at this
    have hdiv : (a.hi : ℝ) / (S : ℝ) ≤ (sHi : ℝ) ^ 2 / (S : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hS (by positivity)]
      nlinarith
    rw [div_pow]
    exact le_trans hx.2 hdiv

/-- Sound interval enclosure for `t ^ ((n : ℝ) / 2)` when `tI.mem t` and `0 ≤ tI.lo`. -/
def powHalfIval (n : ℕ) (tI : Ival) : Ival :=
  let base := tI.pow (n / 2)
  if n % 2 = 0 then base else base.mul (sqrtIval tI)

lemma powHalfIval_mem {n : ℕ} {tI : Ival} {t : ℝ}
    (ht : tI.mem t) (hlo : 0 ≤ tI.lo) (ht_pos : 0 < t) :
    (powHalfIval n tI).mem (t ^ ((n : ℝ) / 2)) := by
  unfold powHalfIval
  split_ifs with hpar
  · have hn_eq : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by
      have hdiv : n = 2 * (n / 2) := by omega
      have hR : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [hn_eq, Real.rpow_natCast]
    exact Ival.pow_mem ht (n / 2)
  · have hn_eq : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) + (1 / 2 : ℝ) := by
      have hdiv : n = 2 * (n / 2) + 1 := by omega
      have hR : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
      linarith
    rw [hn_eq, Real.rpow_add ht_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    exact Ival.mul_mem (Ival.pow_mem ht (n / 2)) (sqrtIval_mem ht hlo)

/-! ## Section 2: `CertAllT`, Pure-`ℤ` Verifier, and Master Soundness -/

/-- Even-parity coefficient sum `c_{0,0} + c_{1,1} + c_{2,0}`. -/
noncomputable def certPeven (c : Cert21) : ℝ :=
  c.c00.toReal + c.c11.toReal + c.c20.toReal

/-- Odd-parity coefficient sum `c_{0,1} + c_{1,0} + c_{2,1}`. -/
noncomputable def certPodd (c : Cert21) : ℝ :=
  c.c01.toReal + c.c10.toReal + c.c21.toReal

/-- Exact rational all-`t` cylindrical `(2, 1)` certificate on `t ∈ [ta, tb]`, `L̃ ∈ [c.La, c.Lb]`
with universal dual packing radius `Rd2` and separable split threshold `fMin / S`. -/
structure CertAllT where
  c : Cert21
  ta : QPair
  tb : QPair
  Rd2 : QPair
  fMin : ℤ
  deriving DecidableEq, Repr

/-- Pure-`ℤ` precondition check for `CertAllT`. -/
def CertAllT.precond (cert : CertAllT) : Bool :=
  cert.c.precond &&
  decide (0 < cert.ta.den) && decide (0 < cert.tb.den) && decide (0 < cert.Rd2.den) &&
  decide (cert.ta.den ≤ cert.ta.num) && QPair.le cert.ta cert.tb &&
  decide (cert.Rd2.den ≤ cert.Rd2.num)

/-- Pure-`ℤ` computable kernel-checkable verifier for an all-`t` `(2, 1)` certificate. -/
def checkCertAllT (cert : CertAllT) : Bool :=
  if !cert.precond then false
  else
    let c := cert.c
    let K := certCoeffsI c
    let La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
    let Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
    let Rd2I := Ival.ofQP cert.Rd2
    let zeroI := Ival.ofInt 0
    -- 1. Dual m = 0 (at u ≥ Rd2)
    let ok_dm0 := decide (0 ≤ K.D0.lo) && decide (0 ≤ ((K.D0.mul Rd2I).add K.E0).lo)
    -- 2. Dual m >= 2 (at s ≥ 4 / Lb^2)
    let s2I := Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)
    let ok_dm2 := checkQuadGe K.D0 K.D1 K.D2 s2I && checkQuadGe K.E0 K.E1 K.E2 s2I
    -- 3. Dual m = 1: D(u) ≥ 0 and D(u)*(Rd2 - u) + E(u) ≥ 0 on [1/Lb^2, 1/La^2]
    let Dp : Poly4 := ⟨K.D0, K.D1, K.D2, zeroI, zeroI⟩
    let Pm1 : Poly4 := ⟨
      (K.D0.mul Rd2I).add K.E0,
      ((K.D1.mul Rd2I).sub K.D0).add K.E1,
      ((K.D2.mul Rd2I).sub K.D1).add K.E2,
      K.D2.neg,
      zeroI⟩
    let u_lo := (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
    let u_hi := (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi
    let ok_dm1 := bisectCheck 12 (fun lo hi =>
      decide (0 ≤ Dp.centeredLo lo hi) && decide (0 ≤ Pm1.centeredLo lo hi)) u_lo u_hi
    -- 4. Primal [10, inf)
    let S10 := Ival.ofInt 10
    let B10 := K.B0.add (S10.mul (K.B1.add (S10.mul K.B2)))
    let Bp10 := K.B1.add ((Ival.ofInt 20).mul K.B2)
    let Cp10 := K.Cp0.add (K.Cp1.mul S10)
    let ok_pinf := decide (0 ≤ K.B2.lo) && decide (0 ≤ B10.lo) && decide (0 ≤ Bp10.lo) &&
      decide (0 ≤ K.Cp1.lo) && decide (0 ≤ Cp10.lo)
    -- 5. Primal [0, La^2]
    let qb : Poly4 := ⟨
      ((K.A.mul La2I).mul La2I).add ((K.B0.mul La2I).add K.Cp0),
      ((((Ival.ofInt (-2)).mul K.A).mul La2I).add (K.B1.mul La2I)).sub K.B0 |>.add K.Cp1,
      (K.A.add (K.B2.mul La2I)).sub K.B1,
      K.B2.neg,
      zeroI⟩
    let sw : Poly4 := ⟨((Ival.ofInt 2).mul (K.A.mul La2I)).add K.B0,
      K.B1.sub ((Ival.ofInt 2).mul K.A), K.B2, zeroI, zeroI⟩
    let disc : Poly4 := ⟨
      ((Ival.ofInt 4).mul (K.A.mul K.Cp0)).sub (K.B0.mul K.B0),
      ((Ival.ofInt 4).mul (K.A.mul K.Cp1)).sub ((Ival.ofInt 2).mul (K.B0.mul K.B1)),
      ((K.B1.mul K.B1).add ((Ival.ofInt 2).mul (K.B0.mul K.B2))).neg,
      ((Ival.ofInt 2).mul (K.B1.mul K.B2)).neg,
      (K.B2.mul K.B2).neg⟩
    let ok_p1 := bisectCheck 12 (fun lo hi =>
      (decide (0 ≤ sw.centeredLo lo hi) && decide (0 ≤ qb.centeredLo lo hi)) ||
      decide (0 ≤ disc.centeredLo lo hi)) 0 La2I.hi
    -- 6. Primal [La^2, 10]
    let Bp : Poly4 := ⟨K.B0, K.B1, K.B2, zeroI, zeroI⟩
    let Cpp : Poly4 := ⟨K.Cp0, K.Cp1, zeroI, zeroI, zeroI⟩
    let ok_p2 := bisectCheck 12 (fun lo hi =>
      (decide (0 ≤ Bp.centeredLo lo hi) && decide (0 ≤ Cpp.centeredLo lo hi)) ||
      decide (0 ≤ disc.centeredLo lo hi)) La2I.lo (10 * S)
    -- 7. Objective F(s) = 2 * Cp(s) * exp(-π s) ≥ fMin / S on [La^2, Lb^2]
    let ok_F := bisectCheck 10 (fun lo hi =>
      let sI : Ival := ⟨lo, hi⟩
      let cpI := K.Cp0.add (K.Cp1.mul sI)
      let pis := piIval.mul sI
      let expI := expNegIval pis.lo pis.hi
      let fI := (Ival.ofInt 2).mul (cpI.mul expI)
      decide (0 ≤ pis.lo) && decide (pis.hi ≤ 16 * S) && decide (cert.fMin ≤ fI.lo)) La2I.lo Lb2I.hi
    -- 8. Objective G(t) > -fMin / S on [ta, tb]
    let peven := ((Ival.ofQP c.c00).add (Ival.ofQP c.c11)).add (Ival.ofQP c.c20)
    let podd := ((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c21)
    let gamI := Ival.ofQP c.gamma
    let taI := Ival.ofQP cert.ta
    let tbI := Ival.ofQP cert.tb
    let ok_G := bisectCheck 10 (fun lo hi =>
      let tI : Ival := ⟨lo, hi⟩
      let pit := piIval.mul tI
      let expT := expNegIval pit.lo pit.hi
      let th1 := (Ival.ofInt 1).add ((Ival.ofInt 2).mul expT)
      let thN := th1.pow c.n
      let gamTerm := gamI.mul (thN.sub (Ival.ofInt 1))
      let ph := powHalfIval c.n tI
      if decide (0 < ph.lo) then
        let tn2 := ph.invPos
        let gI := (gamTerm.add (((Ival.ofInt 1).sub tn2).mul peven)).add
          (((Ival.ofInt 1).add tn2).mul podd)
        decide (0 < tI.lo) && decide (0 ≤ pit.lo) && decide (pit.hi ≤ 16 * S) &&
          decide (0 < cert.fMin + gI.lo)
      else false) taI.lo tbI.hi
    ok_dm0 && ok_dm2 && ok_dm1 && ok_pinf && ok_p1 && ok_p2 && ok_F && ok_G

/-! ### Soundness of `checkCertAllT` -/

set_option maxHeartbeats 1200000 in
lemma checkCertAllT_sound_all (cert : CertAllT) (hchk : checkCertAllT cert = true) :
    2 ≤ cert.c.n ∧ (1 : ℝ) ≤ cert.c.La.toReal ∧ cert.c.La.toReal ≤ cert.c.Lb.toReal ∧
    (1 : ℝ) ≤ cert.ta.toReal ∧ cert.ta.toReal ≤ cert.tb.toReal ∧
    (1 : ℝ) ≤ cert.Rd2.toReal ∧ (0 : ℝ) ≤ cert.c.gamma.toReal ∧
    cert.c.c20.toReal + cert.c.c21.toReal =
      -(3 : ℝ) / 4 * (((cert.c.n : ℝ) - 1) / (cert.c.n : ℝ)) ^ 2 ∧
    (∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, max 0 (cert.c.La.toReal ^ 2 - s) ≤ u → 0 ≤ cert.c.Qp s u) ∧
    (∀ L : ℝ, cert.c.La.toReal ≤ L → L ≤ cert.c.Lb.toReal →
      ∀ m : ℕ, ∀ u : ℝ, max 0 (cert.Rd2.toReal - (m : ℝ) ^ 2 / L ^ 2) ≤ u →
        0 ≤ cert.c.Qd ((m : ℝ) ^ 2 / L ^ 2) u) ∧
    (∀ t L : ℝ, cert.ta.toReal ≤ t → t ≤ cert.tb.toReal →
      cert.c.La.toReal ≤ L → L ≤ cert.c.Lb.toReal →
      0 < 2 * cert.c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) +
        cert.c.gamma.toReal * ((1 + 2 * Real.exp (-Real.pi * t)) ^ cert.c.n - 1) +
        (1 - t ^ (-(cert.c.n : ℝ) / 2)) * certPeven cert.c +
        (1 + t ^ (-(cert.c.n : ℝ) / 2)) * certPodd cert.c) := by
  have hS : (0 : ℝ) < (S : ℝ) := S_pos_real
  unfold checkCertAllT at hchk
  have hpre : cert.precond = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hpre_un := hpre
  simp only [CertAllT.precond, Bool.and_eq_true, decide_eq_true_eq] at hpre_un
  obtain ⟨⟨⟨⟨⟨⟨hcpre, hdta⟩, hdtb⟩, hdRd2⟩, hta1I⟩, htatbB⟩, hRd21I⟩ := hpre_un
  simp only [Cert21.precond, Bool.and_eq_true, decide_eq_true_eq] at hcpre
  obtain ⟨⟨⟨⟨⟨hdens, hn2⟩, hLa1I⟩, hLaLbB⟩, hgam0I⟩, hc2I⟩ := hcpre
  have hdens_un := hdens
  simp only [Cert21.densPos, Bool.and_eq_true, decide_eq_true_eq] at hdens_un
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdLa, hdLb⟩, hdmu⟩, hdgam⟩, hdc00⟩, hdc01⟩, hdc10⟩, hdc11⟩, hdc20⟩, hdc21⟩ := hdens_un
  set c := cert.c
  have hLa1 : (1 : ℝ) ≤ c.La.toReal := by
    simp only [QPair.toReal]
    rw [le_div_iff₀ (by exact_mod_cast hdLa : (0 : ℝ) < (c.La.den : ℝ))]
    simpa using (show (c.La.den : ℝ) ≤ (c.La.num : ℝ) by exact_mod_cast hLa1I)
  have hLaLb : c.La.toReal ≤ c.Lb.toReal := QPair.le_sound hdLa hdLb hLaLbB
  have hta1 : (1 : ℝ) ≤ cert.ta.toReal := by
    simp only [QPair.toReal]
    rw [le_div_iff₀ (by exact_mod_cast hdta : (0 : ℝ) < (cert.ta.den : ℝ))]
    simpa using (show (cert.ta.den : ℝ) ≤ (cert.ta.num : ℝ) by exact_mod_cast hta1I)
  have htatb : cert.ta.toReal ≤ cert.tb.toReal := QPair.le_sound hdta hdtb htatbB
  have hRd21 : (1 : ℝ) ≤ cert.Rd2.toReal := by
    simp only [QPair.toReal]
    rw [le_div_iff₀ (by exact_mod_cast hdRd2 : (0 : ℝ) < (cert.Rd2.den : ℝ))]
    simpa using (show (cert.Rd2.den : ℝ) ≤ (cert.Rd2.num : ℝ) by exact_mod_cast hRd21I)
  have hgam0 : (0 : ℝ) ≤ c.gamma.toReal :=
    div_nonneg (by exact_mod_cast hgam0I) (le_of_lt (by exact_mod_cast hdgam))
  have hc2R : c.c20.toReal + c.c21.toReal = -(3 : ℝ) / 4 * (((c.n : ℝ) - 1) / (c.n : ℝ)) ^ 2 := by
    have hR : (4 : ℝ) * (c.n : ℝ) * (c.n : ℝ) *
        ((c.c20.num : ℝ) * (c.c21.den : ℝ) + (c.c21.num : ℝ) * (c.c20.den : ℝ)) =
        -3 * ((c.n : ℝ) - 1) * ((c.n : ℝ) - 1) * ((c.c20.den : ℝ) * (c.c21.den : ℝ)) := by
      exact_mod_cast hc2I
    have hn0 : (c.n : ℝ) ≠ 0 := by positivity
    have hd20 : (c.c20.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdc20)
    have hd21 : (c.c21.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdc21)
    simp only [QPair.toReal]
    field_simp
    linarith
  have hLa_num_pos : (0 : ℤ) < c.La.num := lt_of_lt_of_le hdLa hLa1I
  have hLb_num_pos : (0 : ℤ) < c.Lb.num := by
    have : (0 : ℝ) < c.Lb.toReal := lt_of_lt_of_le (by linarith) hLaLb
    simp only [QPair.toReal] at this
    have hpos : (0 : ℝ) < (c.Lb.num : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hdLb)).mp this
    exact_mod_cast hpos
  set K := certCoeffsI c
  obtain ⟨hA, hB0, hB1, hB2, hCp0, hCp1, hD0, hD1, hD2, hE0, hE1, hE2⟩ := certCoeffsI_mem c hn2 hdens
  set La2I := Ival.ofRat (c.La.num * c.La.num) (c.La.den * c.La.den)
  set Lb2I := Ival.ofRat (c.Lb.num * c.Lb.num) (c.Lb.den * c.Lb.den)
  set Rd2I := Ival.ofQP cert.Rd2
  have hLa2 : La2I.mem (c.La.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.La.num * c.La.num) (mul_pos hdLa hdLa) using 1
    simp [QPair.toReal]; ring
  have hLb2 : Lb2I.mem (c.Lb.toReal ^ 2) := by
    convert Ival.ofRat_mem (c.Lb.num * c.Lb.num) (mul_pos hdLb hdLb) using 1
    simp [QPair.toReal]; ring
  have hRd2 : Rd2I.mem cert.Rd2.toReal := Ival.ofQP_mem hdRd2
  have hzero : (Ival.ofInt 0).mem (0 : ℝ) := by simpa using Ival.ofInt_mem 0
  have h1I : (Ival.ofInt 1).mem (1 : ℝ) := by simpa using Ival.ofInt_mem 1
  have h2I : (Ival.ofInt 2).mem (2 : ℝ) := by simpa using Ival.ofInt_mem 2
  have hm2I : (Ival.ofInt (-2)).mem (-2 : ℝ) := by simpa using Ival.ofInt_mem (-2)
  have h4I : (Ival.ofInt 4).mem (4 : ℝ) := by simpa using Ival.ofInt_mem 4
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hok_dm0, hok_dm2⟩, hok_dm1⟩, hok_pinf⟩, hok_p1⟩, hok_p2⟩, hok_F⟩, hok_G⟩ := hchk
  refine ⟨hn2, hLa1, hLaLb, hta1, htatb, hRd21, hgam0, hc2R, ?_, ?_, ?_⟩
  · -- PRIMAL POSITIVITY
    have hA_pos : 0 < c.A := by
      simp only [Cert21.A]
      have : (0 : ℝ) < (c.n : ℝ) := by exact_mod_cast (by omega : 0 < c.n)
      positivity
    have hqbP : Poly4.mem ⟨
        ((K.A.mul La2I).mul La2I).add ((K.B0.mul La2I).add K.Cp0),
        ((((Ival.ofInt (-2)).mul K.A).mul La2I).add (K.B1.mul La2I)).sub K.B0 |>.add K.Cp1,
        (K.A.add (K.B2.mul La2I)).sub K.B1, K.B2.neg, Ival.ofInt 0⟩
        (c.A * c.La.toReal ^ 2 * c.La.toReal ^ 2 + (c.B0 * c.La.toReal ^ 2 + c.Cp0))
        ((-2 * c.A * c.La.toReal ^ 2 + c.B1 * c.La.toReal ^ 2) - c.B0 + c.Cp1)
        ((c.A + c.B2 * c.La.toReal ^ 2) - c.B1) (-c.B2) 0 :=
      ⟨Ival.add_mem (Ival.mul_mem (Ival.mul_mem hA hLa2) hLa2) (Ival.add_mem (Ival.mul_mem hB0 hLa2) hCp0),
       Ival.add_mem (Ival.sub_mem (Ival.add_mem (Ival.mul_mem (Ival.mul_mem hm2I hA) hLa2)
         (Ival.mul_mem hB1 hLa2)) hB0) hCp1,
       Ival.sub_mem (Ival.add_mem hA (Ival.mul_mem hB2 hLa2)) hB1, Ival.neg_mem hB2, hzero⟩
    have hswP : Poly4.mem ⟨((Ival.ofInt 2).mul (K.A.mul La2I)).add K.B0,
        K.B1.sub ((Ival.ofInt 2).mul K.A), K.B2, Ival.ofInt 0, Ival.ofInt 0⟩
        (2 * (c.A * c.La.toReal ^ 2) + c.B0) (c.B1 - 2 * c.A) c.B2 0 0 :=
      ⟨Ival.add_mem (Ival.mul_mem h2I (Ival.mul_mem hA hLa2)) hB0,
       Ival.sub_mem hB1 (Ival.mul_mem h2I hA), hB2, hzero, hzero⟩
    have hdiscP : Poly4.mem ⟨
        ((Ival.ofInt 4).mul (K.A.mul K.Cp0)).sub (K.B0.mul K.B0),
        ((Ival.ofInt 4).mul (K.A.mul K.Cp1)).sub ((Ival.ofInt 2).mul (K.B0.mul K.B1)),
        ((K.B1.mul K.B1).add ((Ival.ofInt 2).mul (K.B0.mul K.B2))).neg,
        ((Ival.ofInt 2).mul (K.B1.mul K.B2)).neg, (K.B2.mul K.B2).neg⟩
        (4 * (c.A * c.Cp0) - c.B0 * c.B0) (4 * (c.A * c.Cp1) - 2 * (c.B0 * c.B1))
        (-(c.B1 * c.B1 + 2 * (c.B0 * c.B2))) (-(2 * (c.B1 * c.B2))) (-(c.B2 * c.B2)) :=
      ⟨Ival.sub_mem (Ival.mul_mem h4I (Ival.mul_mem hA hCp0)) (Ival.mul_mem hB0 hB0),
       Ival.sub_mem (Ival.mul_mem h4I (Ival.mul_mem hA hCp1)) (Ival.mul_mem h2I (Ival.mul_mem hB0 hB1)),
       Ival.neg_mem (Ival.add_mem (Ival.mul_mem hB1 hB1) (Ival.mul_mem h2I (Ival.mul_mem hB0 hB2))),
       Ival.neg_mem (Ival.mul_mem h2I (Ival.mul_mem hB1 hB2)),
       Ival.neg_mem (Ival.mul_mem hB2 hB2)⟩
    have hdisc_eq : ∀ s : ℝ,
        (4 * (c.A * c.Cp0) - c.B0 * c.B0) + (4 * (c.A * c.Cp1) - 2 * (c.B0 * c.B1)) * s +
        (-(c.B1 * c.B1 + 2 * (c.B0 * c.B2))) * s ^ 2 + (-(2 * (c.B1 * c.B2))) * s ^ 3 +
        (-(c.B2 * c.B2)) * s ^ 4 = 4 * c.A * c.Cp s - (c.B s) ^ 2 := by
      intro s; simp only [Cert21.B, Cert21.Cp]; ring
    intro s hs u hu
    rw [c.Qp_eq hc2R s u]
    by_cases hs1 : s ≤ c.La.toReal ^ 2
    · have hu_ge : c.La.toReal ^ 2 - s ≤ u := le_trans (le_max_right _ _) hu
      have hbis := bisectCheck_sound (P := fun x =>
          (0 ≤ 2 * c.A * (c.La.toReal ^ 2 - x) + c.B x ∧
           0 ≤ c.A * (c.La.toReal ^ 2 - x) ^ 2 + c.B x * (c.La.toReal ^ 2 - x) + c.Cp x) ∨
          0 ≤ 4 * c.A * c.Cp x - (c.B x) ^ 2) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpr
        rcases hpr with ⟨hsw_ge, hqb_ge⟩ | hdisc_ge
        · left
          refine ⟨?_, ?_⟩
          · have hle := Poly4.centeredLo_le hswP ⟨hx1, hx2⟩
            have heq : 2 * c.A * (c.La.toReal ^ 2 - x) + c.B x =
                (2 * (c.A * c.La.toReal ^ 2) + c.B0) + (c.B1 - 2 * c.A) * x + c.B2 * x ^ 2 +
                0 * x ^ 3 + 0 * x ^ 4 := by simp only [Cert21.B]; ring
            rw [heq]; exact le_trans (div_nonneg_of_int hsw_ge) hle
          · have hle := Poly4.centeredLo_le hqbP ⟨hx1, hx2⟩
            have heq : c.A * (c.La.toReal ^ 2 - x) ^ 2 + c.B x * (c.La.toReal ^ 2 - x) + c.Cp x =
                (c.A * c.La.toReal ^ 2 * c.La.toReal ^ 2 + (c.B0 * c.La.toReal ^ 2 + c.Cp0)) +
                ((-2 * c.A * c.La.toReal ^ 2 + c.B1 * c.La.toReal ^ 2) - c.B0 + c.Cp1) * x +
                ((c.A + c.B2 * c.La.toReal ^ 2) - c.B1) * x ^ 2 + (-c.B2) * x ^ 3 + 0 * x ^ 4 := by
              simp only [Cert21.B, Cert21.Cp]; ring
            rw [heq]; exact le_trans (div_nonneg_of_int hqb_ge) hle
        · right
          have hle := Poly4.centeredLo_le hdiscP ⟨hx1, hx2⟩
          rw [hdisc_eq] at hle
          exact le_trans (div_nonneg_of_int hdisc_ge) hle) 12 0 La2I.hi hok_p1 s (by simpa using hs) (le_trans hs1 hLa2.2)
      rcases hbis with ⟨hsw_nn, hqb_nn⟩ | hdisc_nn
      · set u0 := c.La.toReal ^ 2 - s
        have heq : c.A * u ^ 2 + c.B s * u + c.Cp s =
            c.A * (u - u0) ^ 2 + (2 * c.A * u0 + c.B s) * (u - u0) +
            (c.A * u0 ^ 2 + c.B s * u0 + c.Cp s) := by ring
        rw [heq]
        have hdu : 0 ≤ u - u0 := by linarith
        nlinarith [sq_nonneg (u - u0)]
      · have h4 : 4 * c.A * (c.A * u ^ 2 + c.B s * u + c.Cp s) =
            (2 * c.A * u + c.B s) ^ 2 + (4 * c.A * c.Cp s - (c.B s) ^ 2) := by ring
        nlinarith [sq_nonneg (2 * c.A * u + c.B s)]
    · push Not at hs1
      have hu_ge : 0 ≤ u := le_trans (le_max_left _ _) hu
      by_cases hs2 : s ≤ 10
      · have hBP : Poly4.mem ⟨K.B0, K.B1, K.B2, Ival.ofInt 0, Ival.ofInt 0⟩ c.B0 c.B1 c.B2 0 0 :=
          ⟨hB0, hB1, hB2, hzero, hzero⟩
        have hCpP : Poly4.mem ⟨K.Cp0, K.Cp1, Ival.ofInt 0, Ival.ofInt 0, Ival.ofInt 0⟩ c.Cp0 c.Cp1 0 0 0 :=
          ⟨hCp0, hCp1, hzero, hzero, hzero⟩
        have hbis := bisectCheck_sound (P := fun x =>
            (0 ≤ c.B x ∧ 0 ≤ c.Cp x) ∨ 0 ≤ 4 * c.A * c.Cp x - (c.B x) ^ 2) (by
          intro lo hi hpr x hx1 hx2
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpr
          rcases hpr with ⟨hB_ge, hCp_ge⟩ | hdisc_ge
          · left
            refine ⟨?_, ?_⟩
            · have hle := Poly4.centeredLo_le hBP ⟨hx1, hx2⟩
              have heq : c.B x = c.B0 + c.B1 * x + c.B2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
                simp only [Cert21.B]; ring
              rw [heq]; exact le_trans (div_nonneg_of_int hB_ge) hle
            · have hle := Poly4.centeredLo_le hCpP ⟨hx1, hx2⟩
              have heq : c.Cp x = c.Cp0 + c.Cp1 * x + 0 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
                simp only [Cert21.Cp]; ring
              rw [heq]; exact le_trans (div_nonneg_of_int hCp_ge) hle
          · right
            have hle := Poly4.centeredLo_le hdiscP ⟨hx1, hx2⟩
            rw [hdisc_eq] at hle
            exact le_trans (div_nonneg_of_int hdisc_ge) hle) 12 La2I.lo (10 * S) hok_p2 s
          (le_trans hLa2.1 (le_of_lt hs1)) (by
            have : ((10 * S : ℤ) : ℝ) / (S : ℝ) = 10 := by push_cast; field_simp
            linarith)
        rcases hbis with ⟨hB_nn, hCp_nn⟩ | hdisc_nn
        · nlinarith [sq_nonneg u]
        · have h4 : 4 * c.A * (c.A * u ^ 2 + c.B s * u + c.Cp s) =
              (2 * c.A * u + c.B s) ^ 2 + (4 * c.A * c.Cp s - (c.B s) ^ 2) := by ring
          nlinarith [sq_nonneg (2 * c.A * u + c.B s)]
      · push Not at hs2
        simp only [decide_eq_true_eq] at hok_pinf
        obtain ⟨⟨⟨⟨hB2_lo, hB10_lo⟩, hBp10_lo⟩, hCp1_lo⟩, hCp10_lo⟩ := hok_pinf
        have h10I : (Ival.ofInt 10).mem (10 : ℝ) := by simpa using Ival.ofInt_mem 10
        have h20I : (Ival.ofInt 20).mem (20 : ℝ) := by simpa using Ival.ofInt_mem 20
        have hB10I := Ival.add_mem hB0 (Ival.mul_mem h10I (Ival.add_mem hB1 (Ival.mul_mem h10I hB2)))
        have hBp10I := Ival.add_mem hB1 (Ival.mul_mem h20I hB2)
        have hCp10I := Ival.add_mem hCp0 (Ival.mul_mem hCp1 h10I)
        have hB2_nn : 0 ≤ c.B2 := le_trans (div_nonneg_of_int hB2_lo) hB2.1
        have hB10_nn : 0 ≤ c.B0 + 10 * (c.B1 + 10 * c.B2) := le_trans (div_nonneg_of_int hB10_lo) hB10I.1
        have hBp10_nn : 0 ≤ c.B1 + 20 * c.B2 := le_trans (div_nonneg_of_int hBp10_lo) hBp10I.1
        have hCp1_nn : 0 ≤ c.Cp1 := le_trans (div_nonneg_of_int hCp1_lo) hCp1.1
        have hCp10_nn : 0 ≤ c.Cp0 + c.Cp1 * 10 := le_trans (div_nonneg_of_int hCp10_lo) hCp10I.1
        have hB_nn : 0 ≤ c.B s := by
          have heq : c.B s = (c.B0 + 10 * (c.B1 + 10 * c.B2)) +
              (c.B1 + 20 * c.B2) * (s - 10) + c.B2 * (s - 10) ^ 2 := by simp only [Cert21.B]; ring
          rw [heq]; nlinarith [sq_nonneg (s - 10)]
        have hCp_nn : 0 ≤ c.Cp s := by
          have heq : c.Cp s = (c.Cp0 + c.Cp1 * 10) + c.Cp1 * (s - 10) := by simp only [Cert21.Cp]; ring
          rw [heq]; nlinarith
        nlinarith [sq_nonneg u]
  · -- DUAL POSITIVITY (with fixed dual packing radius Rd2)
    intro L hLaL hLLb m u hu
    rw [c.Qd_eq]
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL_pos : 0 < L := by linarith
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    match m with
    | 0 =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero] at hu ⊢
      have hu_ge : cert.Rd2.toReal ≤ u := le_trans (le_max_right _ _) hu
      simp only [decide_eq_true_eq] at hok_dm0
      have hD0_nn : 0 ≤ c.D0 := le_trans (div_nonneg_of_int hok_dm0.1) hD0.1
      have hDE0I := Ival.add_mem (Ival.mul_mem hD0 hRd2) hE0
      have hDE0_nn : 0 ≤ c.D0 * cert.Rd2.toReal + c.E0 := le_trans (div_nonneg_of_int hok_dm0.2) hDE0I.1
      simp only [Cert21.D, Cert21.E]; ring_nf
      nlinarith
    | 1 =>
      simp only [Nat.cast_one, one_pow] at hu ⊢
      set s1 : ℝ := 1 / L ^ 2
      have hs1_lo_mem : (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem (1 / c.Lb.toReal ^ 2) := by
        convert Ival.ofRat_mem (c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
        have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
        have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hs1_hi_mem : (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).mem (1 / c.La.toReal ^ 2) := by
        convert Ival.ofRat_mem (c.La.den * c.La.den) (mul_pos hLa_num_pos hLa_num_pos) using 1
        have h1 : (c.La.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLa)
        have h2 : (c.La.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLa_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hs1_lo : ((Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo : ℝ) / (S : ℝ) ≤ s1 :=
        le_trans hs1_lo_mem.1 (one_div_le_one_div_of_le (by positivity) hL2_le)
      have hs1_hi : s1 ≤ ((Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi : ℝ) / (S : ℝ) :=
        le_trans (one_div_le_one_div_of_le (by positivity) hL2_ge) hs1_hi_mem.2
      have hDP : Poly4.mem ⟨K.D0, K.D1, K.D2, Ival.ofInt 0, Ival.ofInt 0⟩ c.D0 c.D1 c.D2 0 0 :=
        ⟨hD0, hD1, hD2, hzero, hzero⟩
      have hPm1P : Poly4.mem ⟨
          (K.D0.mul Rd2I).add K.E0,
          ((K.D1.mul Rd2I).sub K.D0).add K.E1,
          ((K.D2.mul Rd2I).sub K.D1).add K.E2,
          K.D2.neg, Ival.ofInt 0⟩
          (c.D0 * cert.Rd2.toReal + c.E0)
          (c.D1 * cert.Rd2.toReal - c.D0 + c.E1)
          (c.D2 * cert.Rd2.toReal - c.D1 + c.E2)
          (-c.D2) 0 :=
        ⟨Ival.add_mem (Ival.mul_mem hD0 hRd2) hE0,
         Ival.add_mem (Ival.sub_mem (Ival.mul_mem hD1 hRd2) hD0) hE1,
         Ival.add_mem (Ival.sub_mem (Ival.mul_mem hD2 hRd2) hD1) hE2,
         Ival.neg_mem hD2, hzero⟩
      have hbis := bisectCheck_sound (P := fun x =>
          0 ≤ c.D x ∧ 0 ≤ c.D x * (cert.Rd2.toReal - x) + c.E x) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        refine ⟨?_, ?_⟩
        · have hle := Poly4.centeredLo_le hDP ⟨hx1, hx2⟩
          have heq : c.D x = c.D0 + c.D1 * x + c.D2 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
            simp only [Cert21.D]; ring
          rw [heq]; exact le_trans (div_nonneg_of_int hpr.1) hle
        · have hle := Poly4.centeredLo_le hPm1P ⟨hx1, hx2⟩
          have heq : c.D x * (cert.Rd2.toReal - x) + c.E x =
              (c.D0 * cert.Rd2.toReal + c.E0) +
              (c.D1 * cert.Rd2.toReal - c.D0 + c.E1) * x +
              (c.D2 * cert.Rd2.toReal - c.D1 + c.E2) * x ^ 2 +
              (-c.D2) * x ^ 3 + 0 * x ^ 4 := by
            simp only [Cert21.D, Cert21.E]; ring
          rw [heq]; exact le_trans (div_nonneg_of_int hpr.2) hle) 12
        (Ival.ofRat (c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).lo
        (Ival.ofRat (c.La.den * c.La.den) (c.La.num * c.La.num)).hi hok_dm1 s1 hs1_lo hs1_hi
      have hu_ge : cert.Rd2.toReal - s1 ≤ u := le_trans (le_max_right _ _) hu
      nlinarith [hbis.1, hbis.2]
    | k + 2 =>
      have hu_ge : 0 ≤ u := le_trans (le_max_left _ _) hu
      have hs2I : (Ival.ofRat (4 * c.Lb.den * c.Lb.den) (c.Lb.num * c.Lb.num)).mem (4 / c.Lb.toReal ^ 2) := by
        convert Ival.ofRat_mem (4 * c.Lb.den * c.Lb.den) (mul_pos hLb_num_pos hLb_num_pos) using 1
        have h1 : (c.Lb.den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdLb)
        have h2 : (c.Lb.num : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hLb_num_pos)
        simp only [QPair.toReal]; push_cast; field_simp
      have hD_ge := checkQuadGe_sound hD0 hD1 hD2 hs2I hok_dm2.1
      have hE_ge := checkQuadGe_sound hE0 hE1 hE2 hs2I hok_dm2.2
      have hs_ge : 4 / c.Lb.toReal ^ 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2 := by
        have hk2 : (4 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          nlinarith
        calc 4 / c.Lb.toReal ^ 2
            ≤ 4 / L ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hL2_le
          _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2 := div_le_div_of_nonneg_right hk2 (by positivity)
      have hDs : 0 ≤ c.D (((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2) := hD_ge _ hs_ge
      have hEs : 0 ≤ c.E (((k + 2 : ℕ) : ℝ) ^ 2 / L ^ 2) := hE_ge _ hs_ge
      nlinarith
  · -- STRICT POSITIVE SEPARABLE OBJECTIVE F(L^2) + G(t) > 0
    intro t L htaL htbL hLaL hLbL
    have hL1 : (1 : ℝ) ≤ L := le_trans hLa1 hLaL
    have hL2_ge : c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
    have hL2_le : L ^ 2 ≤ c.Lb.toReal ^ 2 := by nlinarith
    rw [c.Qp_eq hc2R (L ^ 2) 0]
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add]
    -- Part A: F(L^2) ≥ fMin / S
    have hF_lb : (cert.fMin : ℝ) / (S : ℝ) ≤ 2 * c.Cp (L ^ 2) * Real.exp (-Real.pi * L ^ 2) := by
      have hbis := bisectCheck_sound (P := fun x =>
          (cert.fMin : ℝ) / (S : ℝ) ≤ 2 * c.Cp x * Real.exp (-Real.pi * x)) (by
        intro lo hi hpr x hx1 hx2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
        obtain ⟨⟨hpis_lo, hpis_hi⟩, hf_ge⟩ := hpr
        have hsI : (Ival.mk lo hi).mem x := ⟨hx1, hx2⟩
        have hcpI : (K.Cp0.add (K.Cp1.mul ⟨lo, hi⟩)).mem (c.Cp x) := Ival.add_mem hCp0 (Ival.mul_mem hCp1 hsI)
        have hpis := Ival.mul_mem piIval_mem hsI
        have hexpI := expNegIval_mem hpis hpis_lo hpis_hi
        have hfI := Ival.mul_mem h2I (Ival.mul_mem hcpI hexpI)
        have hle : (cert.fMin : ℝ) / (S : ℝ) ≤ (((_ : ℤ) : ℝ) / (S : ℝ)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hf_ge) (le_of_lt hS)
        have h1 := hfI.1
        have hneg : 2 * (c.Cp x * Real.exp (-(Real.pi * x))) = 2 * c.Cp x * Real.exp (-Real.pi * x) := by
          rw [show -(Real.pi * x) = -Real.pi * x by ring]; ring
        rw [hneg] at h1
        exact le_trans hle h1) 10 La2I.lo Lb2I.hi hok_F (L ^ 2) (le_trans hLa2.1 hL2_ge) (le_trans hL2_le hLb2.2)
      exact hbis
    -- Part B: 0 < fMin / S + G(t)
    have hpevenI : (((Ival.ofQP c.c00).add (Ival.ofQP c.c11)).add (Ival.ofQP c.c20)).mem (certPeven c) :=
      Ival.add_mem (Ival.add_mem (Ival.ofQP_mem hdc00) (Ival.ofQP_mem hdc11)) (Ival.ofQP_mem hdc20)
    have hpoddI : (((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c21)).mem (certPodd c) :=
      Ival.add_mem (Ival.add_mem (Ival.ofQP_mem hdc01) (Ival.ofQP_mem hdc10)) (Ival.ofQP_mem hdc21)
    have htaI : (Ival.ofQP cert.ta).mem cert.ta.toReal := Ival.ofQP_mem hdta
    have htbI : (Ival.ofQP cert.tb).mem cert.tb.toReal := Ival.ofQP_mem hdtb
    have hG_lb : 0 < (cert.fMin : ℝ) / (S : ℝ) +
        (c.gamma.toReal * ((1 + 2 * Real.exp (-Real.pi * t)) ^ c.n - 1) +
        (1 - t ^ (-(c.n : ℝ) / 2)) * certPeven c +
        (1 + t ^ (-(c.n : ℝ) / 2)) * certPodd c) := by
      have hbis := bisectCheck_sound (P := fun x =>
          0 < (cert.fMin : ℝ) / (S : ℝ) +
            (c.gamma.toReal * ((1 + 2 * Real.exp (-Real.pi * x)) ^ c.n - 1) +
            (1 - x ^ (-(c.n : ℝ) / 2)) * certPeven c +
            (1 + x ^ (-(c.n : ℝ) / 2)) * certPodd c)) (by
        intro lo hi hpr x hx1 hx2
        split_ifs at hpr with hph_pos
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hph_pos hpr
        obtain ⟨⟨⟨ht_lo_pos, hpit_lo⟩, hpit_hi⟩, hsum_pos⟩ := hpr
        set tI : Ival := ⟨lo, hi⟩
        have htI : tI.mem x := ⟨hx1, hx2⟩
        have hx_pos : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast ht_lo_pos) hS) hx1
        set pit := piIval.mul tI
        have hpit : pit.mem (Real.pi * x) := Ival.mul_mem piIval_mem htI
        have hexpT := expNegIval_mem hpit hpit_lo hpit_hi
        set th1 := (Ival.ofInt 1).add ((Ival.ofInt 2).mul (expNegIval pit.lo pit.hi))
        have hth1 : th1.mem (1 + 2 * Real.exp (-Real.pi * x)) := by
          have h := Ival.add_mem h1I (Ival.mul_mem h2I hexpT)
          rwa [show -(Real.pi * x) = -Real.pi * x by ring] at h
        have hthN := Ival.pow_mem hth1 c.n
        have hgamT := Ival.mul_mem (Ival.ofQP_mem hdgam) (Ival.sub_mem hthN h1I)
        have hph := powHalfIval_mem (n := c.n) htI (le_of_lt ht_lo_pos) hx_pos
        set tn2 := (powHalfIval c.n tI).invPos
        have htn2 : tn2.mem (x ^ (-(c.n : ℝ) / 2)) := by
          have hinv := Ival.invPos_mem hph hph_pos
          have heq : 1 / x ^ ((c.n : ℝ) / 2) = x ^ (-(c.n : ℝ) / 2) := by
            rw [one_div, ← Real.rpow_neg hx_pos.le, neg_div]
          rwa [heq] at hinv
        set gI := (((Ival.ofQP c.gamma).mul ((th1.pow c.n).sub (Ival.ofInt 1))).add
          (((Ival.ofInt 1).sub tn2).mul (((Ival.ofQP c.c00).add (Ival.ofQP c.c11)).add (Ival.ofQP c.c20)))).add
          (((Ival.ofInt 1).add tn2).mul (((Ival.ofQP c.c01).add (Ival.ofQP c.c10)).add (Ival.ofQP c.c21)))
        have hgI : gI.mem (c.gamma.toReal * ((1 + 2 * Real.exp (-Real.pi * x)) ^ c.n - 1) +
            (1 - x ^ (-(c.n : ℝ) / 2)) * certPeven c +
            (1 + x ^ (-(c.n : ℝ) / 2)) * certPodd c) :=
          Ival.add_mem
            (Ival.add_mem hgamT (Ival.mul_mem (Ival.sub_mem h1I htn2) hpevenI))
            (Ival.mul_mem (Ival.add_mem h1I htn2) hpoddI)
        have hpos : (0 : ℝ) < ((cert.fMin + gI.lo : ℤ) : ℝ) / (S : ℝ) :=
          div_pos (by exact_mod_cast hsum_pos) hS
        have hadd : ((cert.fMin + gI.lo : ℤ) : ℝ) / (S : ℝ) =
            (cert.fMin : ℝ) / (S : ℝ) + (gI.lo : ℝ) / (S : ℝ) := by push_cast; ring
        linarith [hgI.1]) 10 (Ival.ofQP cert.ta).lo (Ival.ofQP cert.tb).hi hok_G t
        (le_trans htaI.1 htaL) (le_trans htbL htbI.2)
      exact hbis
    linarith

/-- Primal positivity extracted from `checkCertAllT`. -/
theorem certAllT_primal_nonneg (cert : CertAllT) (hchk : checkCertAllT cert = true)
    {L : ℝ} (hLa : cert.c.La.toReal ≤ L) :
    ∀ s : ℝ, 0 ≤ s → ∀ u : ℝ, max 0 (L ^ 2 - s) ≤ u → 0 ≤ cert.c.Qp s u := by
  have hall := checkCertAllT_sound_all cert hchk
  have hLa1 : (1 : ℝ) ≤ cert.c.La.toReal := hall.2.1
  have hL2 : cert.c.La.toReal ^ 2 ≤ L ^ 2 := by nlinarith
  intro s hs u hu
  exact hall.2.2.2.2.2.2.2.2.1 s hs u (le_trans (max_le_max_left 0 (by linarith)) hu)

/-- Dual positivity extracted from `checkCertAllT`. -/
theorem certAllT_dual_nonneg (cert : CertAllT) (hchk : checkCertAllT cert = true)
    {L : ℝ} (hLa : cert.c.La.toReal ≤ L) (hLb : L ≤ cert.c.Lb.toReal) :
    ∀ m : ℕ, ∀ u : ℝ, max 0 (cert.Rd2.toReal - (m : ℝ) ^ 2 / L ^ 2) ≤ u →
      0 ≤ cert.c.Qd ((m : ℝ) ^ 2 / L ^ 2) u :=
  (checkCertAllT_sound_all cert hchk).2.2.2.2.2.2.2.2.2.1 L hLa hLb

/-- **Master Soundness Theorem (`cert21_all_t_sound`)**:
If `checkCertAllT cert = true`, then no strictly stable critical lattice at parameter `t ∈ [ta, tb]`
with rescaled shortest vector `L̃ = √t L ∈ [La, Lb]` can satisfy the `t`-rescaled `(2, 1)`
Poisson summation identity, `H ≤ 0`, `E = 0`, `Θ ≥ (1 + 2 e^{-π t})^n`, primal lower bound
with forced shortest-vector pair `(±L̃, 0)`, and dual nonnegativity. -/
theorem cert21_all_t_sound (cert : CertAllT) (hchk : checkCertAllT cert = true)
    {t L : ℝ}
    (hta : cert.ta.toReal ≤ t) (htb : t ≤ cert.tb.toReal)
    (hLa : cert.c.La.toReal ≤ L) (hLb : L ≤ cert.c.Lb.toReal)
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 3 → Fin 2 → ℝ}
    (hPoisson : ∀ a : Fin 3, ∀ b : Fin 2,
      1 + P_basis_sum a b = t ^ (-(cert.c.n : ℝ) / 2) * basisSign a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (1 + 2 * Real.exp (-Real.pi * t)) ^ cert.c.n ≤ Θ)
    (hPrimal : 2 * cert.c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
      KH_sum + cert.c.mu.toReal * KE_sum +
        (∑ a : Fin 3, ∑ b : Fin 2, (cert.c.coeff a b).toReal * P_basis_sum a b) -
        cert.c.gamma.toReal * (Θ - 1))
    (hDual : 0 ≤ -(∑ a : Fin 3, ∑ b : Fin 2,
        basisSign a b * (cert.c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hall := checkCertAllT_sound_all cert hchk
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [hall.2.2.2.1]) hta
  have htn2_pos : 0 ≤ t ^ (-(cert.c.n : ℝ) / 2) := (Real.rpow_pos_of_pos ht_pos _).le
  have hgam : 0 ≤ cert.c.gamma.toReal := hall.2.2.2.2.2.2.1
  have hobj := hall.2.2.2.2.2.2.2.2.2.2 t L hta htb hLa hLb
  have hPois_lin :
      (∑ a : Fin 3, ∑ b : Fin 2, (cert.c.coeff a b).toReal * P_basis_sum a b) -
      t ^ (-(cert.c.n : ℝ) / 2) *
        (∑ a : Fin 3, ∑ b : Fin 2, basisSign a b * (cert.c.coeff a b).toReal * Phat_basis_sum a b) =
      -((1 - t ^ (-(cert.c.n : ℝ) / 2)) * certPeven cert.c +
        (1 + t ^ (-(cert.c.n : ℝ) / 2)) * certPodd cert.c) := by
    have hterm : ∀ a : Fin 3, ∀ b : Fin 2,
        (cert.c.coeff a b).toReal * P_basis_sum a b -
        t ^ (-(cert.c.n : ℝ) / 2) *
          (basisSign a b * (cert.c.coeff a b).toReal * Phat_basis_sum a b) =
        t ^ (-(cert.c.n : ℝ) / 2) * (basisSign a b * (cert.c.coeff a b).toReal) -
          (cert.c.coeff a b).toReal := by
      intro a b
      have h := hPoisson a b
      linear_combination (cert.c.coeff a b).toReal * h
    have h00 := hterm 0 0
    have h01 := hterm 0 1
    have h10 := hterm 1 0
    have h11 := hterm 1 1
    have h20 := hterm 2 0
    have h21 := hterm 2 1
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, certPeven, certPodd,
      Cert21.coeff, basisSign] at h00 h01 h10 h11 h20 h21 ⊢
    norm_num at h00 h01 h10 h11 h20 h21 ⊢
    linear_combination h00 + h01 + h10 + h11 + h20 + h21
  have hDual_scaled : 0 ≤ -(t ^ (-(cert.c.n : ℝ) / 2) *
      (∑ a : Fin 3, ∑ b : Fin 2, basisSign a b * (cert.c.coeff a b).toReal * Phat_basis_sum a b)) := by
    have := mul_nonneg htn2_pos hDual
    linarith
  have hgam_le : cert.c.gamma.toReal * ((1 + 2 * Real.exp (-Real.pi * t)) ^ cert.c.n - 1) ≤
      cert.c.gamma.toReal * (Θ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hgam
  rw [hKE, mul_zero] at hPrimal
  linarith

/-! ## Section 3: Universal Dual Packing Constants & ERSD Endpoints for `n ∈ {8, 9, 10}` -/

/-- Exact universal dual packing constant `c_n = π / (√((n-1)/n) + √((n+2)/(2n)))²`. -/
noncomputable def dualPackingConst (n : ℕ) : ℝ :=
  Real.pi / (Real.sqrt (((n : ℝ) - 1) / (n : ℝ)) + Real.sqrt (((n : ℝ) + 2) / (2 * (n : ℝ)))) ^ 2

/-- Certified rational lower bound `Rd2_n n ≤ dualPackingConst n` for `n ∈ {8, 9, 10}`. -/
def Rd2_n : ℕ → QPair
  | 8 => ⟨10545, 10000⟩
  | 9 => ⟨10563, 10000⟩
  | 10 => ⟨10578, 10000⟩
  | _ => ⟨1, 1⟩

/-- Certified rational upper bound `L_end_allT n ≥ √((n + 2) / (2π))` for `n ∈ {8, 9, 10}`. -/
def L_end_allT : ℕ → QPair
  | 8 => ⟨631, 500⟩
  | 9 => ⟨827, 625⟩
  | 10 => ⟨691, 500⟩
  | _ => ⟨1, 1⟩

theorem Rd2_n_le_dualPackingConst {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 10) :
    (Rd2_n n).toReal ≤ dualPackingConst n := by
  have hpi : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  interval_cases n
  · -- n = 8
    simp only [Rd2_n, QPair.toReal, dualPackingConst]
    push_cast
    have ha : (0 : ℝ) ≤ ((8 : ℝ) - 1) / (8 : ℝ) := by norm_num
    have hb : (0 : ℝ) ≤ ((8 : ℝ) + 2) / (2 * (8 : ℝ)) := by norm_num
    set a := Real.sqrt (((8 : ℝ) - 1) / (8 : ℝ))
    set b := Real.sqrt (((8 : ℝ) + 2) / (2 * (8 : ℝ)))
    have hC_pos : 0 < (a + b) ^ 2 := by
      have : 0 < b := Real.sqrt_pos.mpr (by norm_num)
      have : 0 ≤ a := Real.sqrt_nonneg _
      positivity
    have hab_sq : (a + b) ^ 2 = 3 / 2 + 2 * Real.sqrt (35 / 64) := by
      dsimp only [a, b]
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
      ring_nf
    have hsqrt : Real.sqrt (35 / 64) ≤ 59161 / 80000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [le_div_iff₀ hC_pos]
    nlinarith
  · -- n = 9
    simp only [Rd2_n, QPair.toReal, dualPackingConst]
    push_cast
    have ha : (0 : ℝ) ≤ ((9 : ℝ) - 1) / (9 : ℝ) := by norm_num
    have hb : (0 : ℝ) ≤ ((9 : ℝ) + 2) / (2 * (9 : ℝ)) := by norm_num
    set a := Real.sqrt (((9 : ℝ) - 1) / (9 : ℝ))
    set b := Real.sqrt (((9 : ℝ) + 2) / (2 * (9 : ℝ)))
    have hC_pos : 0 < (a + b) ^ 2 := by
      have : 0 < b := Real.sqrt_pos.mpr (by norm_num)
      have : 0 ≤ a := Real.sqrt_nonneg _
      positivity
    have hab_sq : (a + b) ^ 2 = 3 / 2 + 2 * Real.sqrt (44 / 81) := by
      dsimp only [a, b]
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
      ring_nf
    have hsqrt : Real.sqrt (44 / 81) ≤ 66333 / 90000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [le_div_iff₀ hC_pos]
    nlinarith
  · -- n = 10
    simp only [Rd2_n, QPair.toReal, dualPackingConst]
    push_cast
    have ha : (0 : ℝ) ≤ ((10 : ℝ) - 1) / (10 : ℝ) := by norm_num
    have hb : (0 : ℝ) ≤ ((10 : ℝ) + 2) / (2 * (10 : ℝ)) := by norm_num
    set a := Real.sqrt (((10 : ℝ) - 1) / (10 : ℝ))
    set b := Real.sqrt (((10 : ℝ) + 2) / (2 * (10 : ℝ)))
    have hC_pos : 0 < (a + b) ^ 2 := by
      have : 0 < b := Real.sqrt_pos.mpr (by norm_num)
      have : 0 ≤ a := Real.sqrt_nonneg _
      positivity
    have hab_sq : (a + b) ^ 2 = 3 / 2 + 2 * Real.sqrt (54 / 100) := by
      dsimp only [a, b]
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]
      ring_nf
    have hsqrt : Real.sqrt (54 / 100) ≤ 73485 / 100000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [le_div_iff₀ hC_pos]
    nlinarith

theorem ersd_le_L_end_allT_sq {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 10) :
    ((n : ℝ) + 2) / (2 * Real.pi) ≤ (L_end_allT n).toReal ^ 2 := by
  have hpi : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [div_le_iff₀ h2pi]
  interval_cases n <;> simp only [L_end_allT, QPair.toReal] <;> norm_num <;> nlinarith

/-! ## Section 4: All 11 Exact Rational All-`t` Certificates (`n = 8, 9, 10`) -/

/-- An `L̃`-strip `[La, Lb]` with a list of `t`-subinterval certificates covering `[1, Lb²]`. -/
structure StripAllT where
  La : QPair
  Lb : QPair
  certs : List CertAllT
  deriving DecidableEq, Repr

def strips_8 : List StripAllT := [
  ⟨⟨1, 1⟩, ⟨631, 500⟩, [
    ⟨⟨8, ⟨1, 1⟩, ⟨631, 500⟩, ⟨19857, 2500⟩, ⟨29, 25⟩, ⟨197, 125⟩, ⟨-1827, 2500⟩, ⟨579, 2500⟩, ⟨89, 625⟩, ⟨-85123, 160000⟩, ⟨-211, 5000⟩⟩, ⟨1, 1⟩, ⟨1593, 1000⟩, ⟨10545, 10000⟩, 82995460242⟩
  ]⟩
]

def strips_9 : List StripAllT := [
  ⟨⟨1, 1⟩, ⟨1162, 1000⟩, [
    ⟨⟨9, ⟨1, 1⟩, ⟨1162, 1000⟩, ⟨11581, 1000⟩, ⟨6359, 5000⟩, ⟨9037, 5000⟩, ⟨-4537, 5000⟩, ⟨263, 500⟩, ⟨837, 5000⟩, ⟨-74141, 135000⟩, ⟨-217, 5000⟩⟩, ⟨1, 1⟩, ⟨1351, 1000⟩, ⟨10563, 10000⟩, -76335426872⟩
  ]⟩,
  ⟨⟨1162, 1000⟩, ⟨827, 625⟩, [
    ⟨⟨9, ⟨1162, 1000⟩, ⟨827, 625⟩, ⟨3401, 500⟩, ⟨1171, 1000⟩, ⟨661, 500⟩, ⟨-79, 100⟩, ⟨129, 1000⟩, ⟨141, 1000⟩, ⟨-7541, 13500⟩, ⟨-17, 500⟩⟩, ⟨1, 1⟩, ⟨1751, 1000⟩, ⟨10563, 10000⟩, 97365015043⟩
  ]⟩
]

def strips_10 : List StripAllT := [
  ⟨⟨1, 1⟩, ⟨1191, 1000⟩, [
    ⟨⟨10, ⟨1, 1⟩, ⟨1191, 1000⟩, ⟨10163, 1000⟩, ⟨1013, 1000⟩, ⟨31, 20⟩, ⟨-883, 1000⟩, ⟨471, 1000⟩, ⟨171, 1000⟩, ⟨-223, 400⟩, ⟨-1, 20⟩⟩, ⟨1, 1⟩, ⟨1419, 1000⟩, ⟨10578, 10000⟩, -35962414731⟩
  ]⟩,
  ⟨⟨1191, 1000⟩, ⟨12865, 10000⟩, [
    ⟨⟨10, ⟨1191, 1000⟩, ⟨12865, 10000⟩, ⟨3979, 500⟩, ⟨267, 250⟩, ⟨649, 500⟩, ⟨-17, 20⟩, ⟨237, 1000⟩, ⟨151, 1000⟩, ⟨-1143, 2000⟩, ⟨-9, 250⟩⟩, ⟨1, 1⟩, ⟨1455, 1000⟩, ⟨10578, 10000⟩, 43007390278⟩,
    ⟨⟨10, ⟨1191, 1000⟩, ⟨12865, 10000⟩, ⟨56339, 5000⟩, ⟨21, 50⟩, ⟨5927, 5000⟩, ⟨-393, 625⟩, ⟨1229, 5000⟩, ⟨82, 625⟩, ⟨-5591, 10000⟩, ⟨-121, 2500⟩⟩, ⟨1455, 1000⟩, ⟨1656, 1000⟩, ⟨10578, 10000⟩, 18686295473⟩
  ]⟩,
  ⟨⟨12865, 10000⟩, ⟨13342, 10000⟩, [
    ⟨⟨10, ⟨12865, 10000⟩, ⟨13342, 10000⟩, ⟨7039, 1000⟩, ⟨61, 50⟩, ⟨1197, 1000⟩, ⟨-173, 200⟩, ⟨129, 1000⟩, ⟨29, 200⟩, ⟨-1153, 2000⟩, ⟨-31, 1000⟩⟩, ⟨1, 1⟩, ⟨1455, 1000⟩, ⟨10578, 10000⟩, 41738317330⟩,
    ⟨⟨10, ⟨12865, 10000⟩, ⟨13342, 10000⟩, ⟨48901, 5000⟩, ⟨1457, 2500⟩, ⟨673, 625⟩, ⟨-3077, 5000⟩, ⟨721, 5000⟩, ⟨321, 2500⟩, ⟨-5601, 10000⟩, ⟨-237, 5000⟩⟩, ⟨1455, 1000⟩, ⟨1781, 1000⟩, ⟨10578, 10000⟩, 49056038616⟩
  ]⟩,
  ⟨⟨13342, 10000⟩, ⟨691, 500⟩, [
    ⟨⟨10, ⟨13342, 10000⟩, ⟨691, 500⟩, ⟨4004, 625⟩, ⟨5839, 5000⟩, ⟨267, 250⟩, ⟨-496, 625⟩, ⟨189, 5000⟩, ⟨86, 625⟩, ⟨-5761, 10000⟩, ⟨-157, 5000⟩⟩, ⟨1, 1⟩, ⟨1228, 1000⟩, ⟨10578, 10000⟩, 71943180060⟩,
    ⟨⟨10, ⟨13342, 10000⟩, ⟨691, 500⟩, ⟨918, 125⟩, ⟨893, 1000⟩, ⟨507, 500⟩, ⟨-27, 40⟩, ⟨47, 1000⟩, ⟨131, 1000⟩, ⟨-1137, 2000⟩, ⟨-39, 1000⟩⟩, ⟨1228, 1000⟩, ⟨1455, 1000⟩, ⟨10578, 10000⟩, 82172076132⟩,
    ⟨⟨10, ⟨13342, 10000⟩, ⟨691, 500⟩, ⟨1057, 125⟩, ⟨1621, 2500⟩, ⟨609, 625⟩, ⟨-372, 625⟩, ⟨33, 625⟩, ⟨621, 5000⟩, ⟨-5617, 10000⟩, ⟨-229, 5000⟩⟩, ⟨1455, 1000⟩, ⟨1910, 1000⟩, ⟨10578, 10000⟩, 87994402765⟩
  ]⟩
]

def stripsForN : ℕ → List StripAllT
  | 8 => strips_8
  | 9 => strips_9
  | 10 => strips_10
  | _ => []

def StripAllT.allValid (st : StripAllT) : Bool :=
  st.certs.all checkCertAllT

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem strips_8_valid : strips_8.all StripAllT.allValid = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem strips_9_valid : strips_9.all StripAllT.allValid = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem strips_10_valid : strips_10.all StripAllT.allValid = true := by decide

theorem all_strips_8_10_valid : ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    (stripsForN n).all StripAllT.allValid = true := by
  intro n hn1 hn2
  interval_cases n
  · exact strips_8_valid
  · exact strips_9_valid
  · exact strips_10_valid

/-! ### Covering Checkers (`coversTInterval`, `coversStrips`) -/

/-- Pure-`ℤ` check that `cs` covers `t ∈ [ta, tb]` while every cert matches `(n, La, Lb, Rd2_n n)`. -/
def coversTInterval (n : ℕ) (La Lb ta tb : QPair) : List CertAllT → Bool
  | [] => false
  | [cert] =>
    decide (cert.c.n = n) && decide (cert.Rd2 = Rd2_n n) &&
    decide (0 < La.den) && decide (0 < Lb.den) &&
    decide (0 < cert.c.La.den) && decide (0 < cert.c.Lb.den) &&
    QPair.le cert.c.La La && QPair.le Lb cert.c.Lb &&
    decide (0 < ta.den) && decide (0 < tb.den) &&
    decide (0 < cert.ta.den) && decide (0 < cert.tb.den) &&
    QPair.le cert.ta ta && QPair.le tb cert.tb
  | cert :: rest =>
    decide (cert.c.n = n) && decide (cert.Rd2 = Rd2_n n) &&
    decide (0 < La.den) && decide (0 < Lb.den) &&
    decide (0 < cert.c.La.den) && decide (0 < cert.c.Lb.den) &&
    QPair.le cert.c.La La && QPair.le Lb cert.c.Lb &&
    decide (0 < ta.den) && decide (0 < cert.ta.den) && decide (0 < cert.tb.den) &&
    QPair.le cert.ta ta && coversTInterval n La Lb cert.tb tb rest

lemma coversTInterval_sound {n : ℕ} {La Lb ta tb : QPair} {cs : List CertAllT}
    (hcov : coversTInterval n La Lb ta tb cs = true)
    (hval : cs.all checkCertAllT = true)
    {t L : ℝ} (hLa : La.toReal ≤ L) (hLb : L ≤ Lb.toReal)
    (hta : ta.toReal ≤ t) (htb : t ≤ tb.toReal) :
    ∃ cert ∈ cs, cert.c.n = n ∧ cert.Rd2 = Rd2_n n ∧ checkCertAllT cert = true ∧
      cert.ta.toReal ≤ t ∧ t ≤ cert.tb.toReal ∧
      cert.c.La.toReal ≤ L ∧ L ≤ cert.c.Lb.toReal := by
  induction cs generalizing ta with
  | nil => simp [coversTInterval] at hcov
  | cons cert rest ih =>
    cases rest with
    | nil =>
      simp only [coversTInterval, Bool.and_eq_true, decide_eq_true_eq] at hcov
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcn, hRd⟩, hdLa⟩, hdLb⟩, hdcLa⟩, hdcLb⟩, hLa_le⟩, hLb_le⟩,
        hdta⟩, hdtb⟩, hdcta⟩, hdctb⟩, hta_le⟩, htb_le⟩ := hcov
      exact ⟨cert, List.mem_cons_self, hcn, hRd, hval,
        le_trans (QPair.le_sound hdcta hdta hta_le) hta,
        le_trans htb (QPair.le_sound hdtb hdctb htb_le),
        le_trans (QPair.le_sound hdcLa hdLa hLa_le) hLa,
        le_trans hLb (QPair.le_sound hdLb hdcLb hLb_le)⟩
    | cons c2 rest2 =>
      simp only [coversTInterval, Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hval' : checkCertAllT cert = true ∧ (c2 :: rest2).all checkCertAllT = true := by
        simpa [List.all_cons, Bool.and_eq_true] using hval
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcn, hRd⟩, hdLa⟩, hdLb⟩, hdcLa⟩, hdcLb⟩, hLa_le⟩, hLb_le⟩,
        hdta⟩, hdcta⟩, hdctb⟩, hta_le⟩, hrest⟩ := hcov
      rcases le_or_gt t cert.tb.toReal with htb_c | htb_c
      · exact ⟨cert, List.mem_cons_self, hcn, hRd, hval'.1,
          le_trans (QPair.le_sound hdcta hdta hta_le) hta, htb_c,
          le_trans (QPair.le_sound hdcLa hdLa hLa_le) hLa,
          le_trans hLb (QPair.le_sound hdLb hdcLb hLb_le)⟩
      · obtain ⟨cert', hc', h1, h2, h3, h4, h5, h6, h7⟩ := ih hrest hval'.2 (le_of_lt htb_c)
        exact ⟨cert', List.mem_cons_of_mem cert hc', h1, h2, h3, h4, h5, h6, h7⟩

/-- Pure-`ℤ` check that a list of strips covers `L ∈ [a, b]` and on each strip `[st.La, st.Lb]`
its certificates cover `t ∈ [1, st.Lb²]`. -/
def coversStrips (n : ℕ) (a b : QPair) : List StripAllT → Bool
  | [] => false
  | [st] =>
    decide (0 < a.den) && decide (0 < b.den) &&
    decide (0 < st.La.den) && decide (0 < st.Lb.den) &&
    QPair.le st.La a && QPair.le b st.Lb &&
    coversTInterval n st.La st.Lb ⟨1, 1⟩ ⟨st.Lb.num * st.Lb.num, st.Lb.den * st.Lb.den⟩ st.certs
  | st :: rest =>
    decide (0 < a.den) && decide (0 < st.La.den) && decide (0 < st.Lb.den) &&
    QPair.le st.La a &&
    coversTInterval n st.La st.Lb ⟨1, 1⟩ ⟨st.Lb.num * st.Lb.num, st.Lb.den * st.Lb.den⟩ st.certs &&
    coversStrips n st.Lb b rest

lemma coversStrips_sound {n : ℕ} {a b : QPair} {sts : List StripAllT}
    (hcov : coversStrips n a b sts = true)
    (hval : sts.all StripAllT.allValid = true)
    {t L : ℝ} (hL_nonneg : 0 ≤ L) (ha : a.toReal ≤ L) (hb : L ≤ b.toReal)
    (ht1 : 1 ≤ t) (htL : t ≤ L ^ 2) :
    ∃ cert : CertAllT, cert.c.n = n ∧ cert.Rd2 = Rd2_n n ∧ checkCertAllT cert = true ∧
      cert.ta.toReal ≤ t ∧ t ≤ cert.tb.toReal ∧
      cert.c.La.toReal ≤ L ∧ L ≤ cert.c.Lb.toReal := by
  induction sts generalizing a with
  | nil => simp [coversStrips] at hcov
  | cons st rest ih =>
    cases rest with
    | nil =>
      simp only [coversStrips, Bool.and_eq_true, decide_eq_true_eq] at hcov
      simp only [List.all_cons, List.all_nil, Bool.and_true, StripAllT.allValid] at hval
      obtain ⟨⟨⟨⟨⟨⟨hda, hdb⟩, hdLa⟩, hdLb⟩, hLa_a⟩, hb_Lb⟩, htcov⟩ := hcov
      have hLaL : st.La.toReal ≤ L := le_trans (QPair.le_sound hdLa hda hLa_a) ha
      have hLLb : L ≤ st.Lb.toReal := le_trans hb (QPair.le_sound hdb hdLb hb_Lb)
      have htb : t ≤ (QPair.mk (st.Lb.num * st.Lb.num) (st.Lb.den * st.Lb.den)).toReal := by
        have hsq : L ^ 2 ≤ st.Lb.toReal ^ 2 := pow_le_pow_left₀ hL_nonneg hLLb 2
        have heq : (QPair.mk (st.Lb.num * st.Lb.num) (st.Lb.den * st.Lb.den)).toReal =
            st.Lb.toReal ^ 2 := by
          simp only [QPair.toReal]; push_cast; ring
        linarith
      obtain ⟨cert, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
        coversTInterval_sound htcov hval hLaL hLLb (by simpa [QPair.toReal] using ht1) htb
      exact ⟨cert, h1, h2, h3, h4, h5, h6, h7⟩
    | cons st2 rest2 =>
      simp only [coversStrips, Bool.and_eq_true, decide_eq_true_eq] at hcov
      have hval' : st.certs.all checkCertAllT = true ∧
          (st2 :: rest2).all StripAllT.allValid = true := by
        simpa [List.all_cons, StripAllT.allValid, Bool.and_eq_true] using hval
      obtain ⟨⟨⟨⟨⟨hda, hdLa⟩, hdLb⟩, hLa_a⟩, htcov⟩, hrest⟩ := hcov
      rcases le_or_gt L st.Lb.toReal with hLLb | hLLb
      · have hLaL : st.La.toReal ≤ L := le_trans (QPair.le_sound hdLa hda hLa_a) ha
        have htb : t ≤ (QPair.mk (st.Lb.num * st.Lb.num) (st.Lb.den * st.Lb.den)).toReal := by
          have hsq : L ^ 2 ≤ st.Lb.toReal ^ 2 := pow_le_pow_left₀ hL_nonneg hLLb 2
          have heq : (QPair.mk (st.Lb.num * st.Lb.num) (st.Lb.den * st.Lb.den)).toReal =
              st.Lb.toReal ^ 2 := by
            simp only [QPair.toReal]; push_cast; ring
          linarith
        obtain ⟨cert, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
          coversTInterval_sound htcov hval'.1 hLaL hLLb (by simpa [QPair.toReal] using ht1) htb
        exact ⟨cert, h1, h2, h3, h4, h5, h6, h7⟩
      · exact ih hrest hval'.2 (le_of_lt hLLb)

theorem all_strips_8_10_cover : ∀ n : ℕ, 8 ≤ n → n ≤ 10 →
    coversStrips n ⟨1, 1⟩ (L_end_allT n) (stripsForN n) = true := by
  intro n hn1 hn2
  interval_cases n <;> decide

/-! ## Section 5: Unified Theorem `no_interior_global_max_all_t_8_to_10` -/

/-- **Unified All-`t` Theorem (`no_interior_global_max_all_t_8_to_10`)**:
For every dimension `n ∈ {8, 9, 10}`, every `t ≥ 1`, and every rescaled shortest vector
length `L = √t · L₀` satisfying `1 ≤ L`, `t ≤ L²`, and the ERSD bound `L² ≤ (n + 2) / (2π)`,
there exists a kernel-verified all-`t` `(2, 1)` certificate covering `(t, L)`, ruling out any
strictly stable global maximizer with `H ≤ 0`, `E = 0`, `Θ ≥ (1 + 2 e^{-π t})^n`, primal support
`r̃ ≥ L` with a forced pair `(±L, 0)`, and dual support `(r̃*)² ≥ Rd2_n n` (from
`Rd2_n_le_dualPackingConst` and `universal_dual_shortest_vector_of_strictlyStable_max`). -/
theorem no_interior_global_max_all_t_8_to_10 {n : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 10)
    {t L : ℝ} (ht1 : 1 ≤ t) (hL1 : 1 ≤ L) (htL : t ≤ L ^ 2)
    (hL_ersd : L ^ 2 ≤ ((n : ℝ) + 2) / (2 * Real.pi))
    {Θ KH_sum KE_sum : ℝ}
    {P_basis_sum Phat_basis_sum : Fin 3 → Fin 2 → ℝ}
    (hPoisson : ∀ a : Fin 3, ∀ b : Fin 2,
      1 + P_basis_sum a b = t ^ (-(n : ℝ) / 2) * basisSign a b * (1 + Phat_basis_sum a b))
    (hKH : KH_sum ≤ 0)
    (hKE : KE_sum = 0)
    (hΘ : (1 + 2 * Real.exp (-Real.pi * t)) ^ n ≤ Θ)
    (hPrimal : ∀ cert : CertAllT, cert.c.n = n → checkCertAllT cert = true →
      cert.ta.toReal ≤ t → t ≤ cert.tb.toReal →
      cert.c.La.toReal ≤ L → L ≤ cert.c.Lb.toReal →
      2 * cert.c.Qp (L ^ 2) 0 * Real.exp (-Real.pi * L ^ 2) ≤
        KH_sum + cert.c.mu.toReal * KE_sum +
          (∑ a : Fin 3, ∑ b : Fin 2, (cert.c.coeff a b).toReal * P_basis_sum a b) -
          cert.c.gamma.toReal * (Θ - 1))
    (hDual : ∀ cert : CertAllT, cert.c.n = n → cert.Rd2 = Rd2_n n → checkCertAllT cert = true →
      cert.ta.toReal ≤ t → t ≤ cert.tb.toReal →
      cert.c.La.toReal ≤ L → L ≤ cert.c.Lb.toReal →
      0 ≤ -(∑ a : Fin 3, ∑ b : Fin 2,
          basisSign a b * (cert.c.coeff a b).toReal * Phat_basis_sum a b)) :
    False := by
  have hcov := all_strips_8_10_cover n hn1 hn2
  have hval := all_strips_8_10_valid n hn1 hn2
  have hLend_pos : 0 < (L_end_allT n).toReal := by
    interval_cases n <;> norm_num [L_end_allT, QPair.toReal]
  have hLend : L ≤ (L_end_allT n).toReal := by
    have hsq : L ^ 2 ≤ (L_end_allT n).toReal ^ 2 :=
      le_trans hL_ersd (ersd_le_L_end_allT_sq hn1 hn2)
    nlinarith
  have h1 : (QPair.mk 1 1).toReal ≤ L := by simpa [QPair.toReal] using hL1
  obtain ⟨cert, hcn, hRd, hchk, hta, htb, hLa, hLb⟩ :=
    coversStrips_sound hcov hval (by linarith) h1 hLend ht1 htL
  have hPoisson' : ∀ a : Fin 3, ∀ b : Fin 2,
      1 + P_basis_sum a b = t ^ (-(cert.c.n : ℝ) / 2) * basisSign a b * (1 + Phat_basis_sum a b) := by
    rwa [hcn]
  have hΘ' : (1 + 2 * Real.exp (-Real.pi * t)) ^ cert.c.n ≤ Θ := by rwa [hcn]
  exact cert21_all_t_sound cert hchk hta htb hLa hLb hPoisson' hKH hKE hΘ'
    (hPrimal cert hcn hchk hta htb hLa hLb)
    (hDual cert hcn hRd hchk hta htb hLa hLb)

end StableTheta.AllTCert
