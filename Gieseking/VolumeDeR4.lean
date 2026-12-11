import Gieseking.TetraedroIdeal
import Gieseking.FimDeR4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

/-!
# O fim de R⁴: o volume do simplexo ideal regular de ℍ⁴ (laboratório, 10/12/2026)

Na A84, o laboratório identificou o fim da escada de R⁴ com o simplexo ideal regular de ℍ⁴, cujo volume é π·(4π − 10θ)/3,
com θ = arccos(1/3); a fórmula é clássica (Haagerup e Munkholm, *Acta Math.* 147, 1981; também Ratcliffe, *Foundations of
Hyperbolic Manifolds*, 3ª ed., Exercício 11.4.3, segundo Kabluchko e Schange, arXiv:2508.20450). A A134 provou no Lean que
(4π − 10θ)/3 é transcendental, mas a fórmula do volume ficou fora (vinha de Gauss–Bonnet). Aqui ela entra, por integração
direta, sem Gauss–Bonnet. A rota (a cunha entre duas arestas opostas e o
truque do τ) é de um agente do laboratório (Claude); a formalização, do agente principal.

**O modelo** (como na 9b, por definição): o semiespaço ℍ⁴ = {(x, t) : x ∈ ℝ³, t > 0}, com o volume dx·dt/t⁴; o
simplexo ideal regular com um vértice em ∞ e os outros quatro na esfera unitária é o prisma acima da semiesfera unitária
sobre o tetraedro regular inscrito. O Mathlib não tem o espaço hiperbólico de dimensão 4 com a sua métrica; que essa
região seja o simplexo ideal regular (e que dx·dt/t⁴ seja o volume da métrica) é geometria hiperbólica, fora do Lean.

**O tetraedro como cunha**: com Z no eixo que liga os meios de duas arestas opostas, P e Q nas direções dessas arestas e
m = 1/√3, o tetraedro é {|P| ≤ (m + Z)/√2, |Q| ≤ (m − Z)/√2}: cada fatia em Z é um retângulo (`base_e_tetraedro`; os
vértices na esfera e as seis arestas iguais, `vertices_regulares`).

**As camadas**:
1. na altura, ∫ dt/t⁴ = 1/(3a³) (`cauda4`, `fatia_t`);
2. em Q, a primitiva Q/(3A√(A − Q²)) (`camada_Q`);
3. em P, uma primitiva em arctan, e a fatia F(Z) = (4/(3√(1 − Z²)))·arctan((√2/4)·√(m² − Z²)/√(1 − Z²)) (`fatia_P`);
4. o truque do τ: arctan(κw) = ∫₀^κ w/(1 + τ²w²) dτ (`tau_rep`, `Fz_tau`), e a troca de ordem de Tonelli
   (`lintegral_lintegral_swap`, dentro do teorema);
5. em Z, com τ fixo, uma primitiva em arcsin (`camada_Z`);
6. em τ, a primitiva arctan τ − arctan(√2τ/√(3 + τ²)) (`camada_tau`);
7. os ângulos: arctan(√2/4) = π/2 − θ e 2·arctan(√2/5) = 3θ − π (`angulo_um`, `angulo_dois`).

**Os resultados**: `volume_do_fim_de_R4`, o volume é π·(4π − 10·arccos(1/3))/3; `volume_em_arctan`, o mesmo número é
(4π/3)·arctan(√2/22); `volume_sobre_pi_transcendente`, e o volume dividido por π é transcendental (com a A134); e
`volume_fechado`, as duas arestas Z = ±m, tiradas da base para evitar os vértices, não mudam nada; e
`volume_sobre_o_tetraedro`, o mesmo volume para o prisma sobre a envoltória convexa dos quatro vértices. Em ℍ⁴, com os
cinco vértices ideais, não aparece Clausen: tudo sai em arctan e arcsin. Isso não vale para toda dimensão par: em ℍ⁶ o
volume do simplexo ideal regular já pede polilogaritmos (Kellerhals, 1991 e 1995, segundo Kabluchko e Schange).
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace VolumeDeR4

/-! ## As constantes -/

/-- m = 1/√3: a distância do centro ao meio de cada aresta do tetraedro regular inscrito na esfera unitária. -/
noncomputable def m : ℝ := √3 / 3

lemma m_pos : 0 < m := by unfold m; positivity
lemma m_sq : m ^ 2 = 1 / 3 := by
  unfold m; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma sqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)

/-! ## A camada Q: ∫ dQ/(3(a − Q²)^(3/2)) de −Y a Y -/

lemma deriv_Q (a Q : ℝ) (ha : 0 < a) (hQ : 0 < a - Q ^ 2) :
    HasDerivAt (fun Q => Q / (3 * a * √(a - Q ^ 2))) (1 / (3 * ((a - Q ^ 2) * √(a - Q ^ 2)))) Q := by
  have hv : HasDerivAt (fun Q => √(a - Q ^ 2)) ((-(2 * Q)) / (2 * √(a - Q ^ 2))) Q := by
    have := ((hasDerivAt_pow 2 Q).const_sub a).sqrt hQ.ne'
    simpa using this
  have hv0 : 0 < √(a - Q ^ 2) := Real.sqrt_pos.mpr hQ
  have hv2 : √(a - Q ^ 2) ^ 2 = a - Q ^ 2 := Real.sq_sqrt hQ.le
  have h := (hasDerivAt_id' Q).div ((hv.const_mul (3 * a))) (by positivity)
  convert h using 1
  field_simp
  rw [hv2]
  ring

/-- **A camada Q.** -/
lemma camada_Q (a Y : ℝ) (hY : 0 ≤ Y) (ha : Y ^ 2 < a) :
    ∫ Q in (-Y)..Y, 1 / (3 * ((a - Q ^ 2) * √(a - Q ^ 2))) = 2 * Y / (3 * (a * √(a - Y ^ 2))) := by
  have ha0 : 0 < a := by nlinarith
  have hpos : ∀ Q ∈ uIcc (-Y) Y, 0 < a - Q ^ 2 := by
    intro Q hQ
    rw [uIcc_of_le (by linarith)] at hQ
    have : Q ^ 2 ≤ Y ^ 2 := by nlinarith [hQ.1, hQ.2]
    linarith
  have hcont : ContinuousOn (fun Q => 1 / (3 * ((a - Q ^ 2) * √(a - Q ^ 2)))) (uIcc (-Y) Y) := by
    have hc : Continuous (fun Q : ℝ => 3 * ((a - Q ^ 2) * √(a - Q ^ 2))) := by fun_prop
    refine ContinuousOn.div continuousOn_const hc.continuousOn fun Q hQ => ?_
    have h1 := hpos Q hQ
    have h2 : 0 < √(a - Q ^ 2) := Real.sqrt_pos.mpr h1
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) (mul_pos h1 h2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun Q hQ => deriv_Q a Q ha0 (hpos Q hQ))
    hcont.intervalIntegrable]
  simp only [neg_sq]
  have : 0 < √(a - Y ^ 2) := Real.sqrt_pos.mpr (by linarith)
  field_simp
  ring

/-! ## A camada P: ∫ 2Y dP/(3(c² − P²)·√(c² − Y² − P²)) de −X a X, com primitiva em arctan -/

lemma deriv_P (c2 Yv P : ℝ) (hc : 0 < c2) (hD : 0 < c2 - Yv ^ 2 - P ^ 2) :
    HasDerivAt (fun P => 2 / (3 * √c2) * Real.arctan (Yv * P / (√c2 * √(c2 - Yv ^ 2 - P ^ 2))))
      (2 * Yv / (3 * ((c2 - P ^ 2) * √(c2 - Yv ^ 2 - P ^ 2)))) P := by
  have hC0 : 0 < √c2 := Real.sqrt_pos.mpr hc
  have hC2 : √c2 ^ 2 = c2 := Real.sq_sqrt hc.le
  have hu0 : 0 < √(c2 - Yv ^ 2 - P ^ 2) := Real.sqrt_pos.mpr hD
  have hu2 : √(c2 - Yv ^ 2 - P ^ 2) ^ 2 = c2 - Yv ^ 2 - P ^ 2 := Real.sq_sqrt hD.le
  have hu : HasDerivAt (fun P => √(c2 - Yv ^ 2 - P ^ 2)) ((-(2 * P)) / (2 * √(c2 - Yv ^ 2 - P ^ 2))) P := by
    have := ((hasDerivAt_pow 2 P).const_sub (c2 - Yv ^ 2)).sqrt hD.ne'
    simpa using this
  have hw := ((hasDerivAt_id' P).const_mul Yv).div (hu.const_mul (√c2)) (by positivity)
  have h := (hw.arctan).const_mul (2 / (3 * √c2))
  simp only [Pi.div_apply] at h
  convert h using 1
  have hcP : 0 < c2 - P ^ 2 := by nlinarith [sq_nonneg Yv]
  field_simp
  rw [hu2, hC2]
  ring

/-- **A camada P.** -/
lemma camada_P (c2 Yv X : ℝ) (hc : 0 < c2) (hX : 0 ≤ X) (hD : X ^ 2 < c2 - Yv ^ 2) :
    ∫ P in (-X)..X, 2 * Yv / (3 * ((c2 - P ^ 2) * √(c2 - Yv ^ 2 - P ^ 2))) =
      4 / (3 * √c2) * Real.arctan (Yv * X / (√c2 * √(c2 - Yv ^ 2 - X ^ 2))) := by
  have hpos : ∀ P ∈ uIcc (-X) X, 0 < c2 - Yv ^ 2 - P ^ 2 := by
    intro P hP
    rw [uIcc_of_le (by linarith)] at hP
    have : P ^ 2 ≤ X ^ 2 := by nlinarith [hP.1, hP.2]
    linarith
  have hcont : ContinuousOn (fun P => 2 * Yv / (3 * ((c2 - P ^ 2) * √(c2 - Yv ^ 2 - P ^ 2)))) (uIcc (-X) X) := by
    have hc' : Continuous (fun P : ℝ => 3 * ((c2 - P ^ 2) * √(c2 - Yv ^ 2 - P ^ 2))) := by fun_prop
    refine ContinuousOn.div continuousOn_const hc'.continuousOn fun P hP => ?_
    have h1 := hpos P hP
    have h2 : 0 < √(c2 - Yv ^ 2 - P ^ 2) := Real.sqrt_pos.mpr h1
    have h3 : 0 < c2 - P ^ 2 := by nlinarith [sq_nonneg Yv]
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) (mul_pos h3 h2)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun P hP => deriv_P c2 Yv P hc (hpos P hP))
    hcont.intervalIntegrable]
  simp only [neg_sq, mul_neg, neg_div, Real.arctan_neg]
  ring

/-! ## O truque do τ: arctan(κ·w) = ∫₀^κ w/(1 + τ²w²) dτ -/

lemma tau_rep (C s κ : ℝ) (hC : 0 < C) :
    ∫ τ in (0 : ℝ)..κ, 4 / 3 * s / (C ^ 2 + τ ^ 2 * s ^ 2) = 4 / (3 * C) * Real.arctan (κ * s / C) := by
  have hden : ∀ τ : ℝ, 0 < C ^ 2 + τ ^ 2 * s ^ 2 := fun τ => by positivity
  have hd : ∀ τ ∈ uIcc (0 : ℝ) κ, HasDerivAt (fun τ => 4 / (3 * C) * Real.arctan (τ * s / C))
      (4 / 3 * s / (C ^ 2 + τ ^ 2 * s ^ 2)) τ := by
    intro τ _
    have h := ((((hasDerivAt_id' τ).mul_const s).div_const C).arctan).const_mul (4 / (3 * C))
    convert h using 1
    have := hden τ
    field_simp
  have hc' : Continuous fun τ : ℝ => C ^ 2 + τ ^ 2 * s ^ 2 := by fun_prop
  have hcont : Continuous fun τ : ℝ => 4 / 3 * s / (C ^ 2 + τ ^ 2 * s ^ 2) :=
    continuous_const.div hc' fun τ => (hden τ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  simp

/-! ## A camada Z, com τ fixo: primitiva em arcsin -/

/-- A primitiva: G(Z) = (1/B)·[arcsin(Z/m) − k·arcsin(√2·Z/√(A − B·Z²))]. -/
noncomputable def Gz (τ Z : ℝ) : ℝ :=
  1 / (1 + τ ^ 2) * (Real.arcsin (Z / m) -
    √2 / √(3 + τ ^ 2) * Real.arcsin (√2 * Z / √((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2)))

lemma r2_pos (τ Z : ℝ) (hZ : Z ^ 2 ≤ m ^ 2) : 0 < (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 := by
  have hm := m_sq
  nlinarith [sq_nonneg τ, mul_le_mul_of_nonneg_left hZ (sq_nonneg τ)]

lemma deriv_Gz (τ Z : ℝ) (hZ : Z ∈ Ioo (-m) m) :
    HasDerivAt (Gz τ) (√(m ^ 2 - Z ^ 2) / ((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2)) Z := by
  have hm0 := m_pos
  have hm2 := m_sq
  obtain ⟨h1, h2⟩ := hZ
  have hZ2 : Z ^ 2 < m ^ 2 := by nlinarith
  set A := 1 + τ ^ 2 * m ^ 2 with hA
  set B := 1 + τ ^ 2 with hB
  have hB0 : 0 < B := by positivity
  have hr2 : 0 < A - B * Z ^ 2 := r2_pos τ Z hZ2.le
  set r := √(A - B * Z ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hr2
  have hrr : r ^ 2 = A - B * Z ^ 2 := Real.sq_sqrt hr2.le
  set s := √(m ^ 2 - Z ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s ^ 2 = m ^ 2 - Z ^ 2 := Real.sq_sqrt (by linarith)
  set q := √(3 + τ ^ 2) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqq : q ^ 2 = 3 + τ ^ 2 := Real.sq_sqrt (by positivity)
  have h22 := sq2
  -- o primeiro arcsin
  have hw1 : (Z / m) ^ 2 < 1 := by rw [div_pow, div_lt_one (by positivity)]; exact hZ2
  have hd1 := (Real.hasDerivAt_arcsin (x := Z / m) (by nlinarith [sq_nonneg (Z / m + 1)])
    (by nlinarith [sq_nonneg (Z / m - 1)])).comp Z ((hasDerivAt_id' Z).div_const m)
  have hsq1 : √(1 - (Z / m) ^ 2) = s / m := by
    rw [show 1 - (Z / m) ^ 2 = (s / m) ^ 2 by rw [div_pow, div_pow, hss]; field_simp]
    exact Real.sqrt_sq (by positivity)
  -- o segundo arcsin
  have hrd : HasDerivAt (fun Z => √(A - B * Z ^ 2)) ((-(B * (2 * Z))) / (2 * r)) Z := by
    have := (((hasDerivAt_pow 2 Z).const_mul B).const_sub A).sqrt hr2.ne'
    simpa using this
  have hwd := ((hasDerivAt_id' Z).const_mul √2).div hrd hr0.ne'
  have hkey : r ^ 2 - 2 * Z ^ 2 = q ^ 2 * s ^ 2 := by
    rw [hrr, hqq, hss, hA, hB, hm2]; ring
  have hw2 : 1 - (√2 * Z / r) ^ 2 = (q * s / r) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, mul_pow, h22]
    field_simp
    linear_combination hkey
  have hw2' : (√2 * Z / r) ^ 2 < 1 := by
    have : 0 < (q * s / r) ^ 2 := by positivity
    linarith
  have hd2 := (Real.hasDerivAt_arcsin (x := √2 * Z / r) (by nlinarith [sq_nonneg (√2 * Z / r + 1)])
    (by nlinarith [sq_nonneg (√2 * Z / r - 1)])).comp Z hwd
  have hsq2 : √(1 - (√2 * Z / r) ^ 2) = q * s / r := by
    rw [hw2]; exact Real.sqrt_sq (by positivity)
  have hG := ((hd1.sub (hd2.const_mul (√2 / q))).const_mul (1 / B))
  simp only [Pi.sub_apply, Function.comp_apply, Pi.div_apply] at hG
  unfold Gz
  rw [← hA, ← hB, ← hq]
  convert hG using 1
  rw [hsq1, hsq2]
  have hAq : A = q ^ 2 / 3 := by rw [hqq, hA, hm2]; ring
  have e2 : (√2 * 1 * r - √2 * Z * (-(B * (2 * Z)) / (2 * r))) / r ^ 2 = √2 * A / r ^ 3 := by
    field_simp
    rw [show A = r ^ 2 + B * Z ^ 2 by linarith [hrr]]
    ring
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e3 : √2 / q * (1 / (q * s / r) * (√2 * A / r ^ 3)) = 2 / 3 / (s * r ^ 2) := by
    rw [hAq]
    field_simp
    linear_combination hsq
  have hrB : r ^ 2 - 2 / 3 = B * s ^ 2 := by rw [hrr, hss, hB, hA, hm2]; ring
  rw [e2, e3, ← hrr]
  field_simp
  linear_combination (-3 : ℝ) * hrB

lemma raiz_canto (τ : ℝ) : √((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * m ^ 2) = √2 * m := by
  rw [show (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * m ^ 2 = (√2 * m) ^ 2 by rw [mul_pow, sq2, m_sq]; ring]
  exact Real.sqrt_sq (by have := m_pos; positivity)

/-- **A camada Z**: ∫ √(m² − Z²)/(A − B·Z²) dZ de −m a m = (π/B)·(1 − √2/√(3 + τ²)). -/
lemma camada_Z (τ : ℝ) :
    ∫ Z in (-m)..m, √(m ^ 2 - Z ^ 2) / ((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2) =
      π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2)) := by
  have hm0 := m_pos
  have hden : ∀ Z ∈ Icc (-m) m, 0 < (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 := fun Z hZ =>
    r2_pos τ Z (by nlinarith [hZ.1, hZ.2])
  have hcG : ContinuousOn (Gz τ) (Icc (-m) m) := by
    unfold Gz
    have hr : ContinuousOn (fun Z => √2 * Z / √((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2)) (Icc (-m) m) := by
      have h1 : Continuous fun Z : ℝ => √2 * Z := by fun_prop
      have h2 : Continuous fun Z : ℝ => √((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2) := by fun_prop
      exact h1.continuousOn.div h2.continuousOn fun Z hZ => (Real.sqrt_pos.mpr (hden Z hZ)).ne'
    have h3 : Continuous fun Z : ℝ => Z / m := by fun_prop
    exact continuousOn_const.mul ((Real.continuous_arcsin.comp h3).continuousOn.sub
      (continuousOn_const.mul (Real.continuous_arcsin.comp_continuousOn hr)))
  have hcf : ContinuousOn (fun Z => √(m ^ 2 - Z ^ 2) / ((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2)) (uIcc (-m) m) := by
    rw [uIcc_of_le (by linarith)]
    have h1 : Continuous fun Z : ℝ => √(m ^ 2 - Z ^ 2) := by fun_prop
    have h2 : Continuous fun Z : ℝ => (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 := by fun_prop
    exact h1.continuousOn.div h2.continuousOn fun Z hZ => (hden Z hZ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcG (fun Z hZ => deriv_Gz τ Z hZ)
    hcf.intervalIntegrable]
  unfold Gz
  rw [show (-m) ^ 2 = m ^ 2 by ring, raiz_canto]
  have hm' : m ≠ 0 := hm0.ne'
  have h2 : √2 ≠ 0 := sqrt2_pos.ne'
  rw [div_self hm', show √2 * m / (√2 * m) = 1 by field_simp, show -m / m = -1 by field_simp,
    show √2 * -m / (√2 * m) = -1 by field_simp, Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-! ## A camada τ -/

lemma deriv_H (τ : ℝ) :
    HasDerivAt (fun τ => π * (Real.arctan τ - Real.arctan (√2 * τ / √(3 + τ ^ 2))))
      (π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2))) τ := by
  have hq0 : 0 < 3 + τ ^ 2 := by positivity
  have hq : HasDerivAt (fun τ => √(3 + τ ^ 2)) ((2 * τ) / (2 * √(3 + τ ^ 2))) τ := by
    have := ((hasDerivAt_pow 2 τ).const_add 3).sqrt hq0.ne'
    simpa using this
  have hs0 : 0 < √(3 + τ ^ 2) := Real.sqrt_pos.mpr hq0
  have hss : √(3 + τ ^ 2) ^ 2 = 3 + τ ^ 2 := Real.sq_sqrt hq0.le
  have hw := ((hasDerivAt_id' τ).const_mul √2).div hq hs0.ne'
  have h := ((Real.hasDerivAt_arctan τ).sub hw.arctan).const_mul π
  simp only [Pi.div_apply] at h
  convert h using 1
  have h1 : (1 : ℝ) + τ ^ 2 ≠ 0 := by positivity
  have e1 : (√2 * 1 * √(3 + τ ^ 2) - √2 * τ * (2 * τ / (2 * √(3 + τ ^ 2)))) / √(3 + τ ^ 2) ^ 2 =
      3 * √2 / (√(3 + τ ^ 2) * (3 + τ ^ 2)) := by
    rw [hss]
    field_simp
    rw [hss]
    ring
  have e2 : 1 / (1 + (√2 * τ / √(3 + τ ^ 2)) ^ 2) = (3 + τ ^ 2) / (3 * (1 + τ ^ 2)) := by
    rw [div_pow, mul_pow, sq2, hss]
    field_simp
    ring
  rw [e1, e2]
  field_simp

/-- **A camada τ.** -/
lemma camada_tau (κ : ℝ) :
    ∫ τ in (0 : ℝ)..κ, π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2)) =
      π * (Real.arctan κ - Real.arctan (√2 * κ / √(3 + κ ^ 2))) := by
  have hc : Continuous fun τ : ℝ => π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2)) := by
    have h1 : Continuous fun τ : ℝ => 1 + τ ^ 2 := by fun_prop
    have h2 : Continuous fun τ : ℝ => √(3 + τ ^ 2) := by fun_prop
    exact (continuous_const.div h1 fun τ => by positivity).mul
      (continuous_const.sub (continuous_const.div h2 fun τ => (Real.sqrt_pos.mpr (by positivity)).ne'))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => deriv_H τ) (hc.intervalIntegrable _ _)]
  simp

/-- Em κ = √2/4, o segundo arctan é o de √2/5. -/
lemma ponta_kappa : √2 * (√2 / 4) / √(3 + (√2 / 4) ^ 2) = √2 / 5 := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : √(3 + (√2 / 4) ^ 2) = 5 * √2 / 4 := by
    rw [show (3 : ℝ) + (√2 / 4) ^ 2 = (5 * √2 / 4) ^ 2 by rw [div_pow, div_pow, mul_pow, sq2]; norm_num]
    exact Real.sqrt_sq (by have := sqrt2_pos; positivity)
  rw [e]
  have := sqrt2_pos
  field_simp

/-! ## Os ângulos -/

/-- arctan(√2/4) = π/2 − arccos(1/3). -/
lemma angulo_um : Real.arctan (√2 / 4) = π / 2 - Real.arccos (1 / 3) := by
  rw [Real.arctan_eq_arcsin, ← Real.arcsin_eq_pi_div_two_sub_arccos]
  congr 1
  have e : √(1 + (√2 / 4) ^ 2) = 3 * √2 / 4 := by
    rw [show (1 : ℝ) + (√2 / 4) ^ 2 = (3 * √2 / 4) ^ 2 by rw [div_pow, div_pow, mul_pow, sq2]; norm_num]
    exact Real.sqrt_sq (by have := sqrt2_pos; positivity)
  rw [e]
  have := sqrt2_pos
  field_simp

/-- 2·arctan(√2/5) = 3·arccos(1/3) − π (os dois têm cosseno 23/27 e ficam em [0, π]). -/
lemma angulo_dois : 2 * Real.arctan (√2 / 5) = 3 * Real.arccos (1 / 3) - π := by
  have hpi := Real.pi_pos
  have ht : 0 < Real.arctan (√2 / 5) := Real.arctan_pos.mpr (by have := sqrt2_pos; positivity)
  have ht2 := Real.arctan_lt_pi_div_two (√2 / 5)
  have hθ1 : π / 3 ≤ Real.arccos (1 / 3) := by
    have : Real.arccos (1 / 2) = π / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    rw [← this]; exact Real.arccos_le_arccos (by norm_num)
  have hθ2 : Real.arccos (1 / 3) ≤ 2 * π / 3 := by
    have : Real.arccos (-1 / 2) = 2 * π / 3 := by
      rw [show (-1 / 2 : ℝ) = Real.cos (2 * π / 3) by
        rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num,
        Real.arccos_cos (by positivity) (by linarith)]
    rw [← this]; exact Real.arccos_le_arccos (by norm_num)
  apply Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [Real.cos_two_mul, Real.cos_arctan, Real.cos_sub_pi, Real.cos_three_mul, Real.cos_arccos (by norm_num) (by norm_num)]
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity), div_pow, sq2]
  norm_num

/-! ## A altura: ∫ dt/t⁴ de a até ∞ = 1/(3a³) -/

lemma cauda4 (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ici a, ENNReal.ofReal (1 / t ^ 4) = ENNReal.ofReal (1 / (3 * a ^ 3)) := by
  have heq : EqOn (fun t : ℝ => 1 / t ^ 4) (fun t => t ^ (-4 : ℝ)) (Ioi a) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hint : IntegrableOn (fun t : ℝ => 1 / t ^ 4) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) ha).congr_fun heq.symm measurableSet_Ioi
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => 1 / t ^ 4 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => by
      have : 0 < t := ha.trans ht
      positivity)
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal hint hpos,
    setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  rw [show (-4 : ℝ) + 1 = -3 by norm_num, Real.rpow_neg ha.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have : a ^ 3 ≠ 0 := by positivity
  field_simp

/-! ## O simplexo e as fatias -/

/-- Os semilados do retângulo na altura Z: X(Z) = (m + Z)/√2 e Y(Z) = (m − Z)/√2. -/
noncomputable def X (Z : ℝ) : ℝ := (m + Z) * √2 / 2
noncomputable def Y (Z : ℝ) : ℝ := (m - Z) * √2 / 2

lemma XY_sq (Z : ℝ) : X Z ^ 2 + Y Z ^ 2 = m ^ 2 + Z ^ 2 := by
  unfold X Y; rw [div_pow, div_pow, mul_pow, mul_pow, sq2]; ring

lemma XY_mul (Z : ℝ) : Y Z * X Z = (m ^ 2 - Z ^ 2) / 2 := by
  unfold X Y
  have := sq2
  nlinarith [this]

lemma Y_nonneg (Z : ℝ) (hZ : |Z| < m) : 0 ≤ Y Z := by
  unfold Y; have := sqrt2_pos; have := (abs_lt.mp hZ).2; nlinarith

lemma X_nonneg (Z : ℝ) (hZ : |Z| < m) : 0 ≤ X Z := by
  unfold X; have := sqrt2_pos; have := (abs_lt.mp hZ).1; nlinarith

/-- A densidade do volume hiperbólico de ℍ⁴, 1/t⁴; o ponto é (Z, (P, (Q, t))), com t a altura. -/
noncomputable def dens (p : ℝ × ℝ × ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / p.2.2.2 ^ 4)

/-- O volume hiperbólico de um conjunto do semiespaço ℍ⁴. -/
noncomputable def volH (S : Set (ℝ × ℝ × ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ p in S, dens p

/-- **O simplexo ideal regular de ℍ⁴**, com um vértice em ∞ e os outros quatro nos vértices do tetraedro regular inscrito
na esfera unitária, (−m, 0, ±√2·m) e (m, ±√2·m, 0) nas coordenadas (Z, P, Q): o prisma acima da semiesfera unitária sobre
o tetraedro {|P| ≤ (m + Z)/√2, |Q| ≤ (m − Z)/√2} (sem as duas arestas Z = ±m, de medida nula). -/
def simplexo : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2.2 ∧ |p.1| < m ∧ |p.2.1| ≤ X p.1 ∧ |p.2.2.1| ≤ Y p.1 ∧
    1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2}

lemma msimplexo : MeasurableSet simplexo := by
  have h : simplexo = {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2} ∩ ({p | |p.1| < m} ∩ ({p | |p.2.1| ≤ X p.1} ∩
      ({p | |p.2.2.1| ≤ Y p.1} ∩ {p | 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2}))) :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  have cX : Continuous X := by unfold X; fun_prop
  have cY : Continuous Y := by unfold Y; fun_prop
  refine (measurableSet_lt measurable_const measurable_snd.snd.snd).inter
    ((measurableSet_lt (continuous_abs.comp continuous_fst).measurable measurable_const).inter
      ((measurableSet_le (continuous_abs.comp (continuous_fst.comp continuous_snd)).measurable
        (cX.comp continuous_fst).measurable).inter
      ((measurableSet_le (continuous_abs.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).measurable
        (cY.comp continuous_fst).measurable).inter
      (measurableSet_le measurable_const (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2).measurable))))

lemma mdens : Measurable dens := by
  unfold dens
  exact ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.snd.snd.pow_const 4))

/-- Dentro da base, 1 − Z² − P² − Q² ≥ 2(m² − Z²) > 0. -/
lemma dentro (Z P Q : ℝ) (hZ : |Z| < m) (hP : |P| ≤ X Z) (hQ : |Q| ≤ Y Z) : 0 < 1 - Z ^ 2 - P ^ 2 - Q ^ 2 := by
  have hm2 := m_sq
  have hP2 : P ^ 2 ≤ X Z ^ 2 := by rw [← sq_abs P]; exact pow_le_pow_left₀ (abs_nonneg P) hP 2
  have hQ2 : Q ^ 2 ≤ Y Z ^ 2 := by rw [← sq_abs Q]; exact pow_le_pow_left₀ (abs_nonneg Q) hQ 2
  have hZ2 : Z ^ 2 < m ^ 2 := by rw [← sq_abs Z]; exact pow_lt_pow_left₀ hZ (abs_nonneg Z) (by norm_num)
  have := XY_sq Z
  nlinarith

/-- A fatia vertical: ∫ dt/t⁴ = 1/(3(1 − |x|²)^(3/2)). -/
lemma fatia_t (Z P Q : ℝ) (hZ : |Z| < m) (hP : |P| ≤ X Z) (hQ : |Q| ≤ Y Z) :
    ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) =
      ENNReal.ofReal (1 / (3 * ((1 - Z ^ 2 - P ^ 2 - Q ^ 2) * √(1 - Z ^ 2 - P ^ 2 - Q ^ 2)))) := by
  have hs := dentro Z P Q hZ hP hQ
  set a := √(1 - Z ^ 2 - P ^ 2 - Q ^ 2) with hadef
  have ha0 : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = 1 - Z ^ 2 - P ^ 2 - Q ^ 2 := Real.sq_sqrt hs.le
  have e : (fun t => simplexo.indicator dens (Z, P, Q, t)) = (Ici a).indicator fun t => ENNReal.ofReal (1 / t ^ 4) := by
    funext t
    by_cases ht : a ≤ t
    · have ht0 : 0 < t := ha0.trans_le ht
      have hmem : (Z, P, Q, t) ∈ simplexo := ⟨ht0, hZ, hP, hQ, by nlinarith [mul_self_le_mul_self ha0.le ht]⟩
      rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr ht)]
      rfl
    · have hnot : (Z, P, Q, t) ∉ simplexo := by
        rintro ⟨ht0, -, -, -, hxyt⟩
        apply ht
        nlinarith
      rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa using ht)]
  rw [e, lintegral_indicator measurableSet_Ici, cauda4 a ha0, show a ^ 3 = a ^ 2 * a by ring, ha2]

lemma fatia_t_fora (Z P Q : ℝ) (h : ¬(|Z| < m ∧ |P| ≤ X Z ∧ |Q| ≤ Y Z)) :
    ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) = 0 := by
  have e : (fun t => simplexo.indicator dens (Z, P, Q, t)) = fun _ => 0 := by
    funext t
    exact indicator_of_notMem (fun (hm : (Z, P, Q, t) ∈ simplexo) => h ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1⟩) _
  rw [e, lintegral_zero]

/-- A fatia de largura Q (já integrada na altura). -/
lemma fatia_Q (Z P : ℝ) (hZ : |Z| < m) (hP : |P| ≤ X Z) :
    ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) =
      ENNReal.ofReal (2 * Y Z / (3 * ((1 - Z ^ 2 - P ^ 2) * √(1 - Z ^ 2 - Y Z ^ 2 - P ^ 2)))) := by
  have hY0 := Y_nonneg Z hZ
  have hpos : ∀ Q, |Q| ≤ Y Z → 0 < 1 - Z ^ 2 - P ^ 2 - Q ^ 2 := fun Q hQ => dentro Z P Q hZ hP hQ
  have hYa : Y Z ^ 2 < 1 - Z ^ 2 - P ^ 2 := by
    have := hpos (Y Z) (by rw [abs_of_nonneg hY0])
    linarith
  have e : (fun Q => ∫⁻ t, simplexo.indicator dens (Z, P, Q, t)) =
      (Icc (-Y Z) (Y Z)).indicator
        (fun Q => ENNReal.ofReal (1 / (3 * ((1 - Z ^ 2 - P ^ 2 - Q ^ 2) * √(1 - Z ^ 2 - P ^ 2 - Q ^ 2))))) := by
    funext Q
    by_cases hQ : Q ∈ Icc (-Y Z) (Y Z)
    · rw [indicator_of_mem hQ]
      exact fatia_t Z P Q hZ hP (abs_le.mpr hQ)
    · rw [indicator_of_notMem hQ]
      exact fatia_t_fora Z P Q (fun h => hQ (abs_le.mp h.2.2))
  have hcont : ContinuousOn (fun Q => 1 / (3 * ((1 - Z ^ 2 - P ^ 2 - Q ^ 2) * √(1 - Z ^ 2 - P ^ 2 - Q ^ 2))))
      (Icc (-Y Z) (Y Z)) := by
    have hc : Continuous (fun Q : ℝ => 3 * ((1 - Z ^ 2 - P ^ 2 - Q ^ 2) * √(1 - Z ^ 2 - P ^ 2 - Q ^ 2))) := by fun_prop
    refine ContinuousOn.div continuousOn_const hc.continuousOn fun Q hQ => ?_
    have h1 := hpos Q (abs_le.mpr hQ)
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) (mul_pos h1 (Real.sqrt_pos.mpr h1))).ne'
  rw [e, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun Q hQ => by
        have h1 := hpos Q (abs_le.mpr hQ)
        have h2 := Real.sqrt_pos.mpr h1
        positivity))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    camada_Q (1 - Z ^ 2 - P ^ 2) (Y Z) hY0 hYa, show 1 - Z ^ 2 - P ^ 2 - Y Z ^ 2 = 1 - Z ^ 2 - Y Z ^ 2 - P ^ 2 by ring]

lemma fatia_Q_fora (Z P : ℝ) (h : ¬(|Z| < m ∧ |P| ≤ X Z)) :
    ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) = 0 := by
  have h0 : ∀ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) = 0 := fun Q =>
    fatia_t_fora Z P Q (fun h' => h ⟨h'.1, h'.2.1⟩)
  simp only [h0, lintegral_zero]

/-- A fatia na altura Z: F(Z) = (4/(3√(1 − Z²)))·arctan((√2/4)·√(m² − Z²)/√(1 − Z²)). -/
noncomputable def Fz (Z : ℝ) : ℝ := 4 / (3 * √(1 - Z ^ 2)) * Real.arctan (√2 / 4 * √(m ^ 2 - Z ^ 2) / √(1 - Z ^ 2))

lemma fatia_P (Z : ℝ) (hZ : |Z| < m) :
    ∫⁻ P, ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) = ENNReal.ofReal (Fz Z) := by
  have hm2 := m_sq
  have hX0 := X_nonneg Z hZ
  have hZ2 : Z ^ 2 < m ^ 2 := by rw [← sq_abs Z]; exact pow_lt_pow_left₀ hZ (abs_nonneg Z) (by norm_num)
  have hD : 1 - Z ^ 2 - Y Z ^ 2 - X Z ^ 2 = 2 * (m ^ 2 - Z ^ 2) := by
    have := XY_sq Z; rw [show (1 : ℝ) = 3 * m ^ 2 by rw [hm2]; norm_num]; linarith
  have hDpos : ∀ P, |P| ≤ X Z → 0 < 1 - Z ^ 2 - Y Z ^ 2 - P ^ 2 := by
    intro P hP
    have : P ^ 2 ≤ X Z ^ 2 := by rw [← sq_abs P]; exact pow_le_pow_left₀ (abs_nonneg P) hP 2
    nlinarith
  have e : (fun P => ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t)) =
      (Icc (-X Z) (X Z)).indicator
        (fun P => ENNReal.ofReal (2 * Y Z / (3 * ((1 - Z ^ 2 - P ^ 2) * √(1 - Z ^ 2 - Y Z ^ 2 - P ^ 2))))) := by
    funext P
    by_cases hP : P ∈ Icc (-X Z) (X Z)
    · rw [indicator_of_mem hP]
      exact fatia_Q Z P hZ (abs_le.mpr hP)
    · rw [indicator_of_notMem hP]
      exact fatia_Q_fora Z P (fun h => hP (abs_le.mp h.2))
  have hcont : ContinuousOn (fun P => 2 * Y Z / (3 * ((1 - Z ^ 2 - P ^ 2) * √(1 - Z ^ 2 - Y Z ^ 2 - P ^ 2))))
      (Icc (-X Z) (X Z)) := by
    have hc : Continuous (fun P : ℝ => 3 * ((1 - Z ^ 2 - P ^ 2) * √(1 - Z ^ 2 - Y Z ^ 2 - P ^ 2))) := by fun_prop
    refine ContinuousOn.div continuousOn_const hc.continuousOn fun P hP => ?_
    have h1 := hDpos P (abs_le.mpr hP)
    have h3 : 0 < 1 - Z ^ 2 - P ^ 2 := by nlinarith [sq_nonneg (Y Z)]
    exact (mul_pos (by norm_num : (0 : ℝ) < 3) (mul_pos h3 (Real.sqrt_pos.mpr h1))).ne'
  have hY0 := Y_nonneg Z hZ
  rw [e, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun P hP => by
        have h1 := hDpos P (abs_le.mpr hP)
        have h3 : 0 < 1 - Z ^ 2 - P ^ 2 := by nlinarith [sq_nonneg (Y Z)]
        have h2 := Real.sqrt_pos.mpr h1
        positivity))]
  congr 1
  have hc2 : 0 < 1 - Z ^ 2 := by nlinarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    camada_P (1 - Z ^ 2) (Y Z) (X Z) hc2 hX0 (by linarith [hDpos (X Z) (by rw [abs_of_nonneg hX0])]), hD]
  unfold Fz
  congr 2
  have hs : 0 < m ^ 2 - Z ^ 2 := by linarith
  have hss := Real.sq_sqrt hs.le
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hC := Real.sqrt_pos.mpr hc2
  have hs0 := Real.sqrt_pos.mpr hs
  rw [XY_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination (-4 : ℝ) * hss - 2 * (√(m ^ 2 - Z ^ 2) ^ 2) * hsq

/-! ## A montagem: a troca de ordem em (Z, τ) e o valor -/

/-- g(Z, τ) = (4/3)·√(m² − Z²)/((1 + τ²m²) − (1 + τ²)·Z²). -/
noncomputable def gg (Z τ : ℝ) : ℝ := 4 / 3 * √(m ^ 2 - Z ^ 2) / ((1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2)

lemma den_pos (Z τ : ℝ) (hZ : Z ∈ Icc (-m) m) : 0 < (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 :=
  r2_pos τ Z (by nlinarith [hZ.1, hZ.2])

lemma gg_nonneg (Z τ : ℝ) (hZ : Z ∈ Icc (-m) m) : 0 ≤ gg Z τ := by
  unfold gg; have := den_pos Z τ hZ; positivity

lemma gg_cont_Z (τ : ℝ) : ContinuousOn (fun Z => gg Z τ) (Icc (-m) m) := by
  unfold gg
  have h1 : Continuous fun Z : ℝ => 4 / 3 * √(m ^ 2 - Z ^ 2) := by fun_prop
  have h2 : Continuous fun Z : ℝ => (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun Z hZ => (den_pos Z τ hZ).ne'

lemma gg_cont_tau (Z : ℝ) (hZ : Z ∈ Icc (-m) m) : Continuous fun τ => gg Z τ := by
  unfold gg
  have h2 : Continuous fun τ : ℝ => (1 + τ ^ 2 * m ^ 2) - (1 + τ ^ 2) * Z ^ 2 := by fun_prop
  exact continuous_const.div h2 fun τ => (den_pos Z τ hZ).ne'

lemma mgg : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (gg p.1 p.2) := by
  unfold gg
  apply ENNReal.measurable_ofReal.comp
  have h1 : Continuous fun p : ℝ × ℝ => 4 / 3 * √(m ^ 2 - p.1 ^ 2) := by fun_prop
  have h2 : Continuous fun p : ℝ × ℝ => (1 + p.2 ^ 2 * m ^ 2) - (1 + p.2 ^ 2) * p.1 ^ 2 := by fun_prop
  exact h1.measurable.div h2.measurable

/-- **A fatia F(Z), como integral em τ** (o truque do τ). -/
lemma Fz_tau (Z : ℝ) (hZ : Z ∈ Ioo (-m) m) :
    ENNReal.ofReal (Fz Z) = ∫⁻ τ in Ioo 0 (√2 / 4), ENNReal.ofReal (gg Z τ) := by
  have hm2 := m_sq
  have hZc : Z ∈ Icc (-m) m := Ioo_subset_Icc_self hZ
  have hZ2 : Z ^ 2 < m ^ 2 := by nlinarith [hZ.1, hZ.2, m_pos]
  have hc2 : 0 < 1 - Z ^ 2 := by nlinarith
  have hC := Real.sqrt_pos.mpr hc2
  have e : Fz Z = ∫ τ in (0 : ℝ)..(√2 / 4), gg Z τ := by
    unfold Fz gg
    rw [← tau_rep (√(1 - Z ^ 2)) (√(m ^ 2 - Z ^ 2)) (√2 / 4) hC]
    congr 1
    funext τ
    rw [Real.sq_sqrt hc2.le, Real.sq_sqrt (by linarith)]
    congr 1
    ring
  have hk : (0 : ℝ) ≤ √2 / 4 := by have := sqrt2_pos; positivity
  rw [e, intervalIntegral.integral_of_le hk,
    ofReal_integral_eq_lintegral_ofReal ((gg_cont_tau Z hZc).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_of_all _ fun τ => gg_nonneg Z τ hZc),
    ← setLIntegral_congr Ioo_ae_eq_Ioc]

/-- **A camada Z, em ℝ≥0∞.** -/
lemma camada_Z_lint (τ : ℝ) :
    ∫⁻ Z in Ioo (-m) m, ENNReal.ofReal (gg Z τ) =
      ENNReal.ofReal (4 / 3 * (π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2)))) := by
  have hm0 := m_pos
  rw [← ofReal_integral_eq_lintegral_ofReal ((gg_cont_Z τ).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun Z hZ => gg_nonneg Z τ (Ioo_subset_Icc_self hZ))),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  unfold gg
  simp only [mul_div_assoc]
  rw [intervalIntegral.integral_const_mul, camada_Z]

/-- **A camada τ, em ℝ≥0∞.** -/
lemma camada_tau_lint :
    ∫⁻ τ in Ioo 0 (√2 / 4), ENNReal.ofReal (4 / 3 * (π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2)))) =
      ENNReal.ofReal (4 / 3 * (π * (Real.arctan (√2 / 4) - Real.arctan (√2 * (√2 / 4) / √(3 + (√2 / 4) ^ 2))))) := by
  have hk : (0 : ℝ) ≤ √2 / 4 := by have := sqrt2_pos; positivity
  have hc : Continuous fun τ : ℝ => 4 / 3 * (π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2))) := by
    have h1 : Continuous fun τ : ℝ => 1 + τ ^ 2 := by fun_prop
    have h2 : Continuous fun τ : ℝ => √(3 + τ ^ 2) := by fun_prop
    exact continuous_const.mul ((continuous_const.div h1 fun τ => by positivity).mul
      (continuous_const.sub (continuous_const.div h2 fun τ => (Real.sqrt_pos.mpr (by positivity)).ne')))
  have hnn : ∀ τ : ℝ, 0 ≤ 4 / 3 * (π / (1 + τ ^ 2) * (1 - √2 / √(3 + τ ^ 2))) := by
    intro τ
    have hq : √2 ≤ √(3 + τ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ])
    have hq0 : 0 < √(3 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have : √2 / √(3 + τ ^ 2) ≤ 1 := (div_le_one hq0).mpr hq
    have := Real.pi_pos
    have : 0 ≤ 1 - √2 / √(3 + τ ^ 2) := by linarith
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ hnn), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk]
  congr 1
  rw [intervalIntegral.integral_const_mul, camada_tau]

/-- **O volume do fim de R⁴**: o simplexo ideal regular de ℍ⁴ tem volume π·(4π − 10·arccos(1/3))/3. -/
theorem volume_do_fim_de_R4 : volH simplexo = ENNReal.ofReal (π * (4 * π - 10 * Real.arccos (1 / 3)) / 3) := by
  unfold volH
  rw [← lintegral_indicator msimplexo, Measure.volume_eq_prod,
    lintegral_prod _ (mdens.indicator msimplexo).aemeasurable]
  have hq1 : ∀ Z : ℝ, ∫⁻ q : ℝ × ℝ × ℝ, simplexo.indicator dens (Z, q) =
      ∫⁻ P, ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) := by
    intro Z
    rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ × ℝ => simplexo.indicator dens (Z, q))
      ((mdens.indicator msimplexo).comp measurable_prodMk_left).aemeasurable]
    refine lintegral_congr fun P => ?_
    rw [Measure.volume_eq_prod, lintegral_prod (fun r : ℝ × ℝ => simplexo.indicator dens (Z, P, r))
      (((mdens.indicator msimplexo).comp measurable_prodMk_left).comp measurable_prodMk_left).aemeasurable]
  rw [lintegral_congr hq1]
  have hsup : (fun Z => ∫⁻ P, ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t)) =
      (Ioo (-m) m).indicator (fun Z => ENNReal.ofReal (Fz Z)) := by
    funext Z
    by_cases hZ : Z ∈ Ioo (-m) m
    · rw [indicator_of_mem hZ]; exact fatia_P Z (abs_lt.mpr hZ)
    · rw [indicator_of_notMem hZ]
      have h0 : ∀ P, ∫⁻ Q, ∫⁻ t, simplexo.indicator dens (Z, P, Q, t) = 0 := fun P =>
        fatia_Q_fora Z P (fun h => hZ (abs_lt.mp h.1))
      simp only [h0, lintegral_zero]
  rw [hsup, lintegral_indicator measurableSet_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo (fun Z hZ => Fz_tau Z hZ),
    lintegral_lintegral_swap mgg.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo (fun τ _ => camada_Z_lint τ),
    camada_tau_lint, ponta_kappa]
  congr 1
  have h2 := angulo_dois
  rw [angulo_um]
  linear_combination (-(2 * π) / 3) * h2

/-! ## Para o vídeo, e a ligação com a A134 -/

/-- arctan(√2/4) − arctan(√2/5) = arctan(√2/22). -/
lemma diferenca_arctan : Real.arctan (√2 / 4) - Real.arctan (√2 / 5) = Real.arctan (√2 / 22) := by
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : √2 / 4 * -(√2 / 5) < 1 := by nlinarith [hsq]
  rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add h]
  congr 1
  have e : √2 / 4 * -(√2 / 5) = -1 / 10 := by
    rw [show √2 / 4 * -(√2 / 5) = -(√2 * √2) / 20 by ring, hsq]; norm_num
  rw [e]
  ring

/-- **O fim de R⁴ em uma linha**: o volume é (4π/3)·arctan(√2/22) (4π/3 é o volume da bola unitária de ℝ³; a semelhança
de forma é leitura, não fato). -/
theorem volume_em_arctan : volH simplexo = ENNReal.ofReal (4 * π / 3 * Real.arctan (√2 / 22)) := by
  rw [volume_do_fim_de_R4, ← diferenca_arctan, angulo_um]
  congr 1
  have h2 := angulo_dois
  linear_combination (2 * π / 3) * h2

/-- **E o volume, dividido por π, é transcendental** (a A134, `FimDeR4.fim_de_R4_sobre_pi`). -/
theorem volume_sobre_pi_transcendente :
    volH simplexo = ENNReal.ofReal (π * ((4 * π - 10 * Real.arccos (1 / 3)) / 3)) ∧
      Transcendental ℤ ((4 * π - 10 * Real.arccos (1 / 3)) / 3) :=
  ⟨by rw [volume_do_fim_de_R4]; congr 1; ring, FimDeR4.fim_de_R4_sobre_pi⟩

/-! ## O tetraedro da base é o regular inscrito na esfera -/

/-- Os quatro vértices, nas coordenadas (Z, P, Q). -/
noncomputable def v1 : ℝ × ℝ × ℝ := (-m, 0, √2 * m)
noncomputable def v2 : ℝ × ℝ × ℝ := (-m, 0, -(√2 * m))
noncomputable def v3 : ℝ × ℝ × ℝ := (m, √2 * m, 0)
noncomputable def v4 : ℝ × ℝ × ℝ := (m, -(√2 * m), 0)

/-- O quadrado da distância euclidiana em ℝ³. -/
def dist2 (p q : ℝ × ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2

/-- **Os vértices estão na esfera unitária e as seis arestas têm o mesmo comprimento, √(8/3)**: o tetraedro é regular. -/
theorem vertices_regulares :
    dist2 v1 0 = 1 ∧ dist2 v2 0 = 1 ∧ dist2 v3 0 = 1 ∧ dist2 v4 0 = 1 ∧
      dist2 v1 v2 = 8 / 3 ∧ dist2 v1 v3 = 8 / 3 ∧ dist2 v1 v4 = 8 / 3 ∧ dist2 v2 v3 = 8 / 3 ∧
      dist2 v2 v4 = 8 / 3 ∧ dist2 v3 v4 = 8 / 3 := by
  have hm := m_sq
  have h2 := sq2
  simp only [dist2, v1, v2, v3, v4, Prod.fst_zero, Prod.snd_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [hm, h2]

/-- O tetraedro como envoltória convexa dos quatro vértices. -/
def tetraedro : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a + b + c + d = 1 ∧
    p = (a * v1.1 + b * v2.1 + c * v3.1 + d * v4.1, a * v1.2.1 + b * v2.2.1 + c * v3.2.1 + d * v4.2.1,
      a * v1.2.2 + b * v2.2.2 + c * v3.2.2 + d * v4.2.2)}

/-- **A base é o tetraedro**: {|Z| ≤ m, |P| ≤ (m + Z)/√2, |Q| ≤ (m − Z)/√2} é a envoltória convexa dos quatro vértices. -/
theorem base_e_tetraedro :
    {p : ℝ × ℝ × ℝ | |p.1| ≤ m ∧ |p.2.1| ≤ X p.1 ∧ |p.2.2| ≤ Y p.1} = tetraedro := by
  have hm0 := m_pos
  have h2 := sqrt2_pos
  have hs2 := sq2
  ext ⟨Z, P, Q⟩
  simp only [mem_setOf_eq, tetraedro, v1, v2, v3, v4, X, Y, Prod.mk.injEq]
  constructor
  · rintro ⟨hZ, hP, hQ⟩
    have hk : 0 < √2 * m := by positivity
    -- a + b = (m − Z)/(2m), c + d = (m + Z)/(2m); a − b = Q/(√2 m), c − d = P/(√2 m)
    refine ⟨((m - Z) / (2 * m) + Q / (√2 * m)) / 2, ((m - Z) / (2 * m) - Q / (√2 * m)) / 2,
      ((m + Z) / (2 * m) + P / (√2 * m)) / 2, ((m + Z) / (2 * m) - P / (√2 * m)) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : -Q / (√2 * m) ≤ (m - Z) / (2 * m) := by
        rw [div_le_div_iff₀ hk (by positivity)]; nlinarith [(abs_le.mp hQ).1]
      have : -(Q / (√2 * m)) ≤ (m - Z) / (2 * m) := by rwa [neg_div] at this
      linarith
    · have : Q / (√2 * m) ≤ (m - Z) / (2 * m) := by
        rw [div_le_div_iff₀ hk (by positivity)]; nlinarith [(abs_le.mp hQ).2]
      linarith
    · have : -P / (√2 * m) ≤ (m + Z) / (2 * m) := by
        rw [div_le_div_iff₀ hk (by positivity)]; nlinarith [(abs_le.mp hP).1]
      have : -(P / (√2 * m)) ≤ (m + Z) / (2 * m) := by rwa [neg_div] at this
      linarith
    · have : P / (√2 * m) ≤ (m + Z) / (2 * m) := by
        rw [div_le_div_iff₀ hk (by positivity)]; nlinarith [(abs_le.mp hP).2]
      linarith
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hs, hZ, hP, hQ⟩
    subst hZ hP hQ
    have hk : 0 < √2 * m := by positivity
    have ea : a = 1 - b - c - d := by linarith
    have eX : (m + (a * -m + b * -m + c * m + d * m)) * √2 / 2 = (c + d) * (√2 * m) := by rw [ea]; ring
    have eY : (m - (a * -m + b * -m + c * m + d * m)) * √2 / 2 = (a + b) * (√2 * m) := by rw [ea]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith
    · rw [eX, abs_le]
      constructor <;> nlinarith [mul_nonneg hc hk.le, mul_nonneg hd hk.le]
    · rw [eY, abs_le]
      constructor <;> nlinarith [mul_nonneg ha hk.le, mul_nonneg hb hk.le]

/-- O simplexo sobre o tetraedro fechado, com as duas arestas Z = ±m. -/
def simplexo_fechado : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2.2 ∧ |p.1| ≤ m ∧ |p.2.1| ≤ X p.1 ∧ |p.2.2.1| ≤ Y p.1 ∧
    1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2}

/-- **As duas arestas não mudam o volume**: o simplexo sobre o tetraedro fechado tem o mesmo volume. -/
theorem volume_fechado : volH simplexo_fechado = ENNReal.ofReal (π * (4 * π - 10 * Real.arccos (1 / 3)) / 3) := by
  rw [← volume_do_fim_de_R4]
  unfold volH
  apply setLIntegral_congr
  have hN : volume ({p : ℝ × ℝ × ℝ × ℝ | p.1 = m} ∪ {p | p.1 = -m}) = 0 := by
    have e1 : {p : ℝ × ℝ × ℝ × ℝ | p.1 = m} = ({m} : Set ℝ) ×ˢ univ := by ext p; simp
    have e2 : {p : ℝ × ℝ × ℝ × ℝ | p.1 = -m} = ({-m} : Set ℝ) ×ˢ univ := by ext p; simp
    rw [e1, e2, Measure.volume_eq_prod]
    refine measure_union_null ?_ ?_ <;> simp [Measure.prod_prod]
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (fun p hp => ?_) hN
    obtain ⟨⟨h0, hZ, hP, hQ, h1⟩, hn⟩ := hp
    by_contra hc
    simp only [mem_union, mem_setOf_eq, not_or] at hc
    exact hn ⟨h0, lt_of_le_of_ne hZ (fun h => by
      rcases abs_eq (m_pos.le) |>.mp h with h' | h'
      · exact hc.1 h'
      · exact hc.2 h'), hP, hQ, h1⟩
  · refine measure_mono_null (fun p hp => ?_) hN
    obtain ⟨⟨h0, hZ, hP, hQ, h1⟩, hn⟩ := hp
    exact absurd ⟨h0, hZ.le, hP, hQ, h1⟩ hn

/-- O mesmo volume, sem as coordenadas da cunha: o prisma acima da semiesfera sobre a envoltória convexa dos quatro
vértices. -/
theorem volume_sobre_o_tetraedro :
    volH {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2 ∧ (p.1, p.2.1, p.2.2.1) ∈ tetraedro ∧
      1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2} =
      ENNReal.ofReal (π * (4 * π - 10 * Real.arccos (1 / 3)) / 3) := by
  rw [← volume_fechado, ← base_e_tetraedro]
  congr 1
  ext p
  simp only [simplexo_fechado, mem_setOf_eq]
  tauto

/-- **O volume, como número real, dividido por π, é transcendental.** -/
theorem volume_real_sobre_pi : Transcendental ℤ ((volH simplexo).toReal / π) := by
  have hpi := Real.pi_pos
  have hpos : 0 ≤ π * (4 * π - 10 * Real.arccos (1 / 3)) / 3 := by
    have h := volume_em_arctan
    rw [volume_do_fim_de_R4] at h
    have ha : 0 < Real.arctan (√2 / 22) := Real.arctan_pos.mpr (by have := sqrt2_pos; positivity)
    have := (ENNReal.ofReal_eq_ofReal_iff (by positivity : (0 : ℝ) ≤ 4 * π / 3 * Real.arctan (√2 / 22))
      (by positivity)).mp
    rcases le_or_gt 0 (π * (4 * π - 10 * Real.arccos (1 / 3)) / 3) with h' | h'
    · exact h'
    · rw [ENNReal.ofReal_of_nonpos h'.le] at h
      have : (0 : ℝ≥0∞) < ENNReal.ofReal (4 * π / 3 * Real.arctan (√2 / 22)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      rw [← h] at this
      exact absurd this (lt_irrefl 0)
  rw [volume_do_fim_de_R4, ENNReal.toReal_ofReal hpos,
    show π * (4 * π - 10 * Real.arccos (1 / 3)) / 3 / π = (4 * π - 10 * Real.arccos (1 / 3)) / 3 by field_simp]
  exact FimDeR4.fim_de_R4_sobre_pi

end VolumeDeR4

#print axioms VolumeDeR4.volume_do_fim_de_R4
#print axioms VolumeDeR4.volume_sobre_o_tetraedro
#print axioms VolumeDeR4.volume_real_sobre_pi
#print axioms VolumeDeR4.volume_fechado
#print axioms VolumeDeR4.volume_em_arctan
#print axioms VolumeDeR4.volume_sobre_pi_transcendente
#print axioms VolumeDeR4.vertices_regulares
#print axioms VolumeDeR4.base_e_tetraedro
#print axioms VolumeDeR4.fatia_P
#print axioms VolumeDeR4.camada_Q
#print axioms VolumeDeR4.camada_Z
#print axioms VolumeDeR4.camada_tau
#print axioms VolumeDeR4.ponta_kappa
#print axioms VolumeDeR4.angulo_um
#print axioms VolumeDeR4.angulo_dois
#print axioms VolumeDeR4.camada_P
#print axioms VolumeDeR4.tau_rep
#print axioms VolumeDeR4.deriv_Gz
