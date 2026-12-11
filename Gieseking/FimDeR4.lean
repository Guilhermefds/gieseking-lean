import Gieseking.Swierczkowski
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# O fim da escada de R⁴, dividido por π, é transcendental (laboratório, 10/12/2026; o N11 do grafo)

O N11 do grafo vem da A84: o simplexo ideal regular do espaço hiperbólico ℍ⁴ (o fim da escada que o
laboratório chama de R⁴) tem volume π·(4π − 10·θ)/3, com θ = arccos(1/3), o giro de Banach–Tarski (A45), que é também
o ângulo diedral desse simplexo. A fórmula do volume sai da soma de ângulos de Gauss–Bonnet para poliedros hiperbólicos
de dimensão par (Ratcliffe, *Foundations of Hyperbolic Manifolds*; o simplexo ideal regular é o de volume máximo,
Haagerup e Munkholm, Acta Math. 147, 1981); ela não está no Lean, e um agente revisor (Claude) a conferiu por quadratura, em 15 casas.
Aqui fica provado que **4π − 10·θ é transcendental**, e portanto também o fim de R⁴ dividido por π, (4π − 10·θ)/3.
O volume em si, π vezes isso, segue sem prova de transcendência (não é dito aqui).

A prova, por absurdo, com o motor de Hermite e Lindemann (no Mathlib, `Complex.transcendental_exp`):
1. se β = 4π − 10·θ fosse algébrico, i·β também seria;
2. β não é zero: se fosse, θ = 2π/5, e cos(2π/5) = (√5 − 1)/4 não é 1/3;
3. então e^(iβ) seria transcendental;
4. mas e^(iβ) = e^(4πi)·(e^(−iθ))¹⁰ = v¹⁰, com v = cos θ − i·sen θ = (1 − 2√2·i)/3, raiz de 9x² − 6x + 9:
   algébrico. Absurdo.

O A84 dizia que β ≠ 0 vinha de θ/π ser irracional; aqui basta θ ≠ 2π/5, pela conta do cosseno.
-/

open Complex Polynomial
open Swierczkowski (θBT cos_θBT sin_θBT)

namespace FimDeR4

/-- O giro de Banach–Tarski não é 2π/5: cos(2π/5) = (√5 − 1)/4 ≠ 1/3. -/
lemma nao_e_zero : 4 * Real.pi - 10 * θBT ≠ 0 := by
  intro h0
  have hθ : θBT = 2 * (Real.pi / 5) := by linarith
  have hc := cos_θBT
  rw [hθ, Real.cos_two_mul, Real.cos_pi_div_five] at hc
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : √5 = 7 / 3 := by nlinarith [h5]
  rw [hs] at h5
  norm_num at h5

/-- v = cos θ − i·sen θ = (1 − 2√2·i)/3. -/
lemma o_ponto : Complex.exp ((-(θBT : ℂ)) * I) = (1 / 3 : ℂ) - ((2 * √2 / 3 : ℝ) : ℂ) * I := by
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_θBT,
    sin_θBT]
  push_cast
  ring

/-- v é raiz de 9x² − 6x + 9: é algébrico. -/
lemma ponto_algebrico : IsAlgebraic ℤ ((1 / 3 : ℂ) - ((2 * √2 / 3 : ℝ) : ℂ) * I) := by
  refine ⟨C 9 * X ^ 2 - C 6 * X + C 9, fun h => ?_, ?_⟩
  · have := congr_arg (fun q : ℤ[X] => q.coeff 0) h
    simp at this
  · have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    push_cast
    linear_combination (4 * I ^ 2) * h2 + 8 * Complex.I_sq

/-- e^(iβ) = v¹⁰. -/
lemma expoente : Complex.exp (((4 * Real.pi - 10 * θBT : ℝ) : ℂ) * I) =
    ((1 / 3 : ℂ) - ((2 * √2 / 3 : ℝ) : ℂ) * I) ^ 10 := by
  have e : ((4 * Real.pi - 10 * θBT : ℝ) : ℂ) * I =
      ((2 : ℕ) : ℂ) * (2 * Real.pi * I) + ((10 : ℕ) : ℂ) * ((-(θBT : ℂ)) * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_natCast_mul, o_ponto, one_mul]

/-- **O N11: 4π − 10·arccos(1/3) é transcendental.** -/
theorem fim_de_R4 : Transcendental ℤ (4 * Real.pi - 10 * Real.arccos (1 / 3)) := by
  change Transcendental ℤ (4 * Real.pi - 10 * θBT)
  intro h
  have hc : IsAlgebraic ℤ (((4 * Real.pi - 10 * θBT : ℝ)) : ℂ) := by
    simpa only [coe_algebraMap] using h.algebraMap (A := ℂ)
  have hi : IsAlgebraic ℤ ((((4 * Real.pi - 10 * θBT : ℝ)) : ℂ) * I) := hc.mul (isIntegral_I ℤ).isAlgebraic
  have hne : (((4 * Real.pi - 10 * θBT : ℝ)) : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr nao_e_zero) Complex.I_ne_zero
  have motor := transcendental_exp hne hi
  rw [expoente] at motor
  exact motor (ponto_algebrico.pow 10)

/-- **O fim de R⁴ dividido por π**, (4π − 10·arccos(1/3))/3, é transcendental (o A84). -/
theorem fim_de_R4_sobre_pi : Transcendental ℤ ((4 * Real.pi - 10 * Real.arccos (1 / 3)) / 3) := by
  intro h
  apply fim_de_R4
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 3
  have := h.mul h3
  rwa [div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this

end FimDeR4

#print axioms FimDeR4.fim_de_R4
#print axioms FimDeR4.fim_de_R4_sobre_pi
