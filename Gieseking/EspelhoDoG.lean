import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# O espelho do G (laboratório, 8/12/2026; A99)

O que as figuras de A92 a A98
mostraram em contas, provado aqui no que o Mathlib alcança (ele não tem a função de Clausen nem o dilogaritmo, então o
G não aparece por nome; aparece como o alvo do critério da parte 2).

1. **O espelho.** Em ℤ[√3], cada número x = a + b·√3 tem dois lados: o de cá (√3 positivo) e o do espelho (√3 → −√3).
   Os dois são multiplicativos; com coeficientes inteiros comuns (b = 0), os dois lados são iguais.
2. **O pedágio.** Um número não nulo de ℤ[√3] tem |lado| · |espelho| ≥ 1: se um lado fica pequeno, o outro é obrigado a
   ficar grande. Daí o **critério do espelho**: se existirem formas a_n + b_n·x, com a_n e b_n em ℤ[√3], que não se
   anulam e cujo produto dos dois lados vai a zero, então x é irracional. Para o G, é o alvo exato do ataque: provar a
   irracionalidade do G por um motor com o √3 dentro é provar as hipóteses deste teorema com x = G.
3. **A Hessiana orlada do tetraedro máximo** (a conta é do Gemini): em 60°,
   a curvatura é −cot 60° = −1/√3, o menor orlado vale 2/√3 > 0, o determinante vale −3·cot²60° = −1 < 0 (o máximo), e o
   preço-sombra do ângulo é −ln(2·sen 60°) = −ln √3, menos o logaritmo da corda de 120°.
4. **As trocas das regras de Apéry.** A regra do ζ(2) expande φ⁵ e entra ψ⁵ = −φ⁻⁵ (raízes de x² − 11x − 1); a do ζ(3),
   (1 ± √2)⁴ (raízes de x² − 34x + 1); a do hexágono, 9 e 1; a de nível 7, 27 e −1. E as contas de limiar: e² < φ⁵ e
   e³ < (1 + √2)⁴ (as duas de Apéry fecham), mas 1·e² ≥ 1 (a do hexágono não entra nada). Que o limiar decide a
   irracionalidade é a teoria assintótica de Apéry, não formalizada aqui; aqui estão as contas.
-/

open Real
open scoped goldenRatio

namespace EspelhoDoG

/-! ## 1. O espelho -/

/-- O lado de cá de x = a + b·√3. -/
noncomputable def lado (x : ℤ√3) : ℝ := x.re + x.im * √3

/-- O lado do espelho: a troca √3 → −√3. -/
noncomputable def espelho (x : ℤ√3) : ℝ := x.re - x.im * √3

lemma raiz3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma lado_mul (x y : ℤ√3) : lado (x * y) = lado x * lado y := by
  simp only [lado, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * raiz3_sq

lemma espelho_mul (x y : ℤ√3) : espelho (x * y) = espelho x * espelho y := by
  simp only [espelho, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * raiz3_sq

/-- Com coeficientes inteiros comuns (sem √3), os dois lados são iguais: o espelho não cobra nem ajuda. -/
lemma sem_raiz_sem_espelho (x : ℤ√3) (h : x.im = 0) : lado x = espelho x := by
  simp [lado, espelho, h]

/-- Os dois lados juntos dão a norma, um número inteiro. -/
lemma lado_mul_espelho (x : ℤ√3) : lado x * espelho x = (x.norm : ℝ) := by
  simp only [lado, espelho, Zsqrtd.norm]
  push_cast
  linear_combination (-((x.im : ℝ) ^ 2)) * raiz3_sq

/-! ## 2. O pedágio e o critério do espelho -/

lemma tres_nao_e_quadrado : ∀ n : ℤ, (3 : ℤ) ≠ n * n := by
  intro n h
  have h1 : n * n = 3 := h.symm
  have h2 : n ≤ 1 := by nlinarith
  have h3 : -1 ≤ n := by nlinarith
  interval_cases n <;> norm_num at h1

/-- **O pedágio do espelho**: um número não nulo de ℤ[√3] tem |lado| · |espelho| ≥ 1. -/
theorem pedagio (x : ℤ√3) (hx : x ≠ 0) : 1 ≤ |lado x| * |espelho x| := by
  rw [← abs_mul, lado_mul_espelho]
  have hn : x.norm ≠ 0 := fun h => hx ((Zsqrtd.norm_eq_zero tres_nao_e_quadrado x).mp h)
  have h1 : (1 : ℤ) ≤ |x.norm| := Int.one_le_abs hn
  exact_mod_cast h1

/-- Se o lado de cá de um número não nulo fica menor que ε, o espelho fica maior que 1/ε. -/
theorem espelho_grande (x : ℤ√3) (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) (h : |lado x| < ε) :
    1 / ε < |espelho x| := by
  have hp := pedagio x hx
  have he : 0 < |espelho x| := by
    rcases (abs_nonneg (espelho x)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hp
      linarith
  have hm := mul_lt_mul_of_pos_right h he
  rw [div_lt_iff₀ hε]
  linarith

/-- **O critério do espelho.** Se existem formas a_n + b_n·x, com a_n e b_n em ℤ[√3], que nunca se anulam do lado de
cá e cujo produto dos dois lados fica tão pequeno quanto se queira, então x é irracional. Para x = G, este é o alvo
de um motor com o √3 dentro (A98): o produto tem de ir a zero, e não só o lado de cá. -/
theorem irracional_pelo_espelho (x : ℝ) (a b : ℕ → ℤ√3)
    (hnz : ∀ n, lado (a n) + lado (b n) * x ≠ 0)
    (hlim : ∀ ε > 0, ∃ n, |lado (a n) + lado (b n) * x| * |espelho (a n) + espelho (b n) * x| < ε) :
    Irrational x := by
  rintro ⟨r, hr⟩
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hq0 : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hpx : (r.num : ℝ) = (r.den : ℝ) * x := by
    rw [← hr, Rat.cast_def]
    field_simp
  obtain ⟨n, hn⟩ := hlim (1 / (r.den : ℝ) ^ 2) (by positivity)
  set A := lado (a n) + lado (b n) * x with hA
  set B := espelho (a n) + espelho (b n) * x with hB
  let y : ℤ√3 := ⟨(r.den : ℤ) * (a n).re + r.num * (b n).re, (r.den : ℤ) * (a n).im + r.num * (b n).im⟩
  have hly : lado y = (r.den : ℝ) * A := by
    simp only [y, lado, hA]
    push_cast
    linear_combination (((b n).re : ℝ) + (b n).im * √3) * hpx
  have hey : espelho y = (r.den : ℝ) * B := by
    simp only [y, espelho, hB]
    push_cast
    linear_combination (((b n).re : ℝ) - (b n).im * √3) * hpx
  have hy0 : y ≠ 0 := by
    intro h0
    have h1 : lado y = 0 := by rw [h0]; simp [lado]
    rw [hly] at h1
    exact hnz n ((mul_eq_zero.mp h1).resolve_left hq0.ne')
  have hp := pedagio y hy0
  rw [hly, hey, abs_mul, abs_mul, abs_of_pos hq0] at hp
  have hlt : (r.den : ℝ) ^ 2 * (|A| * |B|) < (r.den : ℝ) ^ 2 * (1 / (r.den : ℝ) ^ 2) :=
    mul_lt_mul_of_pos_left hn (by positivity)
  rw [mul_one_div_cancel (by positivity)] at hlt
  have he : (r.den : ℝ) * |A| * ((r.den : ℝ) * |B|) = (r.den : ℝ) ^ 2 * (|A| * |B|) := by ring
  linarith

/-! ## 3. A Hessiana orlada do tetraedro máximo -/

/-- cot 60° = 1/√3: a curvatura de Λ em 60° é −cot 60° = −1/√3. -/
lemma cot_sessenta : cos (π / 3) / sin (π / 3) = 1 / √3 := by
  rw [cos_pi_div_three, sin_pi_div_three]
  have h : (√3 : ℝ) ≠ 0 := by positivity
  field_simp

-- os índices da expansão do determinante pela primeira linha, resolvidos de uma vez
lemma sa40 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = 1 := by decide
lemma sa41 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = 2 := by decide
lemma sa42 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 := by decide
lemma sa43 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = 0 := by decide
lemma sa44 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = 2 := by decide
lemma sa45 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
lemma sa46 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 := by decide
lemma sa47 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 := by decide
lemma sa48 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
lemma sa49 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = 0 := by decide
lemma sa4a : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = 1 := by decide
lemma sa4b : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
lemma sa30 : Fin.succAbove (0 : Fin 3) (0 : Fin 2) = 1 := by decide
lemma sa31 : Fin.succAbove (0 : Fin 3) (1 : Fin 2) = 2 := by decide
lemma sa32 : Fin.succAbove (1 : Fin 3) (0 : Fin 2) = 0 := by decide
lemma sa33 : Fin.succAbove (1 : Fin 3) (1 : Fin 2) = 2 := by decide
lemma sa34 : Fin.succAbove (2 : Fin 3) (0 : Fin 2) = 0 := by decide
lemma sa35 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := by decide

set_option linter.unusedSimpArgs false in
/-- A Hessiana orlada de três ângulos com a mesma curvatura h e a restrição α + β + γ = π. -/
lemma det_orlada (h : ℝ) :
    (!![0, 1, 1, 1; 1, h, 0, 0; 1, 0, h, 0; 1, 0, 0, h] : Matrix (Fin 4) (Fin 4) ℝ).det = -3 * h ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, sa40, sa41, sa42, sa43, sa44, sa45, sa46, sa47, sa48,
    sa49, sa4a, sa4b, sa30, sa31, sa32, sa33, sa34, sa35]
  ring

lemma menor_orlado (h : ℝ) :
    (!![0, 1, 1; 1, h, 0; 1, 0, h] : Matrix (Fin 3) (Fin 3) ℝ).det = -2 * h := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- **Em 60°, a Hessiana orlada vale −1**: o √3 do G aparece ao quadrado e vira racional. -/
theorem hessiana_orlada_em_sessenta :
    (!![0, 1, 1, 1; 1, -(cos (π / 3) / sin (π / 3)), 0, 0; 1, 0, -(cos (π / 3) / sin (π / 3)), 0;
        1, 0, 0, -(cos (π / 3) / sin (π / 3))] : Matrix (Fin 4) (Fin 4) ℝ).det = -1 := by
  rw [det_orlada, cot_sessenta, neg_sq, div_pow, one_pow, raiz3_sq]
  norm_num

/-- O menor orlado em 60° é positivo (2/√3), e o determinante, negativo: os sinais do máximo. -/
theorem menor_orlado_em_sessenta :
    0 < (!![0, 1, 1; 1, -(cos (π / 3) / sin (π / 3)), 0; 1, 0, -(cos (π / 3) / sin (π / 3))] :
      Matrix (Fin 3) (Fin 3) ℝ).det := by
  rw [menor_orlado, cot_sessenta]
  have h : (0 : ℝ) < √3 := by positivity
  have e : -2 * -(1 / √3) = 2 / √3 := by ring
  rw [e]
  positivity

/-- **O preço-sombra do ângulo** (o multiplicador de Lagrange) em 60°: −ln(2·sen 60°) = −ln √3 = −(ln 3)/2, menos o
logaritmo da corda de 120°. -/
theorem preco_sombra : -log (2 * sin (π / 3)) = -log √3 ∧ -log √3 = -(log 3 / 2) := by
  constructor
  · rw [sin_pi_div_three]
    ring_nf
  · rw [Real.log_sqrt (by norm_num)]

/-! ## 4. As trocas das regras de Apéry -/

lemma ouro_quinta : φ ^ 5 = 5 * φ + 3 := by
  linear_combination (φ ^ 3 + φ ^ 2 + 2 * φ + 3) * goldenRatio_sq

lemma conjugado_quinta : ψ ^ 5 = 5 * ψ + 3 := by
  linear_combination (ψ ^ 3 + ψ ^ 2 + 2 * ψ + 3) * goldenConj_sq

/-- **A troca de Apéry para o ζ(2) é de ouro**: φ⁵ + ψ⁵ = 11 e φ⁵·ψ⁵ = −1. -/
theorem troca_de_apery_zeta2 : φ ^ 5 + ψ ^ 5 = 11 ∧ φ ^ 5 * ψ ^ 5 = -1 := by
  rw [ouro_quinta, conjugado_quinta]
  constructor
  · linear_combination 5 * goldenRatio_add_goldenConj
  · linear_combination 25 * goldenRatio_mul_goldenConj + 15 * goldenRatio_add_goldenConj

/-- Então φ⁵ (expande) e ψ⁵ (entra) são as raízes de x² − 11x − 1, a regra de Apéry (11, 3, −1). -/
theorem raizes_de_apery_zeta2 (x : ℝ) : x ^ 2 - 11 * x - 1 = (x - φ ^ 5) * (x - ψ ^ 5) := by
  obtain ⟨hs, hp⟩ := troca_de_apery_zeta2
  linear_combination x * hs - hp

/-- A raiz que entra é −φ⁻⁵: o ouro que encolhe. -/
theorem entra_ouro : ψ ^ 5 = -(φ ^ 5)⁻¹ := by
  have hp := troca_de_apery_zeta2.2
  have h : φ ^ 5 * (-ψ ^ 5) = 1 := by rw [mul_neg, hp, neg_neg]
  rw [inv_eq_of_mul_eq_one_right h, neg_neg]

/-- A troca de Apéry para o ζ(3): (1 + √2)⁴ e (1 − √2)⁴, raízes de x² − 34x + 1. -/
theorem troca_de_apery_zeta3 :
    (1 + √2) ^ 4 + (1 - √2) ^ 4 = 34 ∧ (1 + √2) ^ 4 * (1 - √2) ^ 4 = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · linear_combination (2 * √2 ^ 2 + 16) * h2
  · linear_combination (√2 ^ 6 - 2 * √2 ^ 4 + 2 * √2 ^ 2) * h2

/-- As trocas do hexágono (10, 3, 9) e da regra de nível 7 (13, 4, −3): 9 e 1; 27 e −1. -/
theorem troca_do_hexagono (x : ℝ) : x ^ 2 - 10 * x + 9 = (x - 1) * (x - 9) := by ring

theorem troca_de_nivel_sete (x : ℝ) : x ^ 2 - 26 * x - 27 = (x - 27) * (x + 1) := by ring

lemma e_menor_que_tres : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- **A de Apéry para o ζ(2) fecha**: e² < φ⁵ (a raiz que entra vence os denominadores, que crescem como e²). -/
theorem apery_zeta2_fecha : exp 2 < φ ^ 5 := by
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have he : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  have hφ : (1 : ℝ) < φ := one_lt_goldenRatio
  have hsq : exp 1 * exp 1 < 2.7182818286 * 2.7182818286 := mul_lt_mul'' h1 h1 h0.le h0.le
  rw [he, ouro_quinta]
  norm_num at hsq
  linarith

/-- **A de Apéry para o ζ(3) fecha**: e³ < (1 + √2)⁴. -/
theorem apery_zeta3_fecha : exp 3 < (1 + √2) ^ 4 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (1 + √2) ^ 4 = 17 + 12 * √2 := by
    linear_combination (√2 ^ 2 + 4 * √2 + 8) * h2
  have hs : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 := e_menor_que_tres
  have h0 := Real.exp_pos 1
  have he : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [he, hq]
  nlinarith [mul_pos h0 h0]

/-- **A do hexágono não entra nada**: a raiz que entra é 1, e 1·e² ≥ 1. -/
theorem hexagono_nao_entra : ¬ (1 * exp 2 < 1) := by
  rw [one_mul, not_lt]
  exact Real.one_le_exp (by norm_num)

end EspelhoDoG

#print axioms EspelhoDoG.pedagio
#print axioms EspelhoDoG.irracional_pelo_espelho
#print axioms EspelhoDoG.hessiana_orlada_em_sessenta
#print axioms EspelhoDoG.troca_de_apery_zeta2
#print axioms EspelhoDoG.apery_zeta2_fecha
#print axioms EspelhoDoG.apery_zeta3_fecha
