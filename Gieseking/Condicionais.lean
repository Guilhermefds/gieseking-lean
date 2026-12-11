import Gieseking.SerieDoTres
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# O que CDT dão sobre o G, e o ponto fixo da tríade (laboratório, 10/12/2026; o N14 do grafo)

O N14 do grafo pede, depois da biblioteca do G, "a Tríade do G (A85) e teoremas condicionais (CDT 2024 e
Períodos ⇒ G)". Aqui ficam:

1. **O teorema de CDT como hipótese.** Calegari, Dimitrov e Tang (arXiv:2408.15403, 2024, Teorema A) provaram que 1,
   ζ(2) e L(2, χ₋₃) são linearmente independentes sobre ℚ. O teorema está provado no papel, não no Lean; aqui ele entra
   como hipótese (`TeoremaCDT`), não como axioma. Com ele: L(2, χ₋₃) é irracional, e G/√3 = (3/4)·L(2, χ₋₃) também.
   O que falta para o G sozinho é o obstáculo O5: o G é racional se e só se L(2, χ₋₃) é um racional vezes √3, e CDT
   não excluem isso.
2. **O ponto fixo da tríade (A85).** O ponto do G, ω = e^(iπ/3) = 1/2 + i·√3/2, é fixo pelo giro das três razões
   cruzadas, z ↦ 1/(1 − z): 1/(1 − ω) = ω, porque 1 − ω = e^(−iπ/3) (a corda de 1 até ω vale o raio). E o giro tem
   ordem 3.

Fica de fora "Períodos ⇒ G": a conjectura dos períodos (Kontsevich e Zagier) não tem enunciado no Mathlib, e tirar
dela a transcendência do G pediria a teoria de Galois motívica; não é coisa que sabemos fazer aqui.
-/

open SerieDoTres (G L3 G_racional_iff)

namespace Condicionais

/-! ## O teorema de CDT, como hipótese -/

/-- O enunciado do Teorema A de Calegari, Dimitrov e Tang (2024): 1, ζ(2) = π²/6 e L(2, χ₋₃) são linearmente
independentes sobre ℚ. É hipótese, não axioma. -/
def TeoremaCDT : Prop := LinearIndependent ℚ ![(1 : ℝ), Real.pi ^ 2 / 6, L3]

/-- Com o teorema de CDT, L(2, χ₋₃) é irracional. -/
theorem L3_irracional (h : TeoremaCDT) : Irrational L3 := by
  rintro ⟨q, hq⟩
  have hsoma : ∑ i, (![q, 0, -1] : Fin 3 → ℚ) i • (![(1 : ℝ), Real.pi ^ 2 / 6, L3] : Fin 3 → ℝ) i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, mul_one]
    rw [← hq]
    push_cast
    ring
  have := (Fintype.linearIndependent_iff.mp h) _ hsoma 2
  simp at this

/-- Com o teorema de CDT, G/√3 = (3/4)·L(2, χ₋₃) é irracional: é o que CDT dão sobre o G. -/
theorem G_sobre_raiz3_irracional (h : TeoremaCDT) : Irrational (G / √3) := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  have e : G / √3 = ((3 / 4 : ℚ) : ℝ) * L3 := by
    unfold G
    field_simp
    push_cast
    ring
  rw [e]
  exact (L3_irracional h).ratCast_mul (by norm_num)

/-- O que falta para o G sozinho (o obstáculo O5): o G é irracional se e só se L(2, χ₋₃) não é um racional vezes √3. -/
theorem G_irracional_iff : Irrational G ↔ ¬∃ q : ℚ, L3 = q * √3 := by
  rw [← G_racional_iff]
  constructor
  · rintro h ⟨q, hq⟩
    exact h ⟨q, hq.symm⟩
  · rintro h ⟨q, hq⟩
    exact h ⟨q, hq.symm⟩

/-! ## O ponto fixo da tríade -/

/-- O ponto do G: ω = 1/2 + i·√3/2. -/
noncomputable def ω : ℂ := 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I

/-- ω = e^(iπ/3). -/
theorem ω_e_exp : ω = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three, ω]
  push_cast
  ring

lemma raiz3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma um_menos_ω_ne : 1 - ω ≠ 0 := by
  intro h
  have := congr_arg Complex.im h
  simp [ω] at this

/-- **O ponto fixo da tríade**: 1/(1 − ω) = ω, porque (1 − ω)·ω = 1. -/
theorem ponto_fixo : 1 / (1 - ω) = ω := by
  rw [div_eq_iff um_menos_ω_ne]
  unfold ω
  push_cast
  linear_combination (Complex.I ^ 2 / 4) * raiz3_sq + (3 / 4 : ℂ) * Complex.I_sq

/-- O giro das três razões cruzadas. -/
noncomputable def giro (z : ℂ) : ℂ := 1 / (1 - z)

/-- **O giro tem ordem 3**: z ↦ 1/(1 − z) ↦ (z − 1)/z ↦ z, fora de 0 e 1. -/
theorem giro_ordem_tres (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) : giro (giro (giro z)) = z := by
  have h1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e2 : giro (giro z) = (z - 1) / z := by
    unfold giro
    rw [div_eq_div_iff (by
      intro h
      field_simp at h
      apply h0
      linear_combination -h) h0]
    field_simp
    ring
  rw [e2]
  unfold giro
  field_simp
  ring

end Condicionais

#print axioms Condicionais.G_sobre_raiz3_irracional
#print axioms Condicionais.G_irracional_iff
#print axioms Condicionais.ponto_fixo
#print axioms Condicionais.giro_ordem_tres
