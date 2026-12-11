import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.PSeries

/-!
# A série do 3, a constante de Gieseking e o espelho do −1/12 (laboratório, 7/12/2026)

- A série do 3: L(2, χ₋₃) = 1 − 1/2² + 1/4² − 1/5² + … (soma no resto 1, subtrai no resto 2, pula os múltiplos de 3).
  Converge (`L3_converge`).
- A constante de Gieseking, o volume da pirâmide de cantos no infinito: G = (3√3/4)·L(2, χ₋₃) (A43, A57).
- **A dicotomia:** G é algébrico ou transcendental (`G_um_ou_outro`), e não os dois (`G_nao_os_dois`): transcendental é,
  por definição, "não algébrico". Qual dos dois, ninguém sabe. A primeira usa o terceiro excluído (lógica clássica).
- **G e a série andam juntas:** G é transcendental se e só se a série é (`G_transcendental_iff`); G é racional se e só
  se a série é um racional vezes √3 (`G_racional_iff`). O resultado de 2024 (Calegari, Dimitrov e Tang: a série é
  irracional) não decide G por causa desse √3.
- **O espelho do −1/12**, com o ζ do Mathlib: a equação funcional de Riemann leva ζ(2) = π²/6 a ζ(−1) = −1/12
  (`menos_um_doze_pelo_espelho`), o mesmo valor que sai dos números de Bernoulli (`menos_um_doze_por_bernoulli`); e o
  espelho do ζ(3) é um zero, ζ(−2) = 0 (`espelho_de_zeta_tres`).
-/

open Complex

namespace SerieDoTres

/-- A regra do 3. -/
def chi3 (n : ℕ) : ℝ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

/-- A série que ninguém sabe classificar: L(2, χ₋₃). -/
noncomputable def L3 : ℝ := ∑' n : ℕ, chi3 n / (n : ℝ) ^ 2

/-- A constante de Gieseking. -/
noncomputable def G : ℝ := 3 * √3 / 4 * L3

lemma abs_chi3 (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3; split_ifs <;> simp

/-- A série converge (pelos termos, que não passam de 1/n²). -/
theorem L3_converge : Summable fun n : ℕ => chi3 n / (n : ℝ) ^ 2 := by
  refine Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
  gcongr
  exact abs_chi3 n

/-! ## A dicotomia -/

/-- **G é algébrico ou transcendental.** Qual dos dois, ninguém sabe. -/
theorem G_um_ou_outro : IsAlgebraic ℤ G ∨ Transcendental ℤ G := em _

/-- **E não pode ser os dois.** -/
theorem G_nao_os_dois : ¬ (IsAlgebraic ℤ G ∧ Transcendental ℤ G) := fun h => h.2 h.1

lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma fator_algebrico : IsAlgebraic ℤ (3 * √3 / 4 : ℝ) := by
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 3
  have h4 : IsAlgebraic ℤ (4 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 4
  have hs : IsAlgebraic ℤ (√3 : ℝ) := IsAlgebraic.of_pow two_pos (by rw [sqrt3_sq]; exact h3)
  rw [div_eq_mul_inv]
  exact (h3.mul hs).mul h4.inv

/-- **G é transcendental se e só se a série do 3 é.** -/
theorem G_transcendental_iff : Transcendental ℤ G ↔ Transcendental ℤ L3 := by
  constructor
  · intro hG hL
    exact hG (fator_algebrico.mul hL)
  · intro hL hG
    apply hL
    have h0 : (3 * √3 / 4 : ℝ) ≠ 0 := by positivity
    have e : L3 = (3 * √3 / 4)⁻¹ * G := by rw [G, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [e]
    exact fator_algebrico.inv.mul hG

/-- **G é racional se e só se a série do 3 é um racional vezes √3.** -/
theorem G_racional_iff : (∃ q : ℚ, G = q) ↔ ∃ q : ℚ, L3 = q * √3 := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨4 * q / 9, ?_⟩
    unfold G at hq
    push_cast
    linear_combination (4 / 9 * √3) * hq - (L3 / 3) * sqrt3_sq
  · rintro ⟨q, hq⟩
    refine ⟨9 * q / 4, ?_⟩
    unfold G
    rw [hq]
    push_cast
    linear_combination (3 / 4 * (q : ℝ)) * sqrt3_sq

/-! ## O espelho do −1/12 -/

/-- O −1/12 pelos números de Bernoulli. -/
theorem menos_um_doze_por_bernoulli : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  simp only [Nat.cast_one, pow_one] at h
  rw [h, show (1 : ℕ) + 1 = 2 from rfl, bernoulli_two]
  push_cast
  norm_num

/-- **O espelho**: a equação funcional de Riemann leva ζ(2) = π²/6 a ζ(−1) = −1/12. -/
theorem menos_um_doze_pelo_espelho : riemannZeta (-1) = -1 / 12 := by
  have hs : ∀ n : ℕ, (2 : ℂ) ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h := riemannZeta_one_sub hs (by norm_num)
  have hG : Gamma 2 = 1 := by simpa using Complex.Gamma_nat_eq_factorial 1
  have hc : Complex.cos (↑Real.pi * 2 / 2) = -1 := by
    rw [show (↑Real.pi : ℂ) * 2 / 2 = ↑Real.pi by ring, Complex.cos_pi]
  have h2 : (2 * (↑Real.pi : ℂ)) ^ (2 : ℂ) = (2 * (↑Real.pi : ℂ)) ^ 2 := by
    simpa using cpow_natCast (2 * (↑Real.pi : ℂ)) 2
  have hp : (2 * (↑Real.pi : ℂ)) ^ (-(2 : ℂ)) = ((2 * (↑Real.pi : ℂ)) ^ 2)⁻¹ := by
    rw [cpow_neg, h2]
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (1 : ℂ) - 2 = -1 by norm_num, hG, hc, hp, riemannZeta_two] at h
  rw [h]
  field_simp
  ring

/-- **O espelho do ζ(3) é um zero**: ζ(−2) = 0 (os zeros "triviais"). Por isso o ζ(3) não herda fração do outro lado. -/
theorem espelho_de_zeta_tres : riemannZeta (-2) = 0 := by
  have := riemannZeta_neg_two_mul_nat_add_one 0
  simpa using this

end SerieDoTres

#print axioms SerieDoTres.L3_converge
#print axioms SerieDoTres.G_um_ou_outro
#print axioms SerieDoTres.G_nao_os_dois
#print axioms SerieDoTres.G_transcendental_iff
#print axioms SerieDoTres.G_racional_iff
#print axioms SerieDoTres.menos_um_doze_por_bernoulli
#print axioms SerieDoTres.menos_um_doze_pelo_espelho
#print axioms SerieDoTres.espelho_de_zeta_tres
