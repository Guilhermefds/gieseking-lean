import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basic

/-!
# O teorema de Świerczkowski: os dois giros de arccos(1/3) formam um grupo livre (laboratório, 7/12/2026)

É o coração do paradoxo de Banach–Tarski: dois giros de θ = arccos(1/3), um em torno do eixo x e outro do eixo z, nunca
voltam juntos ao início (nenhuma palavra reduzida não vazia dá a identidade). Świerczkowski, 1958.

A prova, sem √2 no caminho:
1. Esticando o eixo y por √2 (a matriz D = diag(1, √2, 1)), os giros viram matrizes de frações, Ã e B̃:
   giro · D = D · (a de frações).
2. A de frações leva (a, b, c)/3ⁿ, com a, b, c inteiros, a (a', b', c')/3ⁿ⁺¹, com a', b', c' inteiros (`passo`).
3. Módulo 3, há um invariante: depois de cada letra, o vetor de restos cai num padrão fixo daquela letra, e o do meio
   nunca é 0 (`ok`, conferido por `decide` em todos os 432 casos).
4. Começando de (1, 0, 0) (se a primeira letra aplicada é do giro z) ou de (0, 0, 1) (se é do giro x), o do meio sai
   ≠ 0 módulo 3; mas, se a palavra desse a identidade, o vetor voltaria ao começo, com o do meio igual a 0.
-/

open Matrix

namespace Swierczkowski

/-- As letras: (0, true) é o giro x, (0, false) o inverso dele; (1, true) é o giro z, (1, false) o inverso. -/
abbrev Letra := Fin 2 × Bool

/-! ## 1 · As matrizes de frações e o passo inteiro -/

/-- O giro com o eixo y esticado por √2: frações com denominador 3. -/
noncomputable def tilde (ℓ : Letra) : Matrix (Fin 3) (Fin 3) ℝ :=
  if ℓ.1 = 0 then
    (if ℓ.2 then !![1, 0, 0; 0, 1/3, -2/3; 0, 4/3, 1/3] else !![1, 0, 0; 0, 1/3, 2/3; 0, -4/3, 1/3])
  else
    (if ℓ.2 then !![1/3, -4/3, 0; 2/3, 1/3, 0; 0, 0, 1] else !![1/3, 4/3, 0; -2/3, 1/3, 0; 0, 0, 1])

/-- O passo nos numeradores inteiros: (a, b, c)/3ⁿ vira (passo)/3ⁿ⁺¹. -/
def passo (ℓ : Letra) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if ℓ.1 = 0 then
    (if ℓ.2 then (3 * t.1, t.2.1 - 2 * t.2.2, t.2.2 + 4 * t.2.1)
     else (3 * t.1, t.2.1 + 2 * t.2.2, t.2.2 - 4 * t.2.1))
  else
    (if ℓ.2 then (t.1 - 4 * t.2.1, t.2.1 + 2 * t.1, 3 * t.2.2)
     else (t.1 + 4 * t.2.1, t.2.1 - 2 * t.1, 3 * t.2.2))

/-- O vetor (a, b, c)/3ⁿ. -/
noncomputable def emb (n : ℕ) (t : ℤ × ℤ × ℤ) : Fin 3 → ℝ :=
  ![(t.1 : ℝ) / 3 ^ n, (t.2.1 : ℝ) / 3 ^ n, (t.2.2 : ℝ) / 3 ^ n]

lemma tilde_emb (ℓ : Letra) (n : ℕ) (t : ℤ × ℤ × ℤ) :
    tilde ℓ *ᵥ emb n t = emb (n + 1) (passo ℓ t) := by
  obtain ⟨i, b⟩ := ℓ
  ext k
  fin_cases i <;> cases b <;> fin_cases k <;>
    simp [tilde, passo, emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, pow_succ] <;>
    field_simp <;> ring

lemma prod_emb (w : List Letra) (t : ℤ × ℤ × ℤ) :
    (w.map tilde).prod *ᵥ emb 0 t = emb w.length (w.foldr passo t) := by
  induction w with
  | nil => ext k; fin_cases k <;> simp [emb]
  | cons ℓ w ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, tilde_emb]
    rfl

/-! ## 2 · O invariante módulo 3 -/

def toZ3 (t : ℤ × ℤ × ℤ) : ZMod 3 × ZMod 3 × ZMod 3 := ((t.1 : ZMod 3), (t.2.1 : ZMod 3), (t.2.2 : ZMod 3))

def passoMod (ℓ : Letra) (r : ZMod 3 × ZMod 3 × ZMod 3) : ZMod 3 × ZMod 3 × ZMod 3 :=
  if ℓ.1 = 0 then
    (if ℓ.2 then (3 * r.1, r.2.1 - 2 * r.2.2, r.2.2 + 4 * r.2.1)
     else (3 * r.1, r.2.1 + 2 * r.2.2, r.2.2 - 4 * r.2.1))
  else
    (if ℓ.2 then (r.1 - 4 * r.2.1, r.2.1 + 2 * r.1, 3 * r.2.2)
     else (r.1 + 4 * r.2.1, r.2.1 - 2 * r.1, 3 * r.2.2))

lemma toZ3_passo (ℓ : Letra) (t : ℤ × ℤ × ℤ) : toZ3 (passo ℓ t) = passoMod ℓ (toZ3 t) := by
  obtain ⟨i, b⟩ := ℓ
  fin_cases i <;> cases b <;> simp [toZ3, passo, passoMod]

/-- O padrão dos restos depois de cada letra. -/
def ok (ℓ : Letra) (r : ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  if ℓ.1 = 0 then
    (if ℓ.2 then decide (r.1 = 0 ∧ r.2.2 = r.2.1 ∧ r.2.1 ≠ 0)
     else decide (r.1 = 0 ∧ r.2.2 = -r.2.1 ∧ r.2.1 ≠ 0))
  else
    (if ℓ.2 then decide (r.2.2 = 0 ∧ r.2.1 = -r.1 ∧ r.1 ≠ 0)
     else decide (r.2.2 = 0 ∧ r.2.1 = r.1 ∧ r.1 ≠ 0))

/-- O padrão se mantém a cada letra nova que não desfaz a anterior (432 casos, conferidos um a um). -/
lemma ok_passo : ∀ (ℓ ℓ' : Letra) (r : ZMod 3 × ZMod 3 × ZMod 3),
    ok ℓ' r = true → (ℓ.1 = ℓ'.1 → ℓ.2 = ℓ'.2) → ok ℓ (passoMod ℓ r) = true := by
  decide

/-- O ponto de partida: (1, 0, 0) se a primeira letra aplicada é do giro z, (0, 0, 1) se é do giro x. -/
def inicio (ℓ : Letra) : ℤ × ℤ × ℤ := if ℓ.1 = 0 then (0, 0, 1) else (1, 0, 0)

lemma ok_inicio : ∀ ℓ : Letra, ok ℓ (passoMod ℓ (toZ3 (inicio ℓ))) = true := by
  decide

lemma ok_meio : ∀ (ℓ : Letra) (r : ZMod 3 × ZMod 3 × ZMod 3), ok ℓ r = true → r.2.1 ≠ 0 := by
  decide

lemma inicio_meio (ℓ : Letra) : (inicio ℓ).2.1 = 0 := by
  unfold inicio; split_ifs <;> rfl

theorem invariante : ∀ (w : List Letra) (hw : w ≠ []), FreeGroup.IsReduced w →
    ok (w.head hw) (toZ3 (w.foldr passo (inicio (w.getLast hw)))) = true
  | [ℓ], _, _ => by
      simpa [toZ3_passo] using ok_inicio ℓ
  | ℓ :: ℓ' :: w, _, hred => by
      have h2 := List.isChain_cons_cons.mp hred
      have ih := invariante (ℓ' :: w) (List.cons_ne_nil _ _) h2.2
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.foldr_cons, toZ3_passo]
      exact ok_passo ℓ ℓ' _ ih h2.1

/-- **Com as matrizes de frações, nenhuma palavra reduzida não vazia dá a identidade.** -/
theorem tilde_nao_volta (w : List Letra) (hw : w ≠ []) (hred : FreeGroup.IsReduced w) :
    (w.map tilde).prod ≠ 1 := by
  intro h1
  have hv := prod_emb w (inicio (w.getLast hw))
  rw [h1, Matrix.one_mulVec] at hv
  have hmid := congrFun hv 1
  have e1 : emb 0 (inicio (w.getLast hw)) 1 = 0 := by simp [emb, inicio_meio]
  have e2 : emb w.length (w.foldr passo (inicio (w.getLast hw))) 1
      = ((w.foldr passo (inicio (w.getLast hw))).2.1 : ℝ) / 3 ^ w.length := by simp [emb]
  rw [e1, e2] at hmid
  have hz : (w.foldr passo (inicio (w.getLast hw))).2.1 = 0 := by
    have h3 : (3 : ℝ) ^ w.length ≠ 0 := pow_ne_zero _ (by norm_num)
    have := (div_eq_zero_iff.mp hmid.symm).resolve_right h3
    exact_mod_cast this
  apply ok_meio _ _ (invariante w hw hred)
  simp [toZ3, hz]

/-! ## 3 · Os giros de verdade -/

/-- O giro de ângulo θ em torno do eixo x. -/
noncomputable def giroX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- O giro de ângulo θ em torno do eixo z. -/
noncomputable def giroZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- O giro de Banach–Tarski: arccos(1/3), uns 70,53°. -/
noncomputable def θBT : ℝ := Real.arccos (1 / 3)

lemma cos_θBT : Real.cos θBT = 1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)

lemma sqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma sin_θBT : Real.sin θBT = 2 * √2 / 3 := by
  rw [θBT, Real.sin_arccos]
  have h89 : (2 * √2 / 3) ^ 2 = 8 / 9 := by rw [div_pow, mul_pow, sqrt2_sq]; norm_num
  have e : (1 : ℝ) - (1 / 3) ^ 2 = (2 * √2 / 3) ^ 2 := by rw [h89]; norm_num
  rw [e, Real.sqrt_sq (by positivity)]

/-- O giro de cada letra. -/
noncomputable def giro (θ : ℝ) (ℓ : Letra) : Matrix (Fin 3) (Fin 3) ℝ :=
  if ℓ.1 = 0 then giroX (if ℓ.2 then θ else -θ) else giroZ (if ℓ.2 then θ else -θ)

/-- O esticão do eixo y. -/
noncomputable def D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, √2, 1]

lemma giro_D (ℓ : Letra) : giro θBT ℓ * D = D * tilde ℓ := by
  obtain ⟨i, b⟩ := ℓ
  ext j k
  fin_cases i <;> cases b <;> fin_cases j <;> fin_cases k <;>
    simp [giro, giroX, giroZ, D, tilde, Real.cos_neg, Real.sin_neg, cos_θBT, sin_θBT,
      Matrix.mul_diagonal, Matrix.diagonal_mul] <;> ring_nf <;> simp only [sqrt2_sq] <;> ring_nf

lemma prod_giro_D (w : List Letra) : (w.map (giro θBT)).prod * D = D * (w.map tilde).prod := by
  induction w with
  | nil => simp
  | cons ℓ w ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc,
      giro_D, mul_assoc]

/-- **Świerczkowski (1958): nenhuma palavra reduzida não vazia nos dois giros de arccos(1/3) dá a identidade.** -/
theorem giros_nao_voltam (w : List Letra) (hw : w ≠ []) (hred : FreeGroup.IsReduced w) :
    (w.map (giro θBT)).prod ≠ 1 := by
  intro h1
  apply tilde_nao_volta w hw hred
  have h := prod_giro_D w
  rw [h1, one_mul] at h
  have hinv : Matrix.diagonal ![1, (√2)⁻¹, 1] * D = 1 := by
    rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp
  calc (w.map tilde).prod = Matrix.diagonal ![1, (√2)⁻¹, 1] * D * (w.map tilde).prod := by
        rw [hinv, one_mul]
    _ = Matrix.diagonal ![1, (√2)⁻¹, 1] * D := by rw [mul_assoc, ← h]
    _ = 1 := hinv

/-! ## 4 · Como grupo livre do Mathlib -/

lemma giroX_mul_neg (θ : ℝ) : giroX θ * giroX (-θ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [giroX, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg] <;>
    first | ring1 | linear_combination Real.cos_sq_add_sin_sq θ | linear_combination Real.sin_sq_add_cos_sq θ

lemma giroZ_mul_neg (θ : ℝ) : giroZ θ * giroZ (-θ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [giroZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_neg, Real.sin_neg] <;>
    first | ring1 | linear_combination Real.cos_sq_add_sin_sq θ | linear_combination Real.sin_sq_add_cos_sq θ

lemma giro_mul_inv (θ : ℝ) (i : Fin 2) : giro θ (i, true) * giro θ (i, false) = 1 := by
  fin_cases i
  · simpa [giro] using giroX_mul_neg θ
  · simpa [giro] using giroZ_mul_neg θ

lemma giro_inv_mul (θ : ℝ) (i : Fin 2) : giro θ (i, false) * giro θ (i, true) = 1 := by
  fin_cases i
  · simpa [giro] using giroX_mul_neg (-θ)
  · simpa [giro] using giroZ_mul_neg (-θ)

/-- Os dois giros como elementos invertíveis. -/
noncomputable def uGiro (θ : ℝ) (i : Fin 2) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
  ⟨giro θ (i, true), giro θ (i, false), giro_mul_inv θ i, giro_inv_mul θ i⟩

lemma val_lift (θ : ℝ) (L : List Letra) :
    ((FreeGroup.lift (uGiro θ) (FreeGroup.mk L) : (Matrix (Fin 3) (Fin 3) ℝ)ˣ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (L.map (giro θ)).prod := by
  rw [FreeGroup.lift_mk, ← Units.coeHom_apply, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> rfl

/-- Se nenhuma palavra reduzida não vazia dá a identidade, o grupo gerado é livre. -/
theorem livre_se_nao_volta (θ : ℝ)
    (h : ∀ w : List Letra, w ≠ [] → FreeGroup.IsReduced w → (w.map (giro θ)).prod ≠ 1) :
    Function.Injective (FreeGroup.lift (uGiro θ)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hne
  have hL : x.toWord ≠ [] := fun h0 => hne (FreeGroup.toWord_eq_nil_iff.mp h0)
  apply h x.toWord hL FreeGroup.isReduced_toWord
  rw [← val_lift, FreeGroup.mk_toWord, hx, Units.val_one]

/-- **Świerczkowski (1958), como grupo livre do Mathlib**: o grupo livre de duas letras entra sem perda nos giros de
arccos(1/3) em torno dos eixos x e z. -/
theorem swierczkowski : Function.Injective (FreeGroup.lift (uGiro θBT)) :=
  livre_se_nao_volta θBT giros_nao_voltam

/-! ## 5 · Os giros de cosseno transcendental: o grupo também é livre

Com o meio-ângulo t (cos = (1 − t²)/(1 + t²), sen = 2t/(1 + t²)), cada palavra é (1 + t²)⁻ⁿ vezes uma matriz de
polinômios inteiros em t. Se ela desse a identidade num t transcendental, a identidade valeria como polinômio, para
todo t; em t = √2/2 os giros são os de arccos(1/3), e Świerczkowski diz que não. -/

open Polynomial

/-- (1 + T²) vezes o giro de meio-ângulo T: polinômios inteiros. -/
noncomputable def P (ℓ : Letra) : Matrix (Fin 3) (Fin 3) ℤ[X] :=
  if ℓ.1 = 0 then
    (if ℓ.2 then !![1 + X ^ 2, 0, 0; 0, 1 - X ^ 2, -(2 * X); 0, 2 * X, 1 - X ^ 2]
     else !![1 + X ^ 2, 0, 0; 0, 1 - X ^ 2, 2 * X; 0, -(2 * X), 1 - X ^ 2])
  else
    (if ℓ.2 then !![1 - X ^ 2, -(2 * X), 0; 2 * X, 1 - X ^ 2, 0; 0, 0, 1 + X ^ 2]
     else !![1 - X ^ 2, 2 * X, 0; -(2 * X), 1 - X ^ 2, 0; 0, 0, 1 + X ^ 2])

/-- Avaliar os polinômios em t, entrada por entrada. -/
noncomputable def ev (t : ℝ) : Matrix (Fin 3) (Fin 3) ℤ[X] →+* Matrix (Fin 3) (Fin 3) ℝ :=
  (Polynomial.aeval t).toRingHom.mapMatrix

/-- O giro de meio-ângulo t. -/
noncomputable def R (t : ℝ) (ℓ : Letra) : Matrix (Fin 3) (Fin 3) ℝ := (1 + t ^ 2)⁻¹ • ev t (P ℓ)

lemma prod_R (t : ℝ) (w : List Letra) :
    (w.map (R t)).prod = ((1 + t ^ 2)⁻¹) ^ w.length • ev t (w.map P).prod := by
  induction w with
  | nil => simp
  | cons ℓ w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul, R,
      smul_mul_smul_comm, List.length_cons]
    congr 1
    ring

lemma ev_diag (t : ℝ) (n : ℕ) :
    ev t (Matrix.diagonal fun _ => (1 + X ^ 2 : ℤ[X]) ^ n) = Matrix.diagonal fun _ => (1 + t ^ 2) ^ n := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ev]
  · simp [ev, Matrix.diagonal_apply_ne _ h]

lemma smul_diag (c : ℝ) (d : Fin 3 → ℝ) : c • Matrix.diagonal d = Matrix.diagonal fun i => c * d i := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h]

/-- O meio-ângulo: t = sen θ/(1 + cos θ), com cos θ = (1 − t²)/(1 + t²) e sen θ = 2t/(1 + t²). -/
noncomputable def meio (θ : ℝ) : ℝ := Real.sin θ / (1 + Real.cos θ)

lemma meio_sq (θ : ℝ) (h1c : 1 + Real.cos θ ≠ 0) : meio θ ^ 2 = (1 - Real.cos θ) / (1 + Real.cos θ) := by
  rw [meio, div_pow, Real.sin_sq]
  field_simp
  ring

lemma um_mais_meio (θ : ℝ) (h1c : 1 + Real.cos θ ≠ 0) : 1 + meio θ ^ 2 = 2 / (1 + Real.cos θ) := by
  rw [meio_sq θ h1c]
  field_simp
  ring

lemma meio_cos (θ : ℝ) (h1c : 1 + Real.cos θ ≠ 0) : (1 + meio θ ^ 2)⁻¹ * (1 - meio θ ^ 2) = Real.cos θ := by
  have e2 : 1 - meio θ ^ 2 = 2 * Real.cos θ / (1 + Real.cos θ) := by
    rw [meio_sq θ h1c]; field_simp; ring
  rw [um_mais_meio θ h1c, e2]
  field_simp
  try ring

lemma meio_sin (θ : ℝ) (h1c : 1 + Real.cos θ ≠ 0) : (1 + meio θ ^ 2)⁻¹ * (2 * meio θ) = Real.sin θ := by
  rw [um_mais_meio θ h1c]
  unfold meio
  field_simp
  try ring

/-- Com 1 + cos θ ≠ 0, o giro de meio-ângulo t = sen θ/(1 + cos θ) é o giro de θ. -/
lemma R_meio (θ : ℝ) (h1c : 1 + Real.cos θ ≠ 0) (ℓ : Letra) : R (meio θ) ℓ = giro θ ℓ := by
  have hc' := meio_cos θ h1c
  have hs' := meio_sin θ h1c
  have hu' : (1 + meio θ ^ 2)⁻¹ * (1 + meio θ ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨i, b⟩ := ℓ
  ext j k
  fin_cases i <;> cases b <;> fin_cases j <;> fin_cases k <;>
    simp [R, ev, P, giro, giroX, giroZ, Real.cos_neg, Real.sin_neg, hc', hs', hu', map_ofNat]

/-- **Num meio-ângulo transcendental, nenhuma palavra reduzida não vazia dá a identidade.** -/
theorem nao_volta_se_transcendente (t : ℝ) (ht : Transcendental ℤ t) (w : List Letra) (hw : w ≠ [])
    (hred : FreeGroup.IsReduced w) : (w.map (R t)).prod ≠ 1 := by
  intro h1
  have hk : ∀ x : ℝ, (1 + x ^ 2) ≠ 0 := fun x => by positivity
  have hQt : ev t (w.map P).prod = ev t (Matrix.diagonal fun _ => (1 + X ^ 2 : ℤ[X]) ^ w.length) := by
    rw [ev_diag]
    rw [prod_R] at h1
    calc ev t (w.map P).prod
        = (1 + t ^ 2) ^ w.length • ((1 + t ^ 2)⁻¹ ^ w.length • ev t (w.map P).prod) := by
          rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (hk t), one_pow, one_smul]
      _ = (1 + t ^ 2) ^ w.length • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [h1]
      _ = Matrix.diagonal fun _ => (1 + t ^ 2) ^ w.length := by
          rw [← Matrix.diagonal_one, smul_diag]; simp
  have hQ : (w.map P).prod = Matrix.diagonal fun _ => (1 + X ^ 2 : ℤ[X]) ^ w.length := by
    refine Matrix.ext fun i j => ?_
    have hij := congrFun (congrFun hQt i) j
    simp only [ev, RingHom.mapMatrix_apply, Matrix.map_apply] at hij
    exact sub_eq_zero.mp ((transcendental_iff.mp ht) _ (by rw [map_sub]; exact sub_eq_zero.mpr hij))
  apply giros_nao_voltam w hw hred
  have h1c : 1 + Real.cos θBT ≠ 0 := by rw [cos_θBT]; norm_num
  have hR : w.map (giro θBT) = w.map (R (meio θBT)) :=
    List.map_congr_left fun ℓ _ => (R_meio θBT h1c ℓ).symm
  rw [hR, prod_R, hQ, ev_diag, smul_diag, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← mul_pow, inv_mul_cancel₀ (hk _), one_pow]

/-- **Todo giro de cosseno transcendental gera, com o seu par, um grupo livre** (os dois eixos perpendiculares). -/
theorem livre_se_cos_transcendental (θ : ℝ) (hc : Transcendental ℤ (Real.cos θ)) :
    Function.Injective (FreeGroup.lift (uGiro θ)) := by
  apply livre_se_nao_volta
  intro w hw hred
  have h1c : 1 + Real.cos θ ≠ 0 := by
    intro h
    apply hc
    have : Real.cos θ = -1 := by linarith
    rw [this]
    exact isAlgebraic_one.neg
  have ht : Transcendental ℤ (meio θ) := by
    intro ha
    apply hc
    rw [← meio_cos θ h1c]
    exact ((isAlgebraic_one.add (ha.pow 2)).inv).mul (isAlgebraic_one.sub (ha.pow 2))
  rw [show w.map (giro θ) = w.map (R (meio θ)) from List.map_congr_left fun ℓ _ => (R_meio θ h1c ℓ).symm]
  exact nao_volta_se_transcendente (meio θ) ht w hw hred

end Swierczkowski

#print axioms Swierczkowski.giros_nao_voltam
#print axioms Swierczkowski.swierczkowski
#print axioms Swierczkowski.livre_se_cos_transcendental
