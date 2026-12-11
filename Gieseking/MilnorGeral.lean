import Gieseking.TetraedroIdeal
import Gieseking.MaximoDeMilnor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Milnor geral: o setor, a montagem e a unicidade do máximo (laboratório, 10/12/2026)

**1. O setor de Milnor.** No semiespaço, com o volume dx·dy·dt/t³ (a 9b, A133), toma-se o prisma acima da semiesfera
unitária sobre uma base B do chão, dentro do disco. Para o triângulo isósceles com vértice no centro, eixo em x e ângulo
2δ no vértice (os outros dois vértices no círculo, em e^(±iδ)), o volume é **Λ(δ)**, a função de Lobachevsky (A110). É o
lema de Milnor (Milnor, 1982; Thurston, *The geometry and topology of 3-manifolds*, cap. 7).

**2. A montagem.** O giro do chão tem determinante 1 e não muda o volume; três setores girados que não se sobrepõem levam
um prisma de volume Λ(α) + Λ(β) + Λ(γ). Para o triângulo agudo inscrito de ângulos α, β, γ, os três setores consecutivos
não se sobrepõem (provado: cada um fica de um lado da reta da sua borda), e daí **Milnor geral**: o tetraedro ideal com
vértice em ∞ sobre esse triângulo tem volume Λ(α) + Λ(β) + Λ(γ). Fica de fora: que a união dos três setores seja o
triângulo (menos três raios) é geometria clássica, não conferida aqui; e os triângulos obtusos, em que o centro fica fora
do triângulo e um dos pedaços entra com sinal trocado. As duas pontas foram fechadas depois, em `TriangulosDeMilnor.lean`
(A142): `milnor` vale para todo triângulo inscrito, enunciado no próprio triângulo.

A conta é a da 9b, com o triângulo trocado: na altura, 1/(2(1 − x² − y²)); na largura, de −x·tg δ a x·tg δ,
(ln(c + Y) − ln(c − Y))/(2c), com c = √(1 − x²) e Y = x·tg δ; no comprimento, com x = cos θ, θ de δ a π/2, c ± Y =
sen(θ ± δ)/cos δ, e a fatia vira ½·[ln(2·sen(θ + δ)) − ln(2·sen(θ − δ))]. A integral dá ½·[Λ(2δ) − Λ(π/2 + δ) + Λ(π/2 − δ)],
que é Λ(δ) pela duplicação e pela periodicidade da Clausen.

**3. A unicidade do máximo** (o item 1 da tríade, A85, do lado da conta): se α, β, γ ≥ 0, α + β + γ = π e
Λ(α) + Λ(β) + Λ(γ) = G, então α = β = γ = π/3. A A138 provou a desigualdade; aqui, o caso de igualdade, pela concavidade
estrita de Λ em [0, π/2] e pelo pico único do G (A109).
-/

open MeasureTheory Set Real
open scoped ENNReal
open BibliotecaDoG (Cl2 Cl2_continua Cl2_duplicacao Cl2_periodo Cl2_neg)
open SerieDoTres (G)
open IntegralDaCorda (lobachevsky lobachevsky_e_Clausen derivada_lobachevsky soma_de_Milnor_regular)

namespace MilnorGeral

/-! ## O prisma sobre uma base -/

/-- A densidade do volume hiperbólico; o ponto é ((x, y), t), com t a altura. -/
noncomputable def dens (q : (ℝ × ℝ) × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / q.2 ^ 3)

/-- O volume hiperbólico de um conjunto do semiespaço. -/
noncomputable def volH (S : Set ((ℝ × ℝ) × ℝ)) : ℝ≥0∞ := ∫⁻ q in S, dens q

/-- O prisma acima da semiesfera unitária, sobre a base B do chão. -/
def prisma (B : Set (ℝ × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  {q | 0 < q.2 ∧ q.1 ∈ B ∧ 1 ≤ q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2}

/-- A densidade no chão, depois de integrar na altura: 1/(2(1 − x² − y²)). -/
noncomputable def rho (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * (1 - p.1 ^ 2 - p.2 ^ 2)))

lemma mdens : Measurable dens := by
  unfold dens
  exact ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3))

lemma mrho : Measurable rho := by
  unfold rho
  exact ENNReal.measurable_ofReal.comp (measurable_const.div ((by fun_prop : Continuous fun p : ℝ × ℝ =>
    2 * (1 - p.1 ^ 2 - p.2 ^ 2)).measurable))

lemma mprisma (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) : MeasurableSet (prisma B) := by
  have h : prisma B = {q : (ℝ × ℝ) × ℝ | 0 < q.2} ∩ ((Prod.fst ⁻¹' B) ∩
      {q | 1 ≤ q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2}) := Set.ext fun _ => Iff.rfl
  rw [h]
  exact (measurableSet_lt measurable_const measurable_snd).inter ((hB.preimage measurable_fst).inter
    (measurableSet_le measurable_const (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
      q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2).measurable))

/-- **O volume do prisma é a integral, no chão, de 1/(2(1 − x² − y²))**, para uma base dentro do disco. -/
theorem volume_prisma (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hd : ∀ p ∈ B, p.1 ^ 2 + p.2 ^ 2 < 1) :
    volH (prisma B) = ∫⁻ p in B, rho p := by
  unfold volH
  rw [← lintegral_indicator (mprisma B hB), Measure.volume_eq_prod,
    lintegral_prod _ (mdens.indicator (mprisma B hB)).aemeasurable, ← lintegral_indicator hB]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ B
  · rw [indicator_of_mem hp]
    have hs : 0 < 1 - p.1 ^ 2 - p.2 ^ 2 := by linarith [hd p hp]
    set a := √(1 - p.1 ^ 2 - p.2 ^ 2) with hadef
    have ha0 : 0 < a := Real.sqrt_pos.mpr hs
    have ha2 : a ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 := Real.sq_sqrt hs.le
    have e : (fun t => (prisma B).indicator dens (p, t)) = (Ici a).indicator fun t => ENNReal.ofReal (1 / t ^ 3) := by
      funext t
      by_cases ht : a ≤ t
      · have ht0 : 0 < t := ha0.trans_le ht
        have hmem : (p, t) ∈ prisma B := ⟨ht0, hp, by nlinarith [mul_self_le_mul_self ha0.le ht]⟩
        rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr ht)]
        rfl
      · have hnot : (p, t) ∉ prisma B := by
          rintro ⟨ht0, -, hxyt⟩
          apply ht
          nlinarith
        rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa using ht)]
    rw [e, lintegral_indicator measurableSet_Ici, TetraedroIdeal.cauda a ha0, ha2]
    rfl
  · rw [indicator_of_notMem hp]
    have e : (fun t => (prisma B).indicator dens (p, t)) = fun _ => 0 := by
      funext t
      exact indicator_of_notMem (fun (hm : (p, t) ∈ prisma B) => hp hm.2.1) _
    rw [e, lintegral_zero]

/-! ## O setor de Milnor -/

/-- O setor: o triângulo isósceles com vértice no centro, eixo em x e ângulo 2δ no vértice (sem a borda). -/
def setor (δ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < Real.cos δ ∧ |p.2| * Real.cos δ < p.1 * Real.sin δ}

lemma msetor (δ : ℝ) : MeasurableSet (setor δ) := by
  have h : setor δ = {p : ℝ × ℝ | 0 < p.1} ∩ ({p | p.1 < Real.cos δ} ∩
      {p | |p.2| * Real.cos δ < p.1 * Real.sin δ}) := Set.ext fun _ => Iff.rfl
  rw [h]
  exact (measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2| * Real.cos δ).measurable
      (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 * Real.sin δ).measurable))

lemma setor_no_disco (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (p : ℝ × ℝ) (hp : p ∈ setor δ) :
    p.1 ^ 2 + p.2 ^ 2 < 1 := by
  obtain ⟨hx0, hx1, hy⟩ := hp
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq δ
  -- |y|·cos δ < x·sen δ, logo (y² + x²)·cos²δ < x²·(sen²δ + cos²δ) = x² < cos²δ
  have hy2 : (|p.2| * Real.cos δ) ^ 2 < (p.1 * Real.sin δ) ^ 2 := by
    have := abs_nonneg p.2
    exact pow_lt_pow_left₀ hy (by positivity) (by norm_num)
  have hx2 : p.1 ^ 2 < Real.cos δ ^ 2 := pow_lt_pow_left₀ hx1 hx0.le (by norm_num)
  have hyy : (|p.2| * Real.cos δ) ^ 2 = p.2 ^ 2 * Real.cos δ ^ 2 := by rw [mul_pow, sq_abs]
  rw [hyy] at hy2
  have key : (p.1 ^ 2 + p.2 ^ 2) * Real.cos δ ^ 2 < Real.cos δ ^ 2 := by nlinarith
  have hc2 : 0 < Real.cos δ ^ 2 := by positivity
  nlinarith

/-- A fatia de largura do setor em x: (ln(c + Y) − ln(c − Y))/(2c), com c = √(1 − x²) e Y = x·sen δ/cos δ. -/
noncomputable def K (δ x : ℝ) : ℝ :=
  (Real.log (√(1 - x ^ 2) + x * Real.sin δ / Real.cos δ) - Real.log (√(1 - x ^ 2) - x * Real.sin δ / Real.cos δ)) /
    (2 * √(1 - x ^ 2))

lemma fatia_y (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (x : ℝ) (hx : x ∈ Ioo 0 (Real.cos δ)) :
    ∫⁻ y, (setor δ).indicator rho (x, y) = ENNReal.ofReal (K δ x) := by
  obtain ⟨hx0, hx1⟩ := hx
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  unfold K
  set Y := x * Real.sin δ / Real.cos δ with hYdef
  have hY0 : 0 < Y := by positivity
  have hmem : ∀ y, (x, y) ∈ setor δ ↔ y ∈ Ioo (-Y) Y := by
    intro y
    simp only [setor, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨-, -, h⟩
      have : |y| < Y := by
        rw [hYdef, lt_div_iff₀ hc]
        exact h
      exact abs_lt.mp this
    · intro h
      refine ⟨hx0, hx1, ?_⟩
      have : |y| < Y := abs_lt.mpr h
      rw [hYdef, lt_div_iff₀ hc] at this
      exact this
  have hdisco : ∀ y, y ∈ Ioo (-Y) Y → 0 < 1 - x ^ 2 - y ^ 2 := by
    intro y hy
    have := setor_no_disco δ h0 h1 (x, y) ((hmem y).mpr hy)
    simp only at this
    linarith
  have e : (fun y => (setor δ).indicator rho (x, y)) =
      (Ioo (-Y) Y).indicator fun y => ENNReal.ofReal (1 / (2 * (1 - x ^ 2 - y ^ 2))) := by
    funext y
    by_cases hy : y ∈ Ioo (-Y) Y
    · rw [indicator_of_mem ((hmem y).mpr hy), indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (fun h => hy ((hmem y).mp h)), indicator_of_notMem hy]
  -- o fecho do intervalo ainda fica dentro do disco
  have hYc : Y ^ 2 < 1 - x ^ 2 := by
    have hlim : ∀ y, y ∈ Ioo (-Y) Y → y ^ 2 < 1 - x ^ 2 := fun y hy => by linarith [hdisco y hy]
    -- Y² = x²·tg²δ < 1 − x², porque x < cos δ
    have hsc := Real.sin_sq_add_cos_sq δ
    have hx2 : x ^ 2 < Real.cos δ ^ 2 := pow_lt_pow_left₀ hx1 hx0.le (by norm_num)
    have hY2 : Y ^ 2 * Real.cos δ ^ 2 = x ^ 2 * Real.sin δ ^ 2 := by
      rw [hYdef]
      field_simp
    have hc2 : 0 < Real.cos δ ^ 2 := by positivity
    nlinarith
  have hpos : ∀ y ∈ Icc (-Y) Y, 0 < 1 - x ^ 2 - y ^ 2 := by
    intro y hy
    have : y ^ 2 ≤ Y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2
    linarith
  have hden : Continuous fun y : ℝ => 2 * (1 - x ^ 2 - y ^ 2) := by fun_prop
  have hcont : ContinuousOn (fun y => 1 / (2 * (1 - x ^ 2 - y ^ 2))) (Icc (-Y) Y) :=
    ContinuousOn.div continuousOn_const hden.continuousOn fun y hy => (mul_pos two_pos (hpos y hy)).ne'
  rw [e, lintegral_indicator measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy =>
        (one_div_pos.mpr (mul_pos two_pos (hpos y hy))).le))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  set c := √(1 - x ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hYlt : Y < c := by nlinarith
  have hcont' : ContinuousOn (fun y => 1 / (2 * (1 - x ^ 2 - y ^ 2))) (uIcc (-Y) Y) := by
    rw [uIcc_of_le (by linarith)]
    exact hcont
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => (Real.log (c + y) - Real.log (c - y)) / (4 * c)) (fun y hy => ?_) hcont'.intervalIntegrable]
  · simp only [sub_neg_eq_add, ← sub_eq_add_neg]
    have : c ≠ 0 := hc0.ne'
    field_simp
    ring
  · rw [uIcc_of_le (by linarith)] at hy
    have h1' : 0 < c + y := by linarith [hy.1]
    have h2' : 0 < c - y := by linarith [hy.2]
    have hd := ((((hasDerivAt_id' y).const_add c).log h1'.ne').sub
      (((hasDerivAt_id' y).const_sub c).log h2'.ne')).div_const (4 * c)
    convert hd using 1
    have hfac : 1 - x ^ 2 - y ^ 2 = (c + y) * (c - y) := by
      rw [← hc2]
      ring
    rw [hfac]
    field_simp
    ring

/-- Na variável θ (x = cos θ): |dx/dθ|·K(cos θ) = ½·[ln(2·sen(θ + δ)) − ln(2·sen(θ − δ))]. -/
lemma chave (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (θ : ℝ) (hθ : θ ∈ Ioo δ (π / 2)) :
    |-Real.sin θ| * K δ (Real.cos θ) =
      (Real.log (2 * Real.sin (θ + δ)) - Real.log (2 * Real.sin (θ - δ))) / 2 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA : 0 < Real.sin (θ + δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hB : 0 < Real.sin (θ - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsq : √(1 - Real.cos θ ^ 2) = Real.sin θ := by
    rw [← Real.sin_sq, Real.sqrt_sq hsθ.le]
  have hplus : Real.sin θ + Real.cos θ * Real.sin δ / Real.cos δ = Real.sin (θ + δ) / Real.cos δ := by
    rw [Real.sin_add]
    field_simp
  have hminus : Real.sin θ - Real.cos θ * Real.sin δ / Real.cos δ = Real.sin (θ - δ) / Real.cos δ := by
    rw [Real.sin_sub]
    field_simp
  unfold K
  rw [hsq, hplus, hminus, Real.log_div hA.ne' hc.ne', Real.log_div hB.ne' hc.ne',
    Real.log_mul two_ne_zero hA.ne', Real.log_mul two_ne_zero hB.ne', abs_neg, abs_of_pos hsθ]
  field_simp
  ring

lemma fatia_positiva (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (θ : ℝ) (hθ : θ ∈ Ioo δ (π / 2)) :
    0 ≤ (Real.log (2 * Real.sin (θ + δ)) - Real.log (2 * Real.sin (θ - δ))) / 2 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have hpi := Real.pi_pos
  have hB : 0 < Real.sin (θ - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hle : Real.sin (θ - δ) ≤ Real.sin (θ + δ) := by
    rw [Real.sin_add, Real.sin_sub]
    nlinarith
  have := Real.log_le_log (by positivity) (by linarith : 2 * Real.sin (θ - δ) ≤ 2 * Real.sin (θ + δ))
  linarith

lemma integravel_mais (δ : ℝ) :
    IntervalIntegrable (fun θ => Real.log (2 * Real.sin (θ + δ))) volume δ (π / 2) := by
  have han : AnalyticOnNhd ℝ (fun θ : ℝ => 2 * Real.sin (θ + δ)) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

lemma integravel_menos (δ : ℝ) :
    IntervalIntegrable (fun θ => Real.log (2 * Real.sin (θ - δ))) volume δ (π / 2) := by
  have han : AnalyticOnNhd ℝ (fun θ : ℝ => 2 * Real.sin (θ - δ)) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

/-- A conta de uma variável: ∫_δ^(π/2) ½·[ln(2·sen(θ + δ)) − ln(2·sen(θ − δ))] dθ = Λ(δ). -/
lemma integral_do_setor (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    ∫ θ in δ..π / 2, (Real.log (2 * Real.sin (θ + δ)) - Real.log (2 * Real.sin (θ - δ))) / 2 = lobachevsky δ := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (integravel_mais δ) (integravel_menos δ),
    intervalIntegral.integral_comp_add_right (fun t => Real.log (2 * Real.sin t)) δ,
    intervalIntegral.integral_comp_sub_right (fun t => Real.log (2 * Real.sin t)) δ, sub_self,
    ← intervalIntegral.integral_interval_sub_left (TetraedroIdeal.integravel_log_seno 0 (π / 2 + δ))
      (TetraedroIdeal.integravel_log_seno 0 (δ + δ)),
    TetraedroIdeal.log_seno_integral, TetraedroIdeal.log_seno_integral, TetraedroIdeal.log_seno_integral,
    lobachevsky_e_Clausen (π / 2 + δ) (by linarith) (by linarith),
    lobachevsky_e_Clausen (δ + δ) (by linarith) (by linarith),
    lobachevsky_e_Clausen (π / 2 - δ) (by linarith) (by linarith),
    lobachevsky_e_Clausen δ h0.le (by linarith)]
  have hper : Cl2 (2 * (π / 2 + δ)) = -Cl2 (π - 2 * δ) := by
    rw [show 2 * (π / 2 + δ) = (2 * δ - π) + 2 * π by ring, Cl2_periodo,
      show 2 * δ - π = -(π - 2 * δ) by ring, Cl2_neg]
  have hdup : Cl2 (2 * (δ + δ)) = 2 * Cl2 (2 * δ) - 2 * Cl2 (π - 2 * δ) := by
    rw [show 2 * (δ + δ) = 2 * (2 * δ) by ring, Cl2_duplicacao]
  rw [hper, hdup, show 2 * (π / 2 - δ) = π - 2 * δ by ring]
  ring

lemma imagem_cos (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    Real.cos '' Ioo δ (π / 2) = Ioo 0 (Real.cos δ) := by
  have hpi := Real.pi_pos
  ext x
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    constructor
    · rw [← Real.cos_pi_div_two]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hθ1
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (by linarith) hθ0
  · rintro ⟨hx0, hx1⟩
    have hx1' : x < 1 := lt_of_lt_of_le hx1 (Real.cos_le_one δ)
    refine ⟨Real.arccos x, ⟨?_, ?_⟩, Real.cos_arccos (by linarith) hx1'.le⟩
    · have := Real.arccos_lt_arccos (by linarith [Real.neg_one_le_cos δ]) hx1 (Real.cos_le_one δ)
      rwa [Real.arccos_cos h0.le (by linarith)] at this
    · have := Real.arccos_lt_arccos (by linarith) hx0 hx1'.le
      rwa [Real.arccos_zero] at this

/-- **O setor de Milnor: o volume sobre o setor de ângulo 2δ no centro é Λ(δ)** (o passo central da prova de Milnor: duas
metades, os triângulos retângulos com ângulo δ no centro, de ½·Λ(δ) cada). -/
theorem volume_do_setor (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    volH (prisma (setor δ)) = ENNReal.ofReal (lobachevsky δ) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  rw [volume_prisma _ (msetor δ) (setor_no_disco δ h0 h1), ← lintegral_indicator (msetor δ),
    Measure.volume_eq_prod, lintegral_prod _ (mrho.indicator (msetor δ)).aemeasurable]
  set F : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, (setor δ).indicator rho (x, y) with hF
  have hsup : F = (Ioo 0 (Real.cos δ)).indicator F := by
    funext x
    by_cases hx : x ∈ Ioo 0 (Real.cos δ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h0' : ∀ y, (setor δ).indicator rho (x, y) = 0 := fun y =>
        indicator_of_notMem (fun (hm : (x, y) ∈ setor δ) => hx ⟨hm.1, hm.2.1⟩) _
      simp only [hF, h0', lintegral_zero]
  rw [hsup, lintegral_indicator measurableSet_Ioo,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun x => ENNReal.ofReal (K δ x)) fun x hx => fatia_y δ h0 h1 x hx,
    ← imagem_cos δ h0 h1,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc h0.le (by linarith)))),
    setLIntegral_congr_fun measurableSet_Ioo
      (g := fun θ => ENNReal.ofReal ((Real.log (2 * Real.sin (θ + δ)) - Real.log (2 * Real.sin (θ - δ))) / 2))
      fun θ hθ => by rw [← ENNReal.ofReal_mul (abs_nonneg _), chave δ h0 h1 θ hθ],
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
        (((integravel_mais δ).sub (integravel_menos δ)).div_const 2))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ (fatia_positiva δ h0 h1))),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), integral_do_setor δ h0 h1]

/-- Conferência: três setores de ângulo 2π/3 somam 3·Λ(π/3) = G, o volume da 9b. -/
theorem tres_setores_regulares : 3 * lobachevsky (π / 3) = G := soma_de_Milnor_regular

/-! ## A unicidade do máximo -/

lemma lob_eq_meio_G (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) (h : lobachevsky θ = G / 2) : θ = π / 6 := by
  have hpi := Real.pi_pos
  rw [lobachevsky_e_Clausen θ h0 h1] at h
  have := PicoDoG.pico_unico (2 * θ) (by linarith) (by linarith) (by linarith)
  linarith

/-- Λ é estritamente côncava em [0, π/2]. -/
lemma estritamente_concava : StrictConcaveOn ℝ (Icc 0 (π / 2)) lobachevsky := by
  have hpi := Real.pi_pos
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
    (MaximoDeMilnor.lob_continua.mono (Icc_subset_Icc le_rfl (by linarith))) ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(derivada_lobachevsky x hx.1 (by linarith [hx.2])).deriv,
    (derivada_lobachevsky y hy.1 (by linarith [hy.2])).deriv]
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
  have hs : Real.sin x < Real.sin y :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1]) hy.2.le hxy
  have := Real.log_lt_log (by positivity) (by linarith : 2 * Real.sin x < 2 * Real.sin y)
  linarith

/-- **A unicidade do máximo**: se a soma de Milnor vale G, os três ângulos são π/3. É sobre a função Λ; para os
tetraedros, a fórmula de Milnor está provada neste arquivo só no caso agudo. -/
theorem maximo_unico (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = π)
    (hG : lobachevsky α + lobachevsky β + lobachevsky γ = G) : α = π / 3 ∧ β = π / 3 ∧ γ = π / 3 := by
  have hpi := Real.pi_pos
  have hG3 := soma_de_Milnor_regular
  have hGpos := PicoDoG.G_positivo
  have hle := MaximoDeMilnor.lob_le
  have hnp := MaximoDeMilnor.lob_nonpos
  -- Λ(2π/3) = −G/3 < 0
  have h23 : lobachevsky (2 * π / 3) = -(G / 3) := by
    rw [lobachevsky_e_Clausen _ (by positivity) (by linarith), show 2 * (2 * π / 3) = 4 * π / 3 by ring,
      BibliotecaDoG.Cl2_duzentos_e_quarenta]
    ring
  by_cases hagudo : α ≤ π / 2 ∧ β ≤ π / 2 ∧ γ ≤ π / 2
  · obtain ⟨ha, hb, hc⟩ := hagudo
    have hsc := estritamente_concava
    have hmα : α ∈ Icc 0 (π / 2) := ⟨hα, ha⟩
    have hmβ : β ∈ Icc 0 (π / 2) := ⟨hβ, hb⟩
    have hmγ : γ ∈ Icc 0 (π / 2) := ⟨hγ, hc⟩
    have hm : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β ∈ Icc 0 (π / 2) := by
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> linarith
    have hpt : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β) + (1 / 3 : ℝ) • γ = π / 3 := by
      simp only [smul_eq_mul]
      linarith
    -- os dois passos de Jensen, cada um com igualdade só se os pontos coincidem
    have hab : α = β := by
      by_contra hne
      have s1 := hsc.2 hmα hmβ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have s2 := hsc.concaveOn.2 hm hmγ (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      rw [hpt] at s2
      simp only [smul_eq_mul] at s1 s2
      linarith
    have hmg : (1 / 2 : ℝ) • α + (1 / 2 : ℝ) • β = γ := by
      by_contra hne
      have s1 := hsc.concaveOn.2 hmα hmβ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have s2 := hsc.2 hm hmγ hne (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
      rw [hpt] at s2
      simp only [smul_eq_mul] at s1 s2
      linarith
    simp only [smul_eq_mul] at hmg
    refine ⟨by linarith, by linarith, by linarith⟩
  · exfalso
    -- um ângulo obtuso: igualdade pede Λ = G/2 nos outros dois, logo π/6 e π/6, e o obtuso seria 2π/3
    by_cases ha : π / 2 < α
    · have e1 := hnp α ha.le (by linarith)
      have e2 := hle β hβ (by linarith)
      have e3 := hle γ hγ (by linarith)
      have hb6 := lob_eq_meio_G β hβ (by linarith) (by linarith)
      have hc6 := lob_eq_meio_G γ hγ (by linarith) (by linarith)
      have : α = 2 * π / 3 := by linarith
      rw [this, h23] at hG
      linarith
    · by_cases hb : π / 2 < β
      · have e1 := hnp β hb.le (by linarith)
        have e2 := hle α hα (by linarith)
        have e3 := hle γ hγ (by linarith)
        have ha6 := lob_eq_meio_G α hα (by linarith) (by linarith)
        have hc6 := lob_eq_meio_G γ hγ (by linarith) (by linarith)
        have : β = 2 * π / 3 := by linarith
        rw [this, h23] at hG
        linarith
      · have hc : π / 2 < γ := by
          by_contra hc
          exact hagudo ⟨not_lt.mp ha, not_lt.mp hb, not_lt.mp hc⟩
        have e1 := hnp γ hc.le (by linarith)
        have e2 := hle α hα (by linarith)
        have e3 := hle β hβ (by linarith)
        have ha6 := lob_eq_meio_G α hα (by linarith) (by linarith)
        have hb6 := lob_eq_meio_G β hβ (by linarith) (by linarith)
        have : γ = 2 * π / 3 := by linarith
        rw [this, h23] at hG
        linarith

/-! ## A montagem: girar os setores e somar -/

/-- O giro de ângulo φ no chão, como mapa linear contínuo. -/
noncomputable def giro (φ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Real.cos φ • ContinuousLinearMap.fst ℝ ℝ ℝ - Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.sin φ • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma giro_apply (φ : ℝ) (p : ℝ × ℝ) :
    giro φ p = (Real.cos φ * p.1 - Real.sin φ * p.2, Real.sin φ * p.1 + Real.cos φ * p.2) := by
  simp [giro]

lemma giro_norma (φ : ℝ) (p : ℝ × ℝ) : (giro φ p).1 ^ 2 + (giro φ p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [giro_apply]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq φ

lemma giro_volta (φ : ℝ) (p : ℝ × ℝ) : giro (-φ) (giro φ p) = p := by
  rw [giro_apply, giro_apply, Real.cos_neg, Real.sin_neg]
  ext
  · simp only
    linear_combination p.1 * Real.sin_sq_add_cos_sq φ
  · simp only
    linear_combination p.2 * Real.sin_sq_add_cos_sq φ

lemma giro_injetivo (φ : ℝ) : Function.Injective (giro φ) := fun p q h => by
  rw [← giro_volta φ p, ← giro_volta φ q, h]

/-- O giro tem determinante 1. -/
lemma det_giro (φ : ℝ) : (giro φ).det = 1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, giro]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- O giro não muda as integrais no chão. -/
lemma lintegral_giro (φ : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in giro φ '' s, g p = ∫⁻ p in s, g (giro φ p) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _ => (giro φ).hasFDerivAt.hasFDerivWithinAt) (giro_injetivo φ).injOn g]
  simp [det_giro]

lemma imagem_giro (φ : ℝ) (s : Set (ℝ × ℝ)) : giro φ '' s = giro (-φ) ⁻¹' s := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [giro_volta] using hq
  · intro hp
    refine ⟨giro (-φ) p, hp, ?_⟩
    simpa using giro_volta (-φ) p

lemma mgiro (φ : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : MeasurableSet (giro φ '' s) := by
  rw [imagem_giro]
  exact hs.preimage (giro (-φ)).continuous.measurable

lemma rho_giro (φ : ℝ) (p : ℝ × ℝ) : rho (giro φ p) = rho p := by
  unfold rho
  rw [show 1 - (giro φ p).1 ^ 2 - (giro φ p).2 ^ 2 = 1 - p.1 ^ 2 - p.2 ^ 2 by linarith [giro_norma φ p]]

/-- A integral no setor girado é Λ(δ), como no setor. -/
lemma integral_setor_girado (φ δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    ∫⁻ p in giro φ '' setor δ, rho p = ENNReal.ofReal (lobachevsky δ) := by
  rw [lintegral_giro φ _ (msetor δ), lintegral_congr fun p => rho_giro φ p,
    ← volume_prisma _ (msetor δ) (setor_no_disco δ h0 h1), volume_do_setor δ h0 h1]

lemma lob_nonneg (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) : 0 ≤ lobachevsky δ := by
  rw [lobachevsky_e_Clausen δ h0.le (by linarith [Real.pi_pos])]
  have := (PicoDoG.meia_volta (2 * δ) (by linarith) (by linarith)).1
  linarith

/-- **A montagem de Milnor**: três setores girados, de ângulos 2α, 2β e 2γ no centro, que não se sobrepõem, levam um
prisma de volume Λ(α) + Λ(β) + Λ(γ). Quando os giros são consecutivos e α + β + γ = π (com os três agudos), os três
setores ladrilham o triângulo inscrito de ângulos α, β, γ. Aqui os giros são quaisquer; basta que os setores não se
sobreponham (o que o `milnor_agudo` prova na configuração do triângulo). Que a união seja o triângulo inscrito está em `TriangulosDeMilnor.lean`. -/
theorem milnor_montado (α β γ φ₁ φ₂ φ₃ : ℝ) (hα : 0 < α) (hα' : α < π / 2) (hβ : 0 < β) (hβ' : β < π / 2)
    (hγ : 0 < γ) (hγ' : γ < π / 2)
    (h12 : Disjoint (giro φ₁ '' setor α) (giro φ₂ '' setor β))
    (h3 : Disjoint (giro φ₁ '' setor α ∪ giro φ₂ '' setor β) (giro φ₃ '' setor γ)) :
    volH (prisma (giro φ₁ '' setor α ∪ giro φ₂ '' setor β ∪ giro φ₃ '' setor γ)) =
      ENNReal.ofReal (lobachevsky α + lobachevsky β + lobachevsky γ) := by
  have m1 := mgiro φ₁ _ (msetor α)
  have m2 := mgiro φ₂ _ (msetor β)
  have m3 := mgiro φ₃ _ (msetor γ)
  have hdisco : ∀ p ∈ giro φ₁ '' setor α ∪ giro φ₂ '' setor β ∪ giro φ₃ '' setor γ, p.1 ^ 2 + p.2 ^ 2 < 1 := by
    rintro p ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) <;> rw [giro_norma]
    · exact setor_no_disco α hα hα' q hq
    · exact setor_no_disco β hβ hβ' q hq
    · exact setor_no_disco γ hγ hγ' q hq
  rw [volume_prisma _ ((m1.union m2).union m3) hdisco, lintegral_union m3 h3, lintegral_union m2 h12,
    integral_setor_girado φ₁ α hα hα', integral_setor_girado φ₂ β hβ hβ', integral_setor_girado φ₃ γ hγ hγ',
    ← ENNReal.ofReal_add (lob_nonneg α hα hα') (lob_nonneg β hβ hβ'),
    ← ENNReal.ofReal_add (add_nonneg (lob_nonneg α hα hα') (lob_nonneg β hβ hβ')) (lob_nonneg γ hγ hγ')]

/-- Um setor girado fica do lado positivo da reta da sua borda anti-horária (no ângulo φ + δ). -/
lemma lado_mais (φ δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (p : ℝ × ℝ) (hp : p ∈ giro φ '' setor δ) :
    0 < p.1 * Real.sin (φ + δ) - p.2 * Real.cos (φ + δ) := by
  obtain ⟨q, ⟨-, -, hq⟩, rfl⟩ := hp
  have hc : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).le
  have hq' : q.2 * Real.cos δ < q.1 * Real.sin δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self q.2) hc) hq
  have e : (giro φ q).1 * Real.sin (φ + δ) - (giro φ q).2 * Real.cos (φ + δ) =
      q.1 * Real.sin δ - q.2 * Real.cos δ := by
    rw [giro_apply, Real.sin_add, Real.cos_add]
    linear_combination (q.1 * Real.sin δ - q.2 * Real.cos δ) * Real.sin_sq_add_cos_sq φ
  rw [e]
  linarith

/-- E do lado negativo da reta da sua borda horária (no ângulo φ − δ). -/
lemma lado_menos (φ δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) (p : ℝ × ℝ) (hp : p ∈ giro φ '' setor δ) :
    p.1 * Real.sin (φ - δ) - p.2 * Real.cos (φ - δ) < 0 := by
  obtain ⟨q, ⟨-, -, hq⟩, rfl⟩ := hp
  have hc : 0 ≤ Real.cos δ := (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).le
  have hq' : -q.2 * Real.cos δ < q.1 * Real.sin δ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs q.2) hc) hq
  have e : (giro φ q).1 * Real.sin (φ - δ) - (giro φ q).2 * Real.cos (φ - δ) =
      -(q.1 * Real.sin δ + q.2 * Real.cos δ) := by
    rw [giro_apply, Real.sin_sub, Real.cos_sub]
    linear_combination (-(q.1 * Real.sin δ + q.2 * Real.cos δ)) * Real.sin_sq_add_cos_sq φ
  rw [e]
  linarith

/-- **Milnor para um triângulo agudo**: o tetraedro ideal com vértice em ∞ sobre o triângulo inscrito no círculo
unitário, de ângulos α, β, γ (agudos, α + β + γ = π), tem volume Λ(α) + Λ(β) + Λ(γ). A base é a união dos três setores
consecutivos, de ângulos 2α, 2β e 2γ no centro, com vértices no círculo em e^(−iα), e^(iα), e^(i(α + 2β)) e de volta em
e^(i(2π − α)) = e^(−iα); o ângulo α fica no vértice e^(i(α + 2β)), o β em e^(−iα) e o γ em e^(iα). Que essa união seja o
interior do triângulo menos os três raios do centro aos vértices (isto é, o triângulo a menos de medida nula) é geometria
clássica, não conferida neste arquivo (está em `TriangulosDeMilnor.lean`, A142). Que os três setores não se sobrepõem
está provado. Ficam de fora aqui o caso obtuso e o reto (feitos em
`TriangulosDeMilnor.lean`): neles o setor do ângulo ≥ π/2 do Lean é vazio, e na fórmula de Milnor esse ângulo entra com Λ negativo. Como na 9b, o volume
dx·dy·dt/t³ e o prisma como tetraedro (de ângulos diedrais α, β, γ) são tomados por definição. -/
theorem milnor_agudo (α β γ : ℝ) (hα : 0 < α) (hα' : α < π / 2) (hβ : 0 < β) (hβ' : β < π / 2)
    (hγ : 0 < γ) (hγ' : γ < π / 2) (h : α + β + γ = π) :
    volH (prisma (giro 0 '' setor α ∪ giro (α + β) '' setor β ∪ giro (α + 2 * β + γ) '' setor γ)) =
      ENNReal.ofReal (lobachevsky α + lobachevsky β + lobachevsky γ) := by
  refine milnor_montado α β γ 0 (α + β) (α + 2 * β + γ) hα hα' hβ hβ' hγ hγ' ?_ ?_
  · refine Set.disjoint_left.mpr fun p h1 h2 => ?_
    have a := lado_mais 0 α hα hα' p h1
    have b := lado_menos (α + β) β hβ hβ' p h2
    rw [show α + β - β = 0 + α by ring] at b
    linarith
  · refine Set.disjoint_left.mpr fun p h12 h3 => ?_
    rcases h12 with h1 | h2
    · have a := lado_menos 0 α hα hα' p h1
      have b := lado_mais (α + 2 * β + γ) γ hγ hγ' p h3
      rw [show α + 2 * β + γ + γ = (0 - α) + 2 * π by linarith, Real.sin_add_two_pi, Real.cos_add_two_pi] at b
      linarith
    · have a := lado_mais (α + β) β hβ hβ' p h2
      have b := lado_menos (α + 2 * β + γ) γ hγ hγ' p h3
      rw [show α + 2 * β + γ - γ = α + β + β by ring] at b
      linarith

/-- No regular, os três setores de ângulo 2π/3 dão G, o mesmo valor da 9b (o triângulo daqui é o da 9b girado de meia
volta, e o `volH` daqui, com o ponto ((x, y), t), é outro que o da 9b; só os números estão ligados no Lean). -/
theorem milnor_regular :
    volH (prisma (giro 0 '' setor (π / 3) ∪ giro (π / 3 + π / 3) '' setor (π / 3) ∪
      giro (π / 3 + 2 * (π / 3) + π / 3) '' setor (π / 3))) = ENNReal.ofReal G := by
  have hpi := Real.pi_pos
  rw [milnor_agudo (π / 3) (π / 3) (π / 3) (by positivity) (by linarith) (by positivity) (by linarith)
    (by positivity) (by linarith) (by ring), ← soma_de_Milnor_regular]
  ring_nf

end MilnorGeral

#print axioms MilnorGeral.volume_do_setor
#print axioms MilnorGeral.maximo_unico
#print axioms MilnorGeral.milnor_montado
#print axioms MilnorGeral.milnor_agudo
#print axioms MilnorGeral.milnor_regular
