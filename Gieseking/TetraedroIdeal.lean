import Gieseking.IntegralDaCorda
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Tactic

/-!
# O tetraedro ideal regular tem volume G (laboratório, 10/12/2026; a etapa 9b da biblioteca do G)

A etapa 9a
(`TrianguloIdeal.lean`, A102) deu o triângulo ideal de área π no plano hiperbólico do Mathlib. O Mathlib não tem o
espaço hiperbólico de três dimensões; aqui, dele, só o volume é feito na mão, no modelo do semiespaço:

* um ponto é (x, (y, t)), com t > 0 a altura, e o volume é dx·dy·dt/t³;
* o tetraedro ideal regular de vértices ∞, 1, e^(2πi/3) e e^(−2πi/3) é a região acima da semiesfera unitária,
  x² + y² + t² ≥ 1, dentro das três paredes verticais sobre o triângulo equilátero inscrito no círculo unitário,
  x ≥ −1/2 e |y| ≤ (1 − x)·√3/3 (as retas x = −1/2 e x ± √3·y = 1).

O Lean confere a integral. Que dx·dy·dt/t³ seja o volume da métrica hiperbólica (dx² + dy² + dt²)/t², que os planos
verticais e as semiesferas com centro no chão sejam os planos geodésicos, e que a região seja o tetraedro ideal regular
(os seis ângulos diedrais valem π/3: os três entre as paredes, que são os ângulos do triângulo, e os três entre cada
parede e a semiesfera) é geometria clássica, aqui tomada por definição. A métrica e as isometrias não estão no Lean.

**O teorema: o volume dele é G.** A conta, em três camadas:
1. na altura: ∫ dt/t³ de √(1 − x² − y²) até ∞ dá 1/(2(1 − x² − y²));
2. na largura: ∫ dy/(2(c² − y²)) de −Y a Y, com c = √(1 − x²) e Y = (1 − x)·√3/3, dá
   K(x) = (ln(c + Y) − ln(c − Y))/(2c);
3. no comprimento: com x = cos 2u, u de 0 a π/3, a fatia vira ln(2·sen(π/3 + u)) − ln(2·sen(π/3 − u)), e a integral
   dela é 2·Λ(π/3) − Λ(2π/3) = 2·(G/3) + G/3 = G, com a função de Lobachevsky da A110 (Λ(θ) = ½·Cl₂(2θ)).

O caminho integra o triângulo inteiro de uma vez, como uma cunha a partir do vértice 1, sem os seis pedaços e as
coordenadas polares do roteiro do laboratório. Corolário: o caso
regular da fórmula de Milnor, o volume é 3·Λ(π/3).
-/

open MeasureTheory Set Real
open scoped ENNReal
open SerieDoTres (G)

namespace TetraedroIdeal

/-! ## O espaço, o volume e o tetraedro -/

/-- A densidade do volume hiperbólico no semiespaço, 1/t³; o ponto é (x, (y, t)), com t a altura. -/
noncomputable def dens (p : ℝ × ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / p.2.2 ^ 3)

/-- O volume hiperbólico de um conjunto do semiespaço. -/
noncomputable def volH (S : Set (ℝ × ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ p in S, dens p

/-- O tetraedro ideal regular de vértices ∞, 1 e e^(±2πi/3): acima da semiesfera unitária, dentro das três paredes
verticais sobre o triângulo equilátero inscrito no círculo unitário. -/
def tetra : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ -1 / 2 ≤ p.1 ∧ |p.2.1| ≤ (1 - p.1) * √3 / 3 ∧ 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2}

lemma mtetra : MeasurableSet tetra := by
  have h : tetra = {p : ℝ × ℝ × ℝ | 0 < p.2.2} ∩ ({p | -1 / 2 ≤ p.1} ∩
      ({p | |p.2.1| ≤ (1 - p.1) * √3 / 3} ∩ {p | 1 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2})) :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  refine (measurableSet_lt measurable_const measurable_snd.snd).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le ?_ ?_).inter (measurableSet_le measurable_const ?_)))
  · exact (continuous_abs.comp (continuous_fst.comp continuous_snd)).measurable
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (1 - p.1) * √3 / 3).measurable
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2).measurable

lemma mdens : Measurable dens := by
  unfold dens
  exact ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.snd.pow_const 3))

/-! ## A primeira camada: a altura -/

/-- ∫ de a até ∞ de dt/t³ = 1/(2a²). -/
lemma cauda (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ici a, ENNReal.ofReal (1 / t ^ 3) = ENNReal.ofReal (1 / (2 * a ^ 2)) := by
  have heq : EqOn (fun t : ℝ => 1 / t ^ 3) (fun t => t ^ (-3 : ℝ)) (Ioi a) := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hint : IntegrableOn (fun t : ℝ => 1 / t ^ 3) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) ha).congr_fun heq.symm measurableSet_Ioi
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi a)] fun t : ℝ => 1 / t ^ 3 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => by
      have : 0 < t := ha.trans ht
      positivity)
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal hint hpos,
    setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg ha.le, Real.rpow_two]
  have : a ^ 2 ≠ 0 := by positivity
  field_simp

/-- A fatia vertical sobre (x, y), dentro do triângulo e do círculo: ∫ dt/t³ = 1/(2(1 − x² − y²)). -/
lemma fatia_t (x y : ℝ) (hx : -1 / 2 ≤ x) (hy : |y| ≤ (1 - x) * √3 / 3) (hs : 0 < 1 - x ^ 2 - y ^ 2) :
    ∫⁻ t, tetra.indicator dens (x, y, t) = ENNReal.ofReal (1 / (2 * (1 - x ^ 2 - y ^ 2))) := by
  set a := √(1 - x ^ 2 - y ^ 2) with hadef
  have ha0 : 0 < a := Real.sqrt_pos.mpr hs
  have ha2 : a ^ 2 = 1 - x ^ 2 - y ^ 2 := Real.sq_sqrt hs.le
  have e : (fun t => tetra.indicator dens (x, y, t)) = (Ici a).indicator fun t => ENNReal.ofReal (1 / t ^ 3) := by
    funext t
    by_cases ht : a ≤ t
    · have ht0 : 0 < t := ha0.trans_le ht
      have hmem : (x, y, t) ∈ tetra := ⟨ht0, hx, hy, by nlinarith [mul_self_le_mul_self ha0.le ht]⟩
      rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr ht)]
      rfl
    · have hnot : (x, y, t) ∉ tetra := by
        rintro ⟨ht0, -, -, hxyt⟩
        apply ht
        nlinarith
      rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa using ht)]
  rw [e, lintegral_indicator measurableSet_Ici, cauda a ha0, ha2]

/-- Fora do triângulo, a fatia vertical é vazia. -/
lemma fatia_t_fora (x y : ℝ) (h : ¬(-1 / 2 ≤ x ∧ |y| ≤ (1 - x) * √3 / 3)) :
    ∫⁻ t, tetra.indicator dens (x, y, t) = 0 := by
  have e : (fun t => tetra.indicator dens (x, y, t)) = fun _ => 0 := by
    funext t
    exact indicator_of_notMem (fun (hm : (x, y, t) ∈ tetra) => h ⟨hm.2.1, hm.2.2.1⟩) _
  rw [e, lintegral_zero]

/-! ## A segunda camada: a largura -/

/-- A fatia de largura em x: K(x) = (ln(c + Y) − ln(c − Y))/(2c), com c = √(1 − x²) e Y = (1 − x)·√3/3. -/
noncomputable def K (x : ℝ) : ℝ :=
  (Real.log (√(1 - x ^ 2) + (1 - x) * √3 / 3) - Real.log (√(1 - x ^ 2) - (1 - x) * √3 / 3)) / (2 * √(1 - x ^ 2))

lemma fatia_y (x : ℝ) (hx : x ∈ Ioo (-1 / 2 : ℝ) 1) :
    ∫⁻ y, ∫⁻ t, tetra.indicator dens (x, y, t) = ENNReal.ofReal (K x) := by
  obtain ⟨hx1, hx2⟩ := hx
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : (1 - x) ^ 2 / 3 < 1 - x ^ 2 := by nlinarith
  unfold K
  set Y := (1 - x) * √3 / 3 with hYdef
  have hY0 : 0 < Y := by
    rw [hYdef]
    have : 0 < 1 - x := by linarith
    positivity
  have hY2 : Y ^ 2 = (1 - x) ^ 2 / 3 := by
    rw [hYdef, div_pow, mul_pow, h33]
    ring
  have hpos : ∀ y, |y| ≤ Y → 0 < 1 - x ^ 2 - y ^ 2 := by
    intro y hy
    have hy2 : y ^ 2 ≤ Y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    nlinarith
  have e : (fun y => ∫⁻ t, tetra.indicator dens (x, y, t)) =
      (Icc (-Y) Y).indicator (fun y => ENNReal.ofReal (1 / (2 * (1 - x ^ 2 - y ^ 2)))) := by
    funext y
    by_cases hy : y ∈ Icc (-Y) Y
    · rw [indicator_of_mem hy]
      have hya : |y| ≤ Y := abs_le.mpr hy
      exact fatia_t x y (by linarith) hya (hpos y hya)
    · rw [indicator_of_notMem hy]
      exact fatia_t_fora x y (fun h => hy (abs_le.mp h.2))
  have hden : Continuous fun y : ℝ => 2 * (1 - x ^ 2 - y ^ 2) := by fun_prop
  have hcont : ContinuousOn (fun y => 1 / (2 * (1 - x ^ 2 - y ^ 2))) (Icc (-Y) Y) :=
    ContinuousOn.div continuousOn_const hden.continuousOn fun y hy =>
      (mul_pos two_pos (hpos y (abs_le.mpr hy))).ne'
  rw [e, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy =>
        (one_div_pos.mpr (mul_pos two_pos (hpos y (abs_le.mpr hy)))).le))]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  set c := √(1 - x ^ 2) with hcdef
  have hc2 : c ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hYc : Y < c := by nlinarith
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
    have h1 : 0 < c + y := by linarith [hy.1]
    have h2 : 0 < c - y := by linarith [hy.2]
    have hd := ((((hasDerivAt_id' y).const_add c).log h1.ne').sub
      (((hasDerivAt_id' y).const_sub c).log h2.ne')).div_const (4 * c)
    convert hd using 1
    have hfac : 1 - x ^ 2 - y ^ 2 = (c + y) * (c - y) := by
      rw [← hc2]
      ring
    rw [hfac]
    field_simp
    ring

/-! ## A terceira camada: o comprimento, com x = cos 2u -/

lemma cos_dois_pi_tercos : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma imagem_cos : (fun u : ℝ => Real.cos (2 * u)) '' Ioo 0 (π / 3) = Ioo (-1 / 2) 1 := by
  have hpi := Real.pi_pos
  ext x
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    constructor
    · rw [← cos_dois_pi_tercos]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  · rintro ⟨h1, h2⟩
    have hac : Real.arccos (-1 / 2) = 2 * π / 3 := by
      rw [← cos_dois_pi_tercos, Real.arccos_cos (by positivity) (by linarith)]
    refine ⟨Real.arccos x / 2, ⟨?_, ?_⟩, ?_⟩
    · have := Real.arccos_pos.mpr h2
      linarith
    · have := Real.arccos_lt_arccos (by norm_num) h1 h2.le
      rw [hac] at this
      linarith
    · rw [show 2 * (Real.arccos x / 2) = Real.arccos x by ring]
      exact Real.cos_arccos (by linarith) h2.le

lemma derivada (u : ℝ) : HasDerivAt (fun u : ℝ => Real.cos (2 * u)) (-Real.sin (2 * u) * (2 * 1)) u :=
  ((hasDerivAt_id' u).const_mul 2).cos

lemma injetiva : InjOn (fun u : ℝ => Real.cos (2 * u)) (Ioo 0 (π / 3)) := by
  have hpi := Real.pi_pos
  intro u hu v hv h
  have := Real.injOn_cos ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ h
  linarith

/-- A fatia, na variável u: |dx/du|·K(cos 2u) = ln(2·sen(π/3 + u)) − ln(2·sen(π/3 − u)). -/
lemma chave (u : ℝ) (hu : u ∈ Ioo 0 (π / 3)) :
    |-Real.sin (2 * u) * (2 * 1)| * K (Real.cos (2 * u)) =
      Real.log (2 * Real.sin (π / 3 + u)) - Real.log (2 * Real.sin (π / 3 - u)) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have h2s : 0 < Real.sin (2 * u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hA : 0 < Real.sin (π / 3 + u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hB : 0 < Real.sin (π / 3 - u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : √(1 - Real.cos (2 * u) ^ 2) = Real.sin (2 * u) := by
    rw [← Real.sin_sq, Real.sqrt_sq h2s.le]
  have hcos2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq u]
  have hplus : Real.sin (2 * u) + (1 - Real.cos (2 * u)) * √3 / 3 =
      (4 * Real.sin u * √3 / 3) * Real.sin (π / 3 + u) := by
    rw [hcos2, Real.sin_two_mul, Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
    linear_combination (-(2 / 3) * Real.sin u * Real.cos u) * h33
  have hminus : Real.sin (2 * u) - (1 - Real.cos (2 * u)) * √3 / 3 =
      (4 * Real.sin u * √3 / 3) * Real.sin (π / 3 - u) := by
    rw [hcos2, Real.sin_two_mul, Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    linear_combination (-(2 / 3) * Real.sin u * Real.cos u) * h33
  have hk : 0 < 4 * Real.sin u * √3 / 3 := by positivity
  unfold K
  rw [hsq, hplus, hminus, Real.log_mul hk.ne' hA.ne', Real.log_mul hk.ne' hB.ne',
    Real.log_mul two_ne_zero hA.ne', Real.log_mul two_ne_zero hB.ne', abs_of_neg (by nlinarith)]
  have : Real.sin (2 * u) ≠ 0 := h2s.ne'
  field_simp
  ring

lemma fatia_u_positiva (u : ℝ) (hu : u ∈ Ioo 0 (π / 3)) :
    0 ≤ Real.log (2 * Real.sin (π / 3 + u)) - Real.log (2 * Real.sin (π / 3 - u)) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hpi := Real.pi_pos
  have hB : 0 < Real.sin (π / 3 - u) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hle : Real.sin (π / 3 - u) ≤ Real.sin (π / 3 + u) := by
    rw [Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]
    linarith
  have := Real.log_le_log (by positivity) (by linarith : 2 * Real.sin (π / 3 - u) ≤ 2 * Real.sin (π / 3 + u))
  linarith

/-! ## A conta de uma variável: a função de Lobachevsky -/

lemma integravel_log_seno (a b : ℝ) : IntervalIntegrable (fun t => Real.log (2 * Real.sin t)) volume a b := by
  have han : AnalyticOnNhd ℝ (fun t : ℝ => 2 * Real.sin t) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

lemma integravel_mais : IntervalIntegrable (fun u => Real.log (2 * Real.sin (π / 3 + u))) volume 0 (π / 3) := by
  have han : AnalyticOnNhd ℝ (fun u : ℝ => 2 * Real.sin (π / 3 + u)) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

lemma integravel_menos : IntervalIntegrable (fun u => Real.log (2 * Real.sin (π / 3 - u))) volume 0 (π / 3) := by
  have han : AnalyticOnNhd ℝ (fun u : ℝ => 2 * Real.sin (π / 3 - u)) univ := fun x _ => by fun_prop
  exact (han.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

lemma log_seno_integral (θ : ℝ) :
    ∫ t in (0 : ℝ)..θ, Real.log (2 * Real.sin t) = -IntegralDaCorda.lobachevsky θ := by
  unfold IntegralDaCorda.lobachevsky
  simp only [Real.log_abs, neg_neg]

/-- **A conta final**: ∫₀^(π/3) [ln(2·sen(π/3 + u)) − ln(2·sen(π/3 − u))] du = 2·Λ(π/3) − Λ(2π/3) = G. -/
lemma integral_final :
    ∫ u in (0 : ℝ)..π / 3, (Real.log (2 * Real.sin (π / 3 + u)) - Real.log (2 * Real.sin (π / 3 - u))) = G := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_sub integravel_mais integravel_menos,
    intervalIntegral.integral_comp_add_left (fun t => Real.log (2 * Real.sin t)) (π / 3),
    intervalIntegral.integral_comp_sub_left (fun t => Real.log (2 * Real.sin t)) (π / 3)]
  simp only [add_zero, sub_zero, sub_self]
  rw [show π / 3 + π / 3 = 2 * π / 3 by ring,
    ← intervalIntegral.integral_interval_sub_left (integravel_log_seno 0 (2 * π / 3)) (integravel_log_seno 0 (π / 3)),
    log_seno_integral, log_seno_integral,
    IntegralDaCorda.lobachevsky_e_Clausen (2 * π / 3) (by positivity) (by linarith),
    IntegralDaCorda.lobachevsky_e_Clausen (π / 3) (by positivity) (by linarith),
    show 2 * (2 * π / 3) = 4 * π / 3 by ring, show 2 * (π / 3) = 2 * π / 3 by ring,
    BibliotecaDoG.Cl2_duzentos_e_quarenta, BibliotecaDoG.Cl2_cento_e_vinte]
  ring

/-! ## O teorema -/

/-- **A etapa 9b: o tetraedro ideal regular tem volume G.** -/
theorem volume_do_tetraedro : volH tetra = ENNReal.ofReal G := by
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  unfold volH
  rw [← lintegral_indicator mtetra, Measure.volume_eq_prod,
    lintegral_prod _ (mdens.indicator mtetra).aemeasurable]
  have hq : ∀ x : ℝ, ∫⁻ q : ℝ × ℝ, tetra.indicator dens (x, q) = ∫⁻ y, ∫⁻ t, tetra.indicator dens (x, y, t) := by
    intro x
    rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ => tetra.indicator dens (x, q))
      ((mdens.indicator mtetra).comp measurable_prodMk_left).aemeasurable]
  rw [lintegral_congr hq]
  set F : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, ∫⁻ t, tetra.indicator dens (x, y, t) with hF
  have hsup : F = (Icc (-1 / 2 : ℝ) 1).indicator F := by
    funext x
    by_cases hx : x ∈ Icc (-1 / 2 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have h0 : ∀ y, ∫⁻ t, tetra.indicator dens (x, y, t) = 0 := fun y =>
        fatia_t_fora x y (fun h => hx ⟨h.1, by
          have := abs_nonneg y
          nlinarith [h.2]⟩)
      simp only [hF, h0, lintegral_zero]
  rw [hsup, lintegral_indicator measurableSet_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc,
    setLIntegral_congr_fun measurableSet_Ioo (g := fun x => ENNReal.ofReal (K x)) fun x hx => fatia_y x hx,
    ← imagem_cos,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (fun u _ => (derivada u).hasDerivWithinAt)
      injetiva,
    setLIntegral_congr_fun measurableSet_Ioo
      (g := fun u => ENNReal.ofReal (Real.log (2 * Real.sin (π / 3 + u)) - Real.log (2 * Real.sin (π / 3 - u))))
      fun u hu => by rw [← ENNReal.ofReal_mul (abs_nonneg _), chave u hu],
    ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        (integravel_mais.sub integravel_menos))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fatia_u_positiva)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity), integral_final]

/-- O caso regular da fórmula de Milnor: o mesmo volume é 3·Λ(π/3). -/
theorem volume_e_Milnor : volH tetra = ENNReal.ofReal (3 * IntegralDaCorda.lobachevsky (π / 3)) := by
  rw [IntegralDaCorda.soma_de_Milnor_regular, volume_do_tetraedro]

end TetraedroIdeal

#print axioms TetraedroIdeal.volume_do_tetraedro
