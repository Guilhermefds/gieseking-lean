import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# O triângulo ideal tem área π (laboratório, 8/12/2026; A102, a etapa 9a da biblioteca do G)

Antes do volume G do tetraedro ideal no espaço hiperbólico (que o
Mathlib não tem), o degrau do plano, com a medida de área que o Mathlib já tem (dx·dy/y², David Loeffler, 2026):

**O triângulo ideal de vértices −1, 1 e ∞ tem área π.** É o triângulo {|x| ≤ 1, x² + y² ≥ 1} do semiplano superior.
A conta: para cada x entre −1 e 1, a fatia vertical começa em y = √(1 − x²) e a integral de dy/y² dá 1/√(1 − x²);
depois, a integral de 1/√(1 − x²) de −1 a 1 é arcsen 1 − arcsen(−1) = π.

O π é o tijolo do plano, como o G é o tijolo do espaço (A83).
-/

open MeasureTheory Set Real
open scoped UpperHalfPlane ENNReal NNReal

namespace TrianguloIdeal

/-- O triângulo ideal de vértices −1, 1 e ∞, no semiplano superior. -/
def triangulo : Set ℍ := {z | |z.re| ≤ 1 ∧ 1 ≤ ‖(z : ℂ)‖}

/-- O mesmo triângulo, no plano ℝ². -/
def T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ |p.1| ≤ 1 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2}

/-- A densidade da área hiperbólica: 1/y². -/
noncomputable def dens (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / p.2 ^ 2)

lemma mT : MeasurableSet T := by
  have h : T = {p : ℝ × ℝ | 0 < p.2} ∩ ({p : ℝ × ℝ | |p.1| ≤ 1} ∩ {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}) :=
    Set.ext fun _ => Iff.rfl
  rw [h]
  refine (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_le ?_ measurable_const).inter (measurableSet_le measurable_const ?_))
  · fun_prop
  · fun_prop

lemma mdens : Measurable dens := by
  unfold dens
  exact ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 2))

lemma um_le_norm (w : ℂ) : 1 ≤ ‖w‖ ↔ 1 ≤ w.re ^ 2 + w.im ^ 2 := by
  rw [show w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
    one_le_sq_iff_one_le_abs, abs_norm]

lemma imagem : ((↑) : ℍ → ℂ) '' triangulo = Complex.measurableEquivRealProd ⁻¹' T := by
  ext w
  simp only [mem_image, mem_preimage, T, mem_ofPred_eq, Complex.measurableEquivRealProd]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨z.im_pos, h1, (um_le_norm _).mp h2⟩
  · rintro ⟨hi, h1, h2⟩
    exact ⟨⟨w, hi⟩, ⟨h1, (um_le_norm w).mpr h2⟩, rfl⟩

lemma densidade (y : ℝ) (hy : 0 < y) :
    (((1 / ‖y‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / y ^ 2) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, coe_nnNorm, Real.norm_of_nonneg hy.le]
  ring

/-- **A área do triângulo, como integral no plano ℝ².** -/
theorem area_como_integral : volume triangulo = ∫⁻ p in T, dens p := by
  rw [UpperHalfPlane.volume_eq_lintegral, imagem,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding dens T]
  refine setLIntegral_congr_fun (mT.preimage Complex.measurableEquivRealProd.measurable) fun w hw => ?_
  simp only [mem_preimage, T, mem_ofPred_eq, Complex.measurableEquivRealProd] at hw
  simp only [dens, Complex.measurableEquivRealProd]
  exact densidade w.im hw.1

/-! ## A fatia vertical: ∫ dy/y² de √(1 − x²) até ∞ -/

/-- ∫ de s até ∞ de dy/y² = 1/s. -/
lemma cauda (s : ℝ) (hs : 0 < s) : ∫⁻ y in Ici s, ENNReal.ofReal (1 / y ^ 2) = ENNReal.ofReal (1 / s) := by
  have heq : EqOn (fun y : ℝ => 1 / y ^ 2) (fun y => y ^ (-2 : ℝ)) (Ioi s) := by
    intro y hy
    have hy0 : 0 < y := hs.trans hy
    simp only
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
    ring
  have hint : IntegrableOn (fun y : ℝ => 1 / y ^ 2) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hs).congr_fun heq.symm measurableSet_Ioi
  rw [← setLIntegral_congr Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity),
    setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) hs]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- A fatia vertical em x, com |x| < 1, mede 1/√(1 − x²). -/
lemma fatia_dentro (x : ℝ) (hx : |x| < 1) :
    ∫⁻ y, T.indicator dens (x, y) = ENNReal.ofReal (1 / √(1 - x ^ 2)) := by
  have h1 : 0 < 1 - x ^ 2 := by
    have := sq_lt_one_iff_abs_lt_one x |>.mpr hx
    linarith
  set s := √(1 - x ^ 2) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr h1
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1.le
  have e : (fun y => T.indicator dens (x, y)) = (Ici s).indicator fun y => ENNReal.ofReal (1 / y ^ 2) := by
    funext y
    by_cases hy : s ≤ y
    · have hy0 : 0 < y := hs.trans_le hy
      have hmem : (x, y) ∈ T := ⟨hy0, hx.le, by nlinarith⟩
      rw [indicator_of_mem hmem, indicator_of_mem (mem_Ici.mpr hy)]
      rfl
    · have hnot : (x, y) ∉ T := by
        rintro ⟨hy0, -, hxy⟩
        apply hy
        nlinarith
      rw [indicator_of_notMem hnot, indicator_of_notMem (by simpa using hy)]
  rw [e, lintegral_indicator measurableSet_Ici, cauda s hs]

/-- Fora de |x| ≤ 1, a fatia é vazia. -/
lemma fatia_fora (x : ℝ) (hx : 1 < |x|) : ∫⁻ y, T.indicator dens (x, y) = 0 := by
  have e : (fun y => T.indicator dens (x, y)) = fun _ => 0 := by
    funext y
    refine indicator_of_notMem (fun h => ?_) _
    obtain ⟨-, h2, -⟩ := h
    exact absurd h2 (not_le.mpr hx)
  rw [e, lintegral_zero]

/-! ## A integral do arco-seno -/

lemma integravel_arco_seno : IntegrableOn (fun x : ℝ => 1 / √(1 - x ^ 2)) (Ioc (-1) 1) :=
  intervalIntegral.integrableOn_deriv_of_nonneg continuous_arcsin.continuousOn
    (fun x hx => hasDerivAt_arcsin hx.1.ne' hx.2.ne) (fun x _ => by positivity)

/-- ∫ de −1 a 1 de dx/√(1 − x²) = π. -/
lemma arco_seno : ∫ x in (-1 : ℝ)..1, 1 / √(1 - x ^ 2) = π := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) continuous_arcsin.continuousOn
      (fun x hx => hasDerivAt_arcsin hx.1.ne' hx.2.ne)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr integravel_arco_seno),
    arcsin_one, arcsin_neg_one]
  ring

/-! ## O teorema -/

/-- **O triângulo ideal de vértices −1, 1 e ∞ tem área π.** -/
theorem area_do_triangulo_ideal : volume triangulo = ENNReal.ofReal π := by
  rw [area_como_integral, ← lintegral_indicator mT, Measure.volume_eq_prod,
    lintegral_prod _ (mdens.indicator mT).aemeasurable]
  set F : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, T.indicator dens (x, y) with hF
  have hsup : F = (Icc (-1) 1).indicator F := by
    funext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      have : 1 < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h
      exact fatia_fora x this
  rw [show (∫⁻ x, ∫⁻ y, T.indicator dens (x, y)) = ∫⁻ x, F x from rfl, hsup,
    lintegral_indicator measurableSet_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc]
  rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun x => ENNReal.ofReal (1 / √(1 - x ^ 2))) fun x hx => by
    simp only [hF]
    exact fatia_dentro x (abs_lt.mpr ⟨hx.1, hx.2⟩)]
  rw [← ofReal_integral_eq_lintegral_ofReal (integravel_arco_seno.mono_set Ioo_subset_Ioc_self)
      (ae_of_all _ fun x => by positivity),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), arco_seno]

end TrianguloIdeal

#print axioms TrianguloIdeal.area_do_triangulo_ideal
