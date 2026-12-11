import Gieseking.MilnorGeral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Milnor para todo triângulo inscrito (laboratório, 10/12/2026)

O `MilnorGeral.lean` (A139)
deixou duas pontas: o volume estava enunciado sobre a união de três setores, e não sobre o triângulo; e os triângulos
obtusos e retos ficavam de fora. Aqui as duas se fecham.

**O triângulo.** O triângulo aberto de vértices A, B, C é o conjunto das combinações a·A + b·B + c·C com a, b, c > 0 e
a + b + c = 1 (`tri`). O setor de Milnor girado é o triângulo de vértices 0, e^(i(φ − δ)) e e^(i(φ + δ)) (`setor_tri`).

**Os leques.** Para quaisquer três pontos do plano vale cr(B, C)·A + cr(C, A)·B + cr(A, B)·C = 0, com cr o produto
vetorial. Se os três coeficientes são positivos, a origem fica dentro do triângulo, e o triângulo ABC é a união dos três
triângulos 0AB, 0BC e 0CA, a menos das três retas pela origem e pelos vértices (`leque_agudo`, `leque_agudo_volta`).
Se o coeficiente de B é ≤ 0, a origem fica do outro lado da reta AC (ou sobre ela, quando é 0: o ângulo em B reto); então o triângulo ABC e o triângulo 0CA, que não se
tocam, juntos são os triângulos 0AB e 0BC, a menos de retas (`leque_obtuso`, `leque_obtuso_volta`, `obtuso_disjunto`).
As retas têm área zero (`reta_nula`, pelo Mathlib: subespaço afim próprio tem medida de Haar zero), e o volume do prisma
não as vê (`volH_congr`).

**Milnor.** No círculo, com vértices e^(iθ₁), e^(iθ₂), e^(iθ₃) e os meios-arcos δ₁, δ₂, δ₃ (somam π), os coeficientes
são sen 2δ₂, sen 2δ₃, sen 2δ₁, e a soma deles é 4·sen δ₁·sen δ₂·sen δ₃ > 0. No triângulo agudo, os três setores dão
Λ(δ₁) + Λ(δ₂) + Λ(δ₃) (`milnor_agudo_tri`). Com δ₃ > π/2, o pedaço de fora é o setor de meio-ângulo π − δ₃, de volume
Λ(π − δ₃) = −Λ(δ₃), e sai da soma; com δ₃ = π/2, ele é um diâmetro, de área zero, e Λ(π/2) = 0 (`milnor_obtuso_tri`).
Girando a numeração, o ângulo grande cai sempre na posição do meio (`milnor_tri`). Nos ângulos: o triângulo de vértices
e^(−iα), e^(iα), e^(i(α + 2β)) tem ângulos β, γ, α (`angulos_do_triangulo`, pelo ângulo inscrito; cf. Euclides, *Elementos*, III.20, que trata o
ângulo agudo, e III.31, o reto; o obtuso é a extensão usual, e o Lean prova os três), e o
tetraedro ideal com vértice em ∞ sobre ele tem volume **Λ(α) + Λ(β) + Λ(γ)**, um número positivo mesmo quando um
dos Λ é negativo (`milnor`, `milnor_real`, `soma_positiva`; Milnor, "Hyperbolic geometry:
the first 150 years", Bull. AMS 6, 1982; Thurston, *The geometry and topology of 3-manifolds*, cap. 7).

**O que segue tomado por definição**, como na 9b: o volume hiperbólico é a integral de dx·dy·dt/t³ no semiespaço, e o
tetraedro ideal é o prisma acima da semiesfera unitária sobre o triângulo. O Mathlib não tem o espaço hiperbólico de
dimensão 3 com a sua métrica (tem o semiplano ℍ, de dimensão 2); por isso também os ângulos diedrais do tetraedro não
aparecem aqui, só os ângulos do triângulo da base. Que estes sejam os diedrais nas três arestas verticais vem de o
modelo do semiespaço ser conforme, e isso também fica fora do Lean. Todo tetraedro ideal
pode ser posto com um vértice em ∞ e os outros três no círculo unitário por uma isometria; isso também é geometria
hiperbólica, fora do Lean.
-/

open MeasureTheory Set Real
open scoped ENNReal
open SerieDoTres (G)
open BibliotecaDoG (Cl2 Cl2_periodo Cl2_neg)
open IntegralDaCorda (lobachevsky lobachevsky_e_Clausen)
open MilnorGeral (volH prisma setor giro giro_apply msetor mgiro mprisma volume_prisma integral_setor_girado
  setor_no_disco giro_norma lado_mais lado_menos milnor_montado lob_nonneg)

namespace TriangulosDeMilnor

/-! ## As peças: o ponto do círculo, o produto vetorial, o triângulo aberto -/

/-- O ponto do círculo unitário no ângulo θ. -/
noncomputable def e (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

/-- O produto vetorial no plano: positivo quando q fica no sentido anti-horário de p. -/
def cr (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- **O triângulo aberto de vértices A, B, C**: as combinações a·A + b·B + c·C com a, b, c > 0 e a + b + c = 1. -/
def tri (A B C : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    p.1 = a * A.1 + b * B.1 + c * C.1 ∧ p.2 = a * A.2 + b * B.2 + c * C.2}

lemma tri_gira (A B C : ℝ × ℝ) : tri A B C = tri B C A := by
  ext p
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, h1, h2⟩
    exact ⟨b, c, a, hb, hc, ha, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨b, c, a, hb, hc, ha, hs, h1, h2⟩
    exact ⟨a, b, c, ha, hb, hc, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩

lemma tri_troca0 (A B : ℝ × ℝ) : tri 0 A B = tri 0 B A := by
  ext p
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, h1, h2⟩
    exact ⟨a, c, b, ha, hc, hb, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩
  · rintro ⟨a, b, c, ha, hb, hc, hs, h1, h2⟩
    exact ⟨a, c, b, ha, hc, hb, by linarith, by rw [h1]; ring, by rw [h2]; ring⟩

lemma e_periodo (θ : ℝ) : e (θ + 2 * π) = e θ := by
  simp [e, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma cr_e (a b : ℝ) : cr (e a) (e b) = Real.sin (b - a) := by
  simp only [cr, e, Real.sin_sub]
  ring

/-- A relação que põe o centro dentro (ou fora) do triângulo: cr(B, C)·A + cr(C, A)·B + cr(A, B)·C = 0. -/
lemma relacao1 (A B C : ℝ × ℝ) : cr B C * A.1 + cr C A * B.1 + cr A B * C.1 = 0 := by
  unfold cr; ring

lemma relacao2 (A B C : ℝ × ℝ) : cr B C * A.2 + cr C A * B.2 + cr A B * C.2 = 0 := by
  unfold cr; ring

/-! ## As retas têm área zero -/

/-- Uma reta do plano, a·x + b·y = c com (a, b) ≠ (0, 0), tem área zero. -/
lemma reta_nula (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  let s : AffineSubspace ℝ (ℝ × ℝ) :=
    { carrier := {p | a * p.1 + b * p.2 = c}
      smul_vsub_vadd_mem' := by
        intro t p q r hp hq hr
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at *
        linear_combination t * hp - t * hq + hr }
  have hs : s ≠ ⊤ := by
    intro htop
    have h0 : (0 : ℝ × ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top ℝ _ _
    have h1 : ((a, b) : ℝ × ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top ℝ _ _
    change a * (0 : ℝ × ℝ).1 + b * (0 : ℝ × ℝ).2 = c at h0
    change a * a + b * b = c at h1
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at h0
    rcases h with h | h
    · have : 0 < a * a + b * b := by nlinarith [mul_self_pos.mpr h, mul_self_nonneg b]
      linarith
    · have : 0 < a * a + b * b := by nlinarith [mul_self_pos.mpr h, mul_self_nonneg a]
      linarith
  exact Measure.addHaar_affineSubspace volume s hs

/-- A reta pela origem na direção de V ≠ 0 tem área zero. -/
lemma raio_nulo (V : ℝ × ℝ) (hV : V ≠ 0) : volume {p : ℝ × ℝ | cr V p = 0} = 0 := by
  have h : {p : ℝ × ℝ | cr V p = 0} = {p : ℝ × ℝ | (-V.2) * p.1 + V.1 * p.2 = 0} := by
    ext p; simp only [cr, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [h]
  refine reta_nula _ _ _ ?_
  by_contra hc
  push Not at hc
  exact hV (Prod.ext (by simp only [Prod.fst_zero]; linarith [hc.2]) (by simp only [Prod.snd_zero]; linarith [hc.1]))

/-- A reta por A e C, com A ≠ C, tem área zero. -/
lemma corda_nula (A C : ℝ × ℝ) (hAC : A ≠ C) :
    volume {p : ℝ × ℝ | (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = 0} = 0 := by
  have h : {p : ℝ × ℝ | (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = 0} =
      {p : ℝ × ℝ | (-(C.2 - A.2)) * p.1 + (C.1 - A.1) * p.2 = (C.1 - A.1) * A.2 - (C.2 - A.2) * A.1} := by
    ext p; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [h]
  refine reta_nula _ _ _ ?_
  by_contra hc
  push Not at hc
  exact hAC (Prod.ext (by linarith [hc.2]) (by linarith [hc.1]))

/-! ## O volume não vê conjuntos de área zero, e soma nas uniões disjuntas -/

lemma prisma_eq (B : Set (ℝ × ℝ)) : prisma B =
    Prod.fst ⁻¹' B ∩ {q : (ℝ × ℝ) × ℝ | 0 < q.2 ∧ 1 ≤ q.1.1 ^ 2 + q.1.2 ^ 2 + q.2 ^ 2} := by
  ext q
  simp only [prisma, mem_ofPred_eq, mem_inter_iff, mem_preimage]
  tauto

lemma volH_congr {S T : Set (ℝ × ℝ)} (h : S =ᵐ[volume] T) : volH (prisma S) = volH (prisma T) := by
  unfold volH
  apply setLIntegral_congr
  have hf : (Prod.fst ⁻¹' S : Set ((ℝ × ℝ) × ℝ)) =ᵐ[volume] (Prod.fst ⁻¹' T) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.preimage_ae_eq h
  rw [prisma_eq S, prisma_eq T]
  exact hf.inter Filter.EventuallyEqSet.rfl

lemma ae_eq_de_inclusoes {S T N : Set (ℝ × ℝ)} (hN : volume N = 0) (h1 : S ⊆ T ∪ N) (h2 : T ⊆ S ∪ N) :
    S =ᵐ[volume] T := by
  rw [ae_eq_set]
  constructor
  · exact measure_mono_null (fun p hp => (h1 hp.1).resolve_left hp.2) hN
  · exact measure_mono_null (fun p hp => (h2 hp.1).resolve_left hp.2) hN

lemma volH_uniao (S T : Set (ℝ × ℝ)) (hT : MeasurableSet T) (hd : Disjoint S T) :
    volH (prisma (S ∪ T)) = volH (prisma S) + volH (prisma T) := by
  unfold volH
  have e : prisma (S ∪ T) = prisma S ∪ prisma T := by
    ext q
    simp only [prisma, mem_ofPred_eq, mem_union]
    tauto
  rw [e]
  refine lintegral_union (mprisma T hT) ?_
  refine Set.disjoint_left.mpr fun q h1 h2 => ?_
  exact Set.disjoint_left.mp hd h1.2.1 h2.2.1

/-- O volume acima do setor girado é Λ(δ). -/
lemma volH_setor (φ δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    volH (prisma (giro φ '' setor δ)) = ENNReal.ofReal (lobachevsky δ) := by
  rw [volume_prisma _ (mgiro φ _ (msetor δ)) ?_, integral_setor_girado φ δ h0 h1]
  rintro p ⟨q, hq, rfl⟩
  rw [giro_norma]
  exact setor_no_disco δ h0 h1 q hq

/-! ## O setor é o triângulo de vértices 0, e^(i(φ − δ)) e e^(i(φ + δ)) -/

theorem setor_tri (φ δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) :
    giro φ '' setor δ = tri 0 (e (φ - δ)) (e (φ + δ)) := by
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  ext p
  simp only [tri, e, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, Real.cos_sub, Real.cos_add, Real.sin_sub,
    Real.sin_add, mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hx0, hx1, hy⟩, rfl⟩
    rw [giro_apply]
    have hy1 : q.2 * Real.cos δ < q.1 * Real.sin δ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self q.2) hc.le) hy
    have hy2 : -q.2 * Real.cos δ < q.1 * Real.sin δ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (neg_le_abs q.2) hc.le) hy
    set s := (q.1 / Real.cos δ - q.2 / Real.sin δ) / 2 with hsdef
    set t := (q.1 / Real.cos δ + q.2 / Real.sin δ) / 2 with htdef
    have e1 : (s + t) * Real.cos δ = q.1 := by rw [hsdef, htdef]; field_simp; ring
    have e2 : (t - s) * Real.sin δ = q.2 := by rw [hsdef, htdef]; field_simp; ring
    have hs0 : 0 < s := by
      rw [hsdef]
      have : q.2 / Real.sin δ < q.1 / Real.cos δ := by
        rw [div_lt_div_iff₀ hs hc]; linarith
      linarith
    have ht0 : 0 < t := by
      rw [htdef]
      have : -(q.2 / Real.sin δ) < q.1 / Real.cos δ := by
        rw [← neg_div, div_lt_div_iff₀ hs hc]; linarith
      linarith
    have hst : s + t < 1 := by
      have : (s + t) * Real.cos δ < 1 * Real.cos δ := by rw [e1]; linarith
      exact lt_of_mul_lt_mul_right this hc.le
    refine ⟨1 - s - t, s, t, by linarith, hs0, ht0, by ring, ?_, ?_⟩
    · linear_combination (-Real.cos φ) * e1 + Real.sin φ * e2
    · linear_combination (-Real.sin φ) * e1 - Real.cos φ * e2
  · rintro ⟨a, s, t, ha, hs0, ht0, hsum, h1, h2⟩
    refine ⟨((s + t) * Real.cos δ, (t - s) * Real.sin δ), ⟨by positivity, ?_, ?_⟩, ?_⟩
    · have : s + t < 1 := by linarith
      nlinarith
    · rw [abs_mul, abs_of_pos hs]
      have hab : |t - s| < s + t := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have := mul_lt_mul_of_pos_right hab (mul_pos hs hc)
      nlinarith
    · rw [giro_apply]
      ext
      · simp only; rw [h1]; ring
      · simp only; rw [h2]; ring

/-! ## Os leques: de que pedaços o triângulo é feito

Tudo aqui é álgebra de coordenadas, sem ângulo. A relação cr(B, C)·A + cr(C, A)·B + cr(A, B)·C = 0 vale para quaisquer três
pontos do plano; os sinais dos três coeficientes dizem onde fica a origem (o centro do círculo): dentro do triângulo, se
os três são positivos; do outro lado da reta AC, se o do meio é negativo. -/

/-- A reta pela origem na direção de V. -/
def raio (V : ℝ × ℝ) : Set (ℝ × ℝ) := {p | cr V p = 0}

/-- A reta por A e C. -/
def corda (A C : ℝ × ℝ) : Set (ℝ × ℝ) := {p | (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = 0}

/-- O passo: tirando um múltiplo da relação, o ponto a·A + b·B + c·C perde o A e cai no triângulo 0BC, ou numa das retas
pela origem na direção de B ou de C. -/
lemma passo (A B C p : ℝ × ℝ) (a b c : ℝ) (hw : cr B C ≠ 0)
    (h1 : p.1 = a * A.1 + b * B.1 + c * C.1) (h2 : p.2 = a * A.2 + b * B.2 + c * C.2)
    (hb : 0 ≤ b - a * cr C A / cr B C) (hc : 0 ≤ c - a * cr A B / cr B C)
    (hs : (b - a * cr C A / cr B C) + (c - a * cr A B / cr B C) < 1) :
    p ∈ tri 0 B C ∪ (raio B ∪ raio C) := by
  have r1 := relacao1 A B C
  have r2 := relacao2 A B C
  have e1 : p.1 = (b - a * cr C A / cr B C) * B.1 + (c - a * cr A B / cr B C) * C.1 := by
    rw [h1]; field_simp; linear_combination a * r1
  have e2 : p.2 = (b - a * cr C A / cr B C) * B.2 + (c - a * cr A B / cr B C) * C.2 := by
    rw [h2]; field_simp; linear_combination a * r2
  rcases hb.lt_or_eq with hb0 | hb0
  · rcases hc.lt_or_eq with hc0 | hc0
    · left
      exact ⟨1 - (b - a * cr C A / cr B C) - (c - a * cr A B / cr B C), _, _, by linarith, hb0, hc0, by ring,
        by simp only [Prod.fst_zero, mul_zero, zero_add]; exact e1,
        by simp only [Prod.snd_zero, mul_zero, zero_add]; exact e2⟩
    · right; left
      show B.1 * p.2 - B.2 * p.1 = 0
      rw [e1, e2, ← hc0]; ring
  · right; right
    show C.1 * p.2 - C.2 * p.1 = 0
    rw [e1, e2, ← hb0]; ring

/-- O passo ao contrário: o ponto x·A + y·B + z·C sobe para o triângulo ABC quando os três coeficientes, depois de somar
o múltiplo certo da relação, ficam positivos. -/
lemma sobe (A B C p : ℝ × ℝ) (x y z : ℝ) (hW : cr B C + cr C A + cr A B ≠ 0)
    (h1 : p.1 = x * A.1 + y * B.1 + z * C.1) (h2 : p.2 = x * A.2 + y * B.2 + z * C.2)
    (ha : 0 < x + (1 - x - y - z) / (cr B C + cr C A + cr A B) * cr B C)
    (hb : 0 < y + (1 - x - y - z) / (cr B C + cr C A + cr A B) * cr C A)
    (hc : 0 < z + (1 - x - y - z) / (cr B C + cr C A + cr A B) * cr A B) : p ∈ tri A B C := by
  have hr : (1 - x - y - z) / (cr B C + cr C A + cr A B) * (cr B C + cr C A + cr A B) = 1 - x - y - z := by
    field_simp
  refine ⟨_, _, _, ha, hb, hc, by linear_combination hr, ?_, ?_⟩
  · rw [h1]; linear_combination (-((1 - x - y - z) / (cr B C + cr C A + cr A B))) * relacao1 A B C
  · rw [h2]; linear_combination (-((1 - x - y - z) / (cr B C + cr C A + cr A B))) * relacao2 A B C

/-- **O leque agudo, de dentro para fora**: com a origem dentro (os três coeficientes positivos), o triângulo ABC fica nos
três triângulos 0AB, 0BC, 0CA, a menos das três retas pela origem e pelos vértices. -/
lemma leque_agudo (A B C : ℝ × ℝ) (hA : 0 < cr B C) (hB : 0 < cr C A) (hC : 0 < cr A B) :
    tri A B C ⊆ (tri 0 A B ∪ tri 0 B C ∪ tri 0 C A) ∪ (raio A ∪ raio B ∪ raio C) := by
  rintro p ⟨a, b, c, ha, hb, hc, hs, h1, h2⟩
  have hW : 0 < cr B C + cr C A + cr A B := by linarith
  -- mata o A
  have mA : a / cr B C ≤ b / cr C A → a / cr B C ≤ c / cr A B →
      p ∈ (tri 0 A B ∪ tri 0 B C ∪ tri 0 C A) ∪ (raio A ∪ raio B ∪ raio C) := fun hxy hxz => by
    have hb' : 0 ≤ b - a * cr C A / cr B C := by
      have := (div_le_div_iff₀ hA hB).mp hxy
      rw [sub_nonneg, div_le_iff₀ hA]; linarith
    have hc' : 0 ≤ c - a * cr A B / cr B C := by
      have := (div_le_div_iff₀ hA hC).mp hxz
      rw [sub_nonneg, div_le_iff₀ hA]; linarith
    have hs' : (b - a * cr C A / cr B C) + (c - a * cr A B / cr B C) < 1 := by
      have : 0 < a * (cr B C + cr C A + cr A B) / cr B C := by positivity
      have e : (b - a * cr C A / cr B C) + (c - a * cr A B / cr B C) =
          a + b + c - a * (cr B C + cr C A + cr A B) / cr B C := by field_simp; ring
      rw [e]; linarith
    rcases passo A B C p a b c hA.ne' h1 h2 hb' hc' hs' with h | h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  -- mata o B
  have mB : b / cr C A ≤ c / cr A B → b / cr C A ≤ a / cr B C →
      p ∈ (tri 0 A B ∪ tri 0 B C ∪ tri 0 C A) ∪ (raio A ∪ raio B ∪ raio C) := fun hyz hyx => by
    have hc' : 0 ≤ c - b * cr A B / cr C A := by
      have := (div_le_div_iff₀ hB hC).mp hyz
      rw [sub_nonneg, div_le_iff₀ hB]; linarith
    have ha' : 0 ≤ a - b * cr B C / cr C A := by
      have := (div_le_div_iff₀ hB hA).mp hyx
      rw [sub_nonneg, div_le_iff₀ hB]; linarith
    have hs' : (c - b * cr A B / cr C A) + (a - b * cr B C / cr C A) < 1 := by
      have : 0 < b * (cr B C + cr C A + cr A B) / cr C A := by positivity
      have e : (c - b * cr A B / cr C A) + (a - b * cr B C / cr C A) =
          a + b + c - b * (cr B C + cr C A + cr A B) / cr C A := by field_simp; ring
      rw [e]; linarith
    rcases passo B C A p b c a hB.ne' (by rw [h1]; ring) (by rw [h2]; ring) hc' ha' hs' with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
  -- mata o C
  have mC : c / cr A B ≤ a / cr B C → c / cr A B ≤ b / cr C A →
      p ∈ (tri 0 A B ∪ tri 0 B C ∪ tri 0 C A) ∪ (raio A ∪ raio B ∪ raio C) := fun hzx hzy => by
    have ha' : 0 ≤ a - c * cr B C / cr A B := by
      have := (div_le_div_iff₀ hC hA).mp hzx
      rw [sub_nonneg, div_le_iff₀ hC]; linarith
    have hb' : 0 ≤ b - c * cr C A / cr A B := by
      have := (div_le_div_iff₀ hC hB).mp hzy
      rw [sub_nonneg, div_le_iff₀ hC]; linarith
    have hs' : (a - c * cr B C / cr A B) + (b - c * cr C A / cr A B) < 1 := by
      have : 0 < c * (cr B C + cr C A + cr A B) / cr A B := by positivity
      have e : (a - c * cr B C / cr A B) + (b - c * cr C A / cr A B) =
          a + b + c - c * (cr B C + cr C A + cr A B) / cr A B := by field_simp; ring
      rw [e]; linarith
    rcases passo C A B p c a b hC.ne' (by rw [h1]; ring) (by rw [h2]; ring) ha' hb' hs' with h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  rcases le_total (a / cr B C) (b / cr C A) with hxy | hxy <;>
    rcases le_total (a / cr B C) (c / cr A B) with hxz | hxz <;>
    rcases le_total (b / cr C A) (c / cr A B) with hyz | hyz
  · exact mA hxy hxz
  · exact mA hxy hxz
  · exact mC hxz (hxz.trans hxy)
  · exact mC hxz (hxz.trans hxy)
  · exact mB hyz hxy
  · exact mB (hxy.trans hxz) hxy
  · exact mB hyz hxy
  · exact mC hxz hyz

/-- **O leque agudo, de fora para dentro**: com a origem dentro, o triângulo 0AB fica dentro de ABC. -/
lemma leque_agudo_volta (A B C : ℝ × ℝ) (hA : 0 < cr B C) (hB : 0 < cr C A) (hC : 0 < cr A B) :
    tri 0 A B ⊆ tri A B C := by
  rintro p ⟨a0, x, y, ha0, hx, hy, hs, h1, h2⟩
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at h1 h2
  have hW : 0 < cr B C + cr C A + cr A B := by linarith
  have hr : 0 < (1 - x - y - 0) / (cr B C + cr C A + cr A B) := by
    apply div_pos _ hW; linarith
  refine sobe A B C p x y 0 hW.ne' (by rw [h1]; ring) (by rw [h2]; ring) ?_ ?_ ?_ <;> positivity

/-- **O leque obtuso, de dentro**: com o coeficiente do meio ≤ 0 (o ângulo em B obtuso ou reto; a origem do outro lado
da reta AC, ou sobre ela no reto), todo ponto a·A + b·B + c·C com a, c > 0, b ≥ 0 e a + b + c ≤ 1 fica nos triângulos 0AB e 0BC, a menos das
três retas pela origem. Vale para o triângulo ABC e para o triângulo 0CA. -/
lemma leque_obtuso (A B C p : ℝ × ℝ) (a b c : ℝ) (hA : 0 < cr B C) (hB : cr C A ≤ 0) (hC : 0 < cr A B)
    (hW : 0 < cr B C + cr C A + cr A B) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hs : a + b + c ≤ 1)
    (h1 : p.1 = a * A.1 + b * B.1 + c * C.1) (h2 : p.2 = a * A.2 + b * B.2 + c * C.2) :
    p ∈ (tri 0 A B ∪ tri 0 B C) ∪ (raio A ∪ raio B ∪ raio C) := by
  rcases le_total (a / cr B C) (c / cr A B) with hxz | hzx
  · have hb' : 0 ≤ b - a * cr C A / cr B C := by
      have : a * cr C A / cr B C ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le hB) hA.le
      linarith
    have hc' : 0 ≤ c - a * cr A B / cr B C := by
      have := (div_le_div_iff₀ hA hC).mp hxz
      rw [sub_nonneg, div_le_iff₀ hA]; linarith
    have hs' : (b - a * cr C A / cr B C) + (c - a * cr A B / cr B C) < 1 := by
      have : 0 < a * (cr B C + cr C A + cr A B) / cr B C := by positivity
      have e : (b - a * cr C A / cr B C) + (c - a * cr A B / cr B C) =
          a + b + c - a * (cr B C + cr C A + cr A B) / cr B C := by field_simp; ring
      rw [e]; linarith
    rcases passo A B C p a b c hA.ne' h1 h2 hb' hc' hs' with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr h)
  · have ha' : 0 ≤ a - c * cr B C / cr A B := by
      have := (div_le_div_iff₀ hC hA).mp hzx
      rw [sub_nonneg, div_le_iff₀ hC]; linarith
    have hb' : 0 ≤ b - c * cr C A / cr A B := by
      have : c * cr C A / cr A B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc.le hB) hC.le
      linarith
    have hs' : (a - c * cr B C / cr A B) + (b - c * cr C A / cr A B) < 1 := by
      have : 0 < c * (cr B C + cr C A + cr A B) / cr A B := by positivity
      have e : (a - c * cr B C / cr A B) + (b - c * cr C A / cr A B) =
          a + b + c - c * (cr B C + cr C A + cr A B) / cr A B := by field_simp; ring
      rw [e]; linarith
    rcases passo C A B p c a b hC.ne' (by rw [h1]; ring) (by rw [h2]; ring) ha' hb' hs' with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))

/-- **O leque obtuso, de fora**: com o coeficiente do meio ≤ 0, todo ponto x·A + y·B + z·C com x, z ≥ 0, y > 0 e
x + y + z < 1 (os triângulos 0AB e 0BC) fica no triângulo ABC, no triângulo 0CA ou na reta AC. -/
lemma leque_obtuso_volta (A B C p : ℝ × ℝ) (x y z : ℝ) (hA : 0 < cr B C) (hB : cr C A ≤ 0) (hC : 0 < cr A B)
    (hW : 0 < cr B C + cr C A + cr A B) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 ≤ z) (hs : x + y + z < 1)
    (h1 : p.1 = x * A.1 + y * B.1 + z * C.1) (h2 : p.2 = x * A.2 + y * B.2 + z * C.2) :
    p ∈ (tri A B C ∪ tri 0 C A) ∪ corda A C := by
  have hr : 0 < (1 - x - y - z) / (cr B C + cr C A + cr A B) := div_pos (by linarith) hW
  set r := (1 - x - y - z) / (cr B C + cr C A + cr A B) with hrdef
  by_cases hb : 0 < y + r * cr C A
  · left; left
    exact sobe A B C p x y z hW.ne' h1 h2 (by positivity) hb (by positivity)
  · push Not at hb
    have hB' : cr C A < 0 := by
      rcases hB.lt_or_eq with h | h
      · exact h
      · rw [h, mul_zero, add_zero] at hb; linarith
    have hu : 0 < x - y * cr B C / cr C A := by
      have : y * cr B C / cr C A < 0 := div_neg_of_pos_of_neg (mul_pos hy hA) hB'
      linarith
    have hv : 0 < z - y * cr A B / cr C A := by
      have : y * cr A B / cr C A < 0 := div_neg_of_pos_of_neg (mul_pos hy hC) hB'
      linarith
    have hBne : cr C A ≠ 0 := hB'.ne
    have hWne : cr B C + cr C A + cr A B ≠ 0 := hW.ne'
    set u := x - y * cr B C / cr C A with hudef
    set v := z - y * cr A B / cr C A with hvdef
    have e1 : p.1 = u * A.1 + v * C.1 := by
      rw [h1, hudef, hvdef]; field_simp; linear_combination y * relacao1 A B C
    have e2 : p.2 = u * A.2 + v * C.2 := by
      rw [h2, hudef, hvdef]; field_simp; linear_combination y * relacao2 A B C
    have key : (y + r * cr C A) * (cr B C + cr C A + cr A B) = cr C A * (1 - u - v) := by
      rw [hrdef, hudef, hvdef]; field_simp; ring
    have h1uv : 0 ≤ 1 - u - v := by
      by_contra hneg
      push Not at hneg
      have : 0 < cr C A * (1 - u - v) := mul_pos_of_neg_of_neg hB' hneg
      have : (y + r * cr C A) * (cr B C + cr C A + cr A B) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hW.le
      linarith
    rcases h1uv.lt_or_eq with hlt | heq
    · left; right
      refine ⟨1 - u - v, v, u, hlt, hv, hu, by ring, ?_, ?_⟩
      · simp only [Prod.fst_zero, mul_zero, zero_add]; rw [e1]; ring
      · simp only [Prod.snd_zero, mul_zero, zero_add]; rw [e2]; ring
    · right
      show (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = 0
      have hu' : u = 1 - v := by linarith
      rw [e1, e2, hu']; ring

/-- **Os triângulos ABC e 0CA não se tocam** quando o coeficiente do meio é ≤ 0: estão dos dois lados da reta AC. -/
lemma obtuso_disjunto (A B C : ℝ × ℝ) (hB : cr C A ≤ 0) (hW : 0 < cr B C + cr C A + cr A B) :
    Disjoint (tri A B C) (tri 0 C A) := by
  refine Set.disjoint_left.mpr fun p ⟨a, b, c, ha, hb, hc, hs, h1, h2⟩ ⟨a0, s, t, ha0, hs0, ht0, hs2, k1, k2⟩ => ?_
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at k1 k2
  have g1 : (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = -b * (cr B C + cr C A + cr A B) := by
    rw [h1, h2]; unfold cr
    linear_combination ((C.1 - A.1) * A.2 - (C.2 - A.2) * A.1) * hs
  have g2 : (C.1 - A.1) * (p.2 - A.2) - (C.2 - A.2) * (p.1 - A.1) = -a0 * cr C A := by
    rw [k1, k2]; unfold cr
    linear_combination ((C.1 - A.1) * A.2 - (C.2 - A.2) * A.1) * hs2
  have : -b * (cr B C + cr C A + cr A B) < 0 := by nlinarith
  have : 0 ≤ -a0 * cr C A := by nlinarith
  linarith

/-! ## No círculo: os sinais e as retas -/

lemma e_ne_zero (θ : ℝ) : e θ ≠ 0 := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.sin_sq_add_cos_sq θ
  rw [h1, h2] at this
  norm_num at this

lemma e_injetiva (a b : ℝ) (h0 : a < b) (h1 : b < a + 2 * π) : e a ≠ e b := by
  intro h
  have hc : Real.cos a = Real.cos b := congrArg Prod.fst h
  have hs : Real.sin a = Real.sin b := congrArg Prod.snd h
  have hcos : Real.cos (b - a) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]
    linear_combination Real.sin_sq_add_cos_sq a
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos
  linarith

/-- sen 2x + sen 2y − sen(2x + 2y) = 4·sen x·sen y·sen(x + y). -/
lemma soma_senos (x y : ℝ) :
    Real.sin (2 * y) + Real.sin (-(2 * x) - 2 * y) + Real.sin (2 * x) =
      4 * Real.sin x * Real.sin y * Real.sin (x + y) := by
  rw [show -(2 * x) - 2 * y = -(2 * x + 2 * y) by ring, Real.sin_neg, Real.sin_add (2 * x) (2 * y),
    Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.sin_add x y]
  linear_combination (-4 * Real.sin x * Real.cos x) * Real.sin_sq_add_cos_sq y +
    (-4 * Real.sin y * Real.cos y) * Real.sin_sq_add_cos_sq x

/-- No círculo, a soma dos três coeficientes (o dobro da área do triângulo) é positiva. -/
lemma W_positivo (θ1 θ2 θ3 : ℝ) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h31 : θ3 < θ1 + 2 * π) :
    0 < cr (e θ2) (e θ3) + cr (e θ3) (e θ1) + cr (e θ1) (e θ2) := by
  rw [cr_e, cr_e, cr_e]
  obtain ⟨x, rfl⟩ : ∃ x, θ2 = θ1 + 2 * x := ⟨(θ2 - θ1) / 2, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, θ3 = θ1 + 2 * x + 2 * y := ⟨(θ3 - θ1 - 2 * x) / 2, by ring⟩
  rw [show θ1 + 2 * x + 2 * y - (θ1 + 2 * x) = 2 * y by ring,
    show θ1 - (θ1 + 2 * x + 2 * y) = -(2 * x) - 2 * y by ring, show θ1 + 2 * x - θ1 = 2 * x by ring, soma_senos]
  have hpi := Real.pi_pos
  have hx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hxy : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

lemma raios_nulos (A B C : ℝ × ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) :
    volume (raio A ∪ raio B ∪ raio C) = 0 :=
  measure_union_null (measure_union_null (raio_nulo A hA) (raio_nulo B hB)) (raio_nulo C hC)

/-- Λ(π − δ) = −Λ(δ): a Clausen é ímpar e tem período 2π. -/
lemma lob_reflexo (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ π) : lobachevsky (π - δ) = -lobachevsky δ := by
  rw [lobachevsky_e_Clausen (π - δ) (by linarith) (by linarith), lobachevsky_e_Clausen δ h0 h1,
    show 2 * (π - δ) = -(2 * δ) + 2 * π by ring, Cl2_periodo, Cl2_neg]
  ring

lemma lob_meio_pi : lobachevsky (π / 2) = 0 := by
  have hpi := Real.pi_pos
  have := lob_reflexo (π / 2) (by linarith) (by linarith)
  rw [show π - π / 2 = π / 2 by ring] at this
  linarith

/-! ## Milnor no triângulo agudo -/

/-- **Milnor para o triângulo agudo inscrito**, enunciado no triângulo: com os vértices em e^(iθ₁), e^(iθ₂), e^(iθ₃)
(θ₁ < θ₂ < θ₃ < θ₁ + 2π) e os três meios-arcos δ₁ = (θ₂ − θ₁)/2, δ₂ = (θ₃ − θ₂)/2, δ₃ = (θ₁ + 2π − θ₃)/2 menores que
π/2, o prisma sobre o triângulo aberto tem volume Λ(δ₁) + Λ(δ₂) + Λ(δ₃). -/
theorem milnor_agudo_tri (θ1 θ2 θ3 : ℝ) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h31 : θ3 < θ1 + 2 * π)
    (a1 : θ2 - θ1 < π) (a2 : θ3 - θ2 < π) (a3 : θ1 + 2 * π - θ3 < π) :
    volH (prisma (tri (e θ1) (e θ2) (e θ3))) = ENNReal.ofReal (lobachevsky ((θ2 - θ1) / 2) +
      lobachevsky ((θ3 - θ2) / 2) + lobachevsky ((θ1 + 2 * π - θ3) / 2)) := by
  have hpi := Real.pi_pos
  have s1 : giro ((θ1 + θ2) / 2) '' setor ((θ2 - θ1) / 2) = tri 0 (e θ1) (e θ2) := by
    rw [setor_tri _ _ (by linarith) (by linarith), show (θ1 + θ2) / 2 - (θ2 - θ1) / 2 = θ1 by ring,
      show (θ1 + θ2) / 2 + (θ2 - θ1) / 2 = θ2 by ring]
  have s2 : giro ((θ2 + θ3) / 2) '' setor ((θ3 - θ2) / 2) = tri 0 (e θ2) (e θ3) := by
    rw [setor_tri _ _ (by linarith) (by linarith), show (θ2 + θ3) / 2 - (θ3 - θ2) / 2 = θ2 by ring,
      show (θ2 + θ3) / 2 + (θ3 - θ2) / 2 = θ3 by ring]
  have s3 : giro ((θ3 + θ1 + 2 * π) / 2) '' setor ((θ1 + 2 * π - θ3) / 2) = tri 0 (e θ3) (e θ1) := by
    rw [setor_tri _ _ (by linarith) (by linarith), show (θ3 + θ1 + 2 * π) / 2 - (θ1 + 2 * π - θ3) / 2 = θ3 by ring,
      show (θ3 + θ1 + 2 * π) / 2 + (θ1 + 2 * π - θ3) / 2 = θ1 + 2 * π by ring, e_periodo]
  have hA : 0 < cr (e θ2) (e θ3) := by
    rw [cr_e]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hB : 0 < cr (e θ3) (e θ1) := by
    rw [cr_e, ← Real.sin_add_two_pi]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hC : 0 < cr (e θ1) (e θ2) := by
    rw [cr_e]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hN := raios_nulos (e θ1) (e θ2) (e θ3) (e_ne_zero _) (e_ne_zero _) (e_ne_zero _)
  have hae : tri (e θ1) (e θ2) (e θ3) =ᵐ[volume] (giro ((θ1 + θ2) / 2) '' setor ((θ2 - θ1) / 2) ∪
      giro ((θ2 + θ3) / 2) '' setor ((θ3 - θ2) / 2) ∪
      giro ((θ3 + θ1 + 2 * π) / 2) '' setor ((θ1 + 2 * π - θ3) / 2)) := by
    rw [s1, s2, s3]
    refine ae_eq_de_inclusoes hN (leque_agudo _ _ _ hA hB hC) ?_
    rintro p ((hp | hp) | hp)
    · exact Or.inl (leque_agudo_volta _ _ _ hA hB hC hp)
    · left; rw [tri_gira]; exact leque_agudo_volta _ _ _ hB hC hA hp
    · left; rw [tri_gira, tri_gira]; exact leque_agudo_volta _ _ _ hC hA hB hp
  rw [volH_congr hae]
  refine milnor_montado _ _ _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) ?_ ?_
  · refine Set.disjoint_left.mpr fun p h1 h2 => ?_
    have a := lado_mais _ _ (by linarith) (by linarith) p h1
    have b := lado_menos _ _ (by linarith) (by linarith) p h2
    rw [show (θ1 + θ2) / 2 + (θ2 - θ1) / 2 = θ2 by ring] at a
    rw [show (θ2 + θ3) / 2 - (θ3 - θ2) / 2 = θ2 by ring] at b
    linarith
  · refine Set.disjoint_left.mpr fun p h12' h3 => ?_
    rcases h12' with h1 | h2
    · have a := lado_menos _ _ (by linarith) (by linarith) p h1
      have b := lado_mais _ _ (by linarith) (by linarith) p h3
      rw [show (θ1 + θ2) / 2 - (θ2 - θ1) / 2 = θ1 by ring] at a
      rw [show (θ3 + θ1 + 2 * π) / 2 + (θ1 + 2 * π - θ3) / 2 = θ1 + 2 * π by ring, Real.sin_add_two_pi,
        Real.cos_add_two_pi] at b
      linarith
    · have a := lado_mais _ _ (by linarith) (by linarith) p h2
      have b := lado_menos _ _ (by linarith) (by linarith) p h3
      rw [show (θ2 + θ3) / 2 + (θ3 - θ2) / 2 = θ3 by ring] at a
      rw [show (θ3 + θ1 + 2 * π) / 2 - (θ1 + 2 * π - θ3) / 2 = θ3 by ring] at b
      linarith

/-! ## Milnor no triângulo obtuso e no reto -/

/-- **Milnor para o triângulo inscrito com o ângulo em e^(iθ₂) obtuso ou reto** (δ₃ ≥ π/2): o volume é
Λ(δ₁) + Λ(δ₂) + Λ(δ₃), com Λ(δ₃) ≤ 0. A conta: o triângulo e o triângulo 0, e^(iθ₃), e^(iθ₁) (do outro lado da corda)
juntos são os dois setores 0, e^(iθ₁), e^(iθ₂) e 0, e^(iθ₂), e^(iθ₃), a menos de retas; o pedaço de fora tem volume
Λ(π − δ₃) = −Λ(δ₃). No reto, o pedaço de fora é um diâmetro, de área zero, e Λ(π/2) = 0. -/
theorem milnor_obtuso_tri (θ1 θ2 θ3 : ℝ) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h31 : θ3 < θ1 + 2 * π)
    (o3 : π ≤ θ1 + 2 * π - θ3) :
    volH (prisma (tri (e θ1) (e θ2) (e θ3))) = ENNReal.ofReal (lobachevsky ((θ2 - θ1) / 2) +
      lobachevsky ((θ3 - θ2) / 2) + lobachevsky ((θ1 + 2 * π - θ3) / 2)) := by
  have hpi := Real.pi_pos
  have s1 : giro ((θ1 + θ2) / 2) '' setor ((θ2 - θ1) / 2) = tri 0 (e θ1) (e θ2) := by
    rw [setor_tri _ _ (by linarith) (by linarith), show (θ1 + θ2) / 2 - (θ2 - θ1) / 2 = θ1 by ring,
      show (θ1 + θ2) / 2 + (θ2 - θ1) / 2 = θ2 by ring]
  have s2 : giro ((θ2 + θ3) / 2) '' setor ((θ3 - θ2) / 2) = tri 0 (e θ2) (e θ3) := by
    rw [setor_tri _ _ (by linarith) (by linarith), show (θ2 + θ3) / 2 - (θ3 - θ2) / 2 = θ2 by ring,
      show (θ2 + θ3) / 2 + (θ3 - θ2) / 2 = θ3 by ring]
  have hA : 0 < cr (e θ2) (e θ3) := by
    rw [cr_e]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hB : cr (e θ3) (e θ1) ≤ 0 := by
    rw [cr_e]; exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hC : 0 < cr (e θ1) (e θ2) := by
    rw [cr_e]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hW := W_positivo θ1 θ2 θ3 h12 h23 h31
  set S1 := giro ((θ1 + θ2) / 2) '' setor ((θ2 - θ1) / 2) with hS1
  set S2 := giro ((θ2 + θ3) / 2) '' setor ((θ3 - θ2) / 2) with hS2
  -- o triângulo e o pedaço de fora, juntos, são os dois setores
  have hN : volume ((raio (e θ1) ∪ raio (e θ2) ∪ raio (e θ3)) ∪ corda (e θ1) (e θ3)) = 0 :=
    measure_union_null (raios_nulos _ _ _ (e_ne_zero _) (e_ne_zero _) (e_ne_zero _))
      (corda_nula _ _ (e_injetiva θ1 θ3 (by linarith) h31))
  have hae : tri (e θ1) (e θ2) (e θ3) ∪ tri 0 (e θ3) (e θ1) =ᵐ[volume] S1 ∪ S2 := by
    rw [s1, s2]
    refine ae_eq_de_inclusoes hN ?_ ?_
    · rintro p (⟨a, b, c, ha, hb, hc, hs, h1, h2⟩ | ⟨a0, s, t, ha0, hs0, ht0, hs2, k1, k2⟩)
      · rcases leque_obtuso _ _ _ p a b c hA hB hC hW ha hb.le hc hs.le h1 h2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at k1 k2
        rcases leque_obtuso _ _ _ p t 0 s hA hB hC hW ht0 le_rfl hs0 (by linarith)
          (by rw [k1]; ring) (by rw [k2]; ring) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · rintro p (⟨a0, x, y, ha0, hx, hy, hs, h1, h2⟩ | ⟨a0, y, z, ha0, hy, hz, hs, h1, h2⟩)
      · simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at h1 h2
        rcases leque_obtuso_volta _ _ _ p x y 0 hA hB hC hW hx.le hy le_rfl (by linarith)
          (by rw [h1]; ring) (by rw [h2]; ring) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at h1 h2
        rcases leque_obtuso_volta _ _ _ p 0 y z hA hB hC hW le_rfl hy hz.le (by linarith)
          (by rw [h1]; ring) (by rw [h2]; ring) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  -- os dois setores
  have d12 : Disjoint S1 S2 := by
    refine Set.disjoint_left.mpr fun p h1 h2 => ?_
    have a := lado_mais _ _ (by linarith) (by linarith) p h1
    have b := lado_menos _ _ (by linarith) (by linarith) p h2
    rw [show (θ1 + θ2) / 2 + (θ2 - θ1) / 2 = θ2 by ring] at a
    rw [show (θ2 + θ3) / 2 - (θ3 - θ2) / 2 = θ2 by ring] at b
    linarith
  have v12 : volH (prisma (S1 ∪ S2)) =
      ENNReal.ofReal (lobachevsky ((θ2 - θ1) / 2)) + ENNReal.ofReal (lobachevsky ((θ3 - θ2) / 2)) := by
    rw [volH_uniao S1 S2 (mgiro _ _ (msetor _)) d12, hS1, hS2, volH_setor _ _ (by linarith) (by linarith),
      volH_setor _ _ (by linarith) (by linarith)]
  have l1 := lob_nonneg ((θ2 - θ1) / 2) (by linarith) (by linarith)
  have l2 := lob_nonneg ((θ3 - θ2) / 2) (by linarith) (by linarith)
  rcases o3.lt_or_eq with o | o
  · -- obtuso: o pedaço de fora é o setor de meio-ângulo (θ₃ − θ₁)/2
    have s3 : giro ((θ1 + θ3) / 2) '' setor ((θ3 - θ1) / 2) = tri 0 (e θ3) (e θ1) := by
      rw [setor_tri _ _ (by linarith) (by linarith), show (θ1 + θ3) / 2 - (θ3 - θ1) / 2 = θ1 by ring,
        show (θ1 + θ3) / 2 + (θ3 - θ1) / 2 = θ3 by ring, tri_troca0]
    have l3 := lob_nonneg ((θ3 - θ1) / 2) (by linarith) (by linarith)
    have hd : Disjoint (tri (e θ1) (e θ2) (e θ3)) (tri 0 (e θ3) (e θ1)) := obtuso_disjunto _ _ _ hB hW
    have hsoma := volH_uniao _ _ (by rw [← s3]; exact mgiro _ _ (msetor _)) hd
    rw [volH_congr hae, v12, ← s3, volH_setor _ _ (by linarith) (by linarith)] at hsoma
    have hT := ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsoma.symm
    rw [hT, ← ENNReal.ofReal_add l1 l2, ← ENNReal.ofReal_sub _ l3]
    congr 1
    have := lob_reflexo ((θ3 - θ1) / 2) (by linarith) (by linarith)
    rw [show π - (θ3 - θ1) / 2 = (θ1 + 2 * π - θ3) / 2 by ring] at this
    linarith
  · -- reto: o pedaço de fora é um diâmetro, de área zero
    have h3 : θ3 = θ1 + π := by linarith
    have hfora : tri 0 (e θ3) (e θ1) ⊆ raio (e θ1) := by
      rintro p ⟨a0, s, t, ha0, hs0, ht0, hs2, k1, k2⟩
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add] at k1 k2
      show (e θ1).1 * p.2 - (e θ1).2 * p.1 = 0
      rw [k1, k2, h3]
      simp only [e, Real.cos_add_pi, Real.sin_add_pi]
      ring
    have hT : tri (e θ1) (e θ2) (e θ3) =ᵐ[volume] tri (e θ1) (e θ2) (e θ3) ∪ tri 0 (e θ3) (e θ1) :=
      ae_eq_de_inclusoes (raio_nulo _ (e_ne_zero θ1)) (fun p hp => Or.inl (Or.inl hp))
        (fun p hp => hp.elim (fun h => Or.inl h) (fun h => Or.inr (hfora h)))
    rw [volH_congr (hT.trans hae), v12, ← ENNReal.ofReal_add l1 l2,
      show (θ1 + 2 * π - θ3) / 2 = π / 2 by rw [h3]; ring, lob_meio_pi, add_zero]

/-! ## Milnor para todo triângulo inscrito -/

/-- **Milnor**: o tetraedro ideal com vértice em ∞ sobre o triângulo inscrito de vértices e^(iθ₁), e^(iθ₂), e^(iθ₃)
(θ₁ < θ₂ < θ₃ < θ₁ + 2π, quaisquer) tem volume Λ(δ₁) + Λ(δ₂) + Λ(δ₃), com os meios-arcos δ₁ = (θ₂ − θ₁)/2,
δ₂ = (θ₃ − θ₂)/2 e δ₃ = (θ₁ + 2π − θ₃)/2. Se um ângulo é obtuso ou reto, gira-se a numeração dos vértices até ele cair
na posição do meio. -/
theorem milnor_tri (θ1 θ2 θ3 : ℝ) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h31 : θ3 < θ1 + 2 * π) :
    volH (prisma (tri (e θ1) (e θ2) (e θ3))) = ENNReal.ofReal (lobachevsky ((θ2 - θ1) / 2) +
      lobachevsky ((θ3 - θ2) / 2) + lobachevsky ((θ1 + 2 * π - θ3) / 2)) := by
  by_cases o3 : π ≤ θ1 + 2 * π - θ3
  · exact milnor_obtuso_tri θ1 θ2 θ3 h12 h23 h31 o3
  by_cases o1 : π ≤ θ2 - θ1
  · have h := milnor_obtuso_tri θ2 θ3 (θ1 + 2 * π) h23 h31 (by linarith) (by linarith)
    rw [e_periodo, ← tri_gira] at h
    rw [h]
    congr 1
    rw [show θ2 + 2 * π - (θ1 + 2 * π) = θ2 - θ1 by ring]
    ring
  by_cases o2 : π ≤ θ3 - θ2
  · have h := milnor_obtuso_tri θ3 (θ1 + 2 * π) (θ2 + 2 * π) h31 (by linarith) (by linarith) (by linarith)
    rw [e_periodo, e_periodo, ← tri_gira, ← tri_gira] at h
    rw [h]
    congr 1
    rw [show θ1 + 2 * π - θ3 = θ1 + 2 * π - θ3 by ring, show θ2 + 2 * π - (θ1 + 2 * π) = θ2 - θ1 by ring,
      show θ3 + 2 * π - (θ2 + 2 * π) = θ3 - θ2 by ring]
    ring
  push Not at o1 o2 o3
  exact milnor_agudo_tri θ1 θ2 θ3 h12 h23 h31 o1 o2 (by linarith)

/-- **Milnor, nos ângulos**: para α, β, γ > 0 com α + β + γ = π, o triângulo inscrito de vértices e^(−iα), e^(iα) e
e^(i(α + 2β)) tem ângulos β, γ e α nesses vértices (`angulos_do_triangulo`), e o tetraedro ideal com vértice em ∞ sobre
ele tem volume Λ(α) + Λ(β) + Λ(γ). Vale para todo triângulo: agudo, reto ou obtuso. -/
theorem milnor (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    volH (prisma (tri (e (-α)) (e α) (e (α + 2 * β)))) =
      ENNReal.ofReal (lobachevsky α + lobachevsky β + lobachevsky γ) := by
  rw [milnor_tri (-α) α (α + 2 * β) (by linarith) (by linarith) (by linarith),
    show (α - -α) / 2 = α by ring, show (α + 2 * β - α) / 2 = β by ring,
    show (-α + 2 * π - (α + 2 * β)) / 2 = γ by linarith]

/-! ## Os ângulos do triângulo: o teorema do ângulo inscrito -/

/-- O ângulo euclidiano em V entre os lados VP e VQ: arccos(⟨P − V, Q − V⟩/(|P − V|·|Q − V|)). -/
noncomputable def angulo (V P Q : ℝ × ℝ) : ℝ :=
  Real.arccos (((P.1 - V.1) * (Q.1 - V.1) + (P.2 - V.2) * (Q.2 - V.2)) /
    (√((P.1 - V.1) ^ 2 + (P.2 - V.2) ^ 2) * √((Q.1 - V.1) ^ 2 + (Q.2 - V.2) ^ 2)))

/-- O quadrado da corda de e^(ix) a e^(i(x + 2w)) é 4·sen²w. -/
lemma norma_corda (x w : ℝ) :
    (Real.cos x - Real.cos (x + 2 * w)) ^ 2 + (Real.sin x - Real.sin (x + 2 * w)) ^ 2 = 4 * Real.sin w ^ 2 := by
  have h1 := Real.cos_sub (x + 2 * w) x
  rw [show x + 2 * w - x = 2 * w by ring] at h1
  have h2 := Real.cos_two_mul w
  linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq (x + 2 * w) -
    4 * Real.sin_sq_add_cos_sq w + 2 * h1 - 2 * h2

lemma prod_cordas (x y z : ℝ) :
    (Real.cos x - Real.cos z) * (Real.cos y - Real.cos z) + (Real.sin x - Real.sin z) * (Real.sin y - Real.sin z) =
      Real.cos (x - y) - Real.cos (x - z) - Real.cos (y - z) + 1 := by
  rw [Real.cos_sub, Real.cos_sub, Real.cos_sub]
  linear_combination Real.sin_sq_add_cos_sq z

lemma id_inscrito (a b : ℝ) :
    Real.cos (2 * a) - Real.cos (2 * a + 2 * b) - Real.cos (2 * b) + 1 =
      4 * Real.sin (a + b) * Real.sin b * Real.cos a := by
  rw [Real.cos_add, Real.cos_two_mul a, Real.cos_two_mul b, Real.sin_two_mul a, Real.sin_two_mul b, Real.sin_add a b]
  linear_combination (-4 * Real.cos a ^ 2) * Real.sin_sq_add_cos_sq b

/-- **O ângulo inscrito**: no triângulo de vértices e^(iθ₁), e^(iθ₂), e^(iθ₃) (θ₁ < θ₂ < θ₃ < θ₁ + 2π), o ângulo em
e^(iθ₃) é a metade do arco de θ₁ a θ₂ (cf. Euclides, *Elementos*, III.20 e III.31; aqui para o ângulo agudo, o reto e
o obtuso). -/
theorem angulo_inscrito (θ1 θ2 θ3 : ℝ) (h12 : θ1 < θ2) (h23 : θ2 < θ3) (h31 : θ3 < θ1 + 2 * π) :
    angulo (e θ3) (e θ1) (e θ2) = (θ2 - θ1) / 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, θ2 = θ1 + 2 * a := ⟨(θ2 - θ1) / 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, θ3 = θ1 + 2 * a + 2 * b := ⟨(θ3 - θ1 - 2 * a) / 2, by ring⟩
  have hpi := Real.pi_pos
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hab : a + b < π := by linarith
  have sab := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < a + b) hab
  have sb := Real.sin_pos_of_pos_of_lt_pi hb (by linarith : b < π)
  unfold angulo
  simp only [e]
  rw [show θ1 + 2 * a + 2 * b = θ1 + 2 * (a + b) by ring, norma_corda,
    show θ1 + 2 * (a + b) = θ1 + 2 * a + 2 * b by ring, norma_corda, prod_cordas,
    show θ1 - (θ1 + 2 * a) = -(2 * a) by ring, show θ1 - (θ1 + 2 * a + 2 * b) = -(2 * a + 2 * b) by ring,
    show θ1 + 2 * a - (θ1 + 2 * a + 2 * b) = -(2 * b) by ring, Real.cos_neg, Real.cos_neg, Real.cos_neg,
    id_inscrito, show 4 * Real.sin (a + b) ^ 2 = (2 * Real.sin (a + b)) ^ 2 by ring,
    show 4 * Real.sin b ^ 2 = (2 * Real.sin b) ^ 2 by ring, Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith),
    show 4 * Real.sin (a + b) * Real.sin b * Real.cos a / (2 * Real.sin (a + b) * (2 * Real.sin b)) = Real.cos a by
      field_simp; ring,
    Real.arccos_cos ha.le (by linarith)]
  ring

/-- **Os ângulos do triângulo de `milnor`**: em e^(i(α + 2β)) o ângulo é α; em e^(−iα), β; em e^(iα), γ. -/
theorem angulos_do_triangulo (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    angulo (e (α + 2 * β)) (e (-α)) (e α) = α ∧ angulo (e (-α)) (e α) (e (α + 2 * β)) = β ∧
      angulo (e α) (e (α + 2 * β)) (e (-α)) = γ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [angulo_inscrito (-α) α (α + 2 * β) (by linarith) (by linarith) (by linarith)]; ring
  · have := angulo_inscrito α (α + 2 * β) (-α + 2 * π) (by linarith) (by linarith) (by linarith)
    rw [e_periodo] at this
    rw [this]; ring
  · have := angulo_inscrito (α + 2 * β) (-α + 2 * π) (α + 2 * π) (by linarith) (by linarith) (by linarith)
    rw [e_periodo, e_periodo] at this
    rw [this]; linarith

/-! ## O volume como número real -/

lemma lob_zero : lobachevsky 0 = 0 := by
  simp [lobachevsky]

/-- Λ é positiva em (0, π/2): pela concavidade estrita, com Λ(0) = Λ(π/2) = 0. -/
lemma lob_pos (δ : ℝ) (h0 : 0 < δ) (h1 : δ < π / 2) : 0 < lobachevsky δ := by
  have hpi := Real.pi_pos
  have ha : (0 : ℝ) < 1 - δ / (π / 2) := by rw [sub_pos, div_lt_one (by linarith)]; exact h1
  have hb : (0 : ℝ) < δ / (π / 2) := by positivity
  have h := MilnorGeral.estritamente_concava.2 (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Icc 0 (π / 2))
    (⟨by linarith, le_rfl⟩ : π / 2 ∈ Icc 0 (π / 2)) (by positivity : (0 : ℝ) < π / 2).ne ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, lob_zero, lob_meio_pi] at h
  rw [show δ / (π / 2) * (π / 2) = δ by field_simp] at h
  linarith

/-- Λ(a) + Λ(b) > Λ(a + b) quando a, b > 0 e a + b ≤ π/2: Λ é estritamente côncava e Λ(0) = 0. -/
lemma lob_super (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ π / 2) :
    lobachevsky (a + b) < lobachevsky a + lobachevsky b := by
  have hc := MilnorGeral.estritamente_concava
  have hs : 0 < a + b := by linarith
  have m0 : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by linarith⟩
  have m1 : a + b ∈ Icc 0 (π / 2) := ⟨hs.le, hab⟩
  have w1 : b / (a + b) + a / (a + b) = 1 := by rw [← add_div, div_eq_one_iff_eq hs.ne']; ring
  have w2 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_eq_one_iff_eq hs.ne']
  have h1 := hc.2 m0 m1 hs.ne (by positivity : (0 : ℝ) < b / (a + b)) (by positivity : (0 : ℝ) < a / (a + b)) w1
  have h2 := hc.2 m0 m1 hs.ne (by positivity : (0 : ℝ) < a / (a + b)) (by positivity : (0 : ℝ) < b / (a + b)) w2
  simp only [smul_eq_mul, mul_zero, zero_add, lob_zero] at h1 h2
  rw [div_mul_cancel₀ a hs.ne'] at h1
  rw [div_mul_cancel₀ b hs.ne'] at h2
  have : a / (a + b) * lobachevsky (a + b) + b / (a + b) * lobachevsky (a + b) = lobachevsky (a + b) := by
    rw [← add_mul, w2, one_mul]
  linarith

/-- **A soma de Milnor é positiva** para todo triângulo: no obtuso, Λ do ângulo obtuso é negativa, mas os outros dois
pagam por ela. -/
theorem soma_positiva (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    0 < lobachevsky α + lobachevsky β + lobachevsky γ := by
  have hpi := Real.pi_pos
  by_cases o3 : π / 2 ≤ γ
  · have := lob_super α β hα hβ (by linarith)
    have hr := lob_reflexo γ hγ.le (by linarith)
    rw [show π - γ = α + β by linarith] at hr
    linarith
  by_cases o1 : π / 2 ≤ α
  · have := lob_super β γ hβ hγ (by linarith)
    have hr := lob_reflexo α hα.le (by linarith)
    rw [show π - α = β + γ by linarith] at hr
    linarith
  by_cases o2 : π / 2 ≤ β
  · have := lob_super α γ hα hγ (by linarith)
    have hr := lob_reflexo β hβ.le (by linarith)
    rw [show π - β = α + γ by linarith] at hr
    linarith
  push Not at o1 o2 o3
  have := lob_pos α hα o1
  have := lob_pos β hβ o2
  have := lob_pos γ hγ o3
  linarith

/-- **Milnor, como número real**: o volume do tetraedro ideal sobre o triângulo de ângulos α, β, γ é exatamente
Λ(α) + Λ(β) + Λ(γ), e esse número é positivo (o `ENNReal.ofReal` do enunciado de `milnor` não corta nada). -/
theorem milnor_real (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    (volH (prisma (tri (e (-α)) (e α) (e (α + 2 * β))))).toReal =
      lobachevsky α + lobachevsky β + lobachevsky γ ∧ 0 < lobachevsky α + lobachevsky β + lobachevsky γ := by
  have hp := soma_positiva α β γ hα hβ hγ h
  exact ⟨by rw [milnor α β γ hα hβ hγ h, ENNReal.toReal_ofReal hp.le], hp⟩

#print axioms TriangulosDeMilnor.milnor_agudo_tri
#print axioms TriangulosDeMilnor.milnor_obtuso_tri
#print axioms TriangulosDeMilnor.milnor_tri
#print axioms TriangulosDeMilnor.milnor
#print axioms TriangulosDeMilnor.angulo_inscrito
#print axioms TriangulosDeMilnor.angulos_do_triangulo
#print axioms TriangulosDeMilnor.soma_positiva
#print axioms TriangulosDeMilnor.milnor_real

end TriangulosDeMilnor
