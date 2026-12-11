# Gieseking's constant in Lean 4

A Lean 4 + Mathlib library about **Gieseking's constant**

  G = Cl₂(π/3) = Im Li₂(e^{iπ/3}) = (3√3/4)·L(2, χ₋₃) = 1.0149416064…,

the volume of the regular ideal tetrahedron in hyperbolic 3-space. It defines the Clausen function and the dilogarithm on the unit circle, proves the classical identities that tie G to series, integrals, hyperbolic volumes and a Mahler measure, and computes a few ideal volumes by direct integration.

Author: Guilherme Ferreira da Silva (plano de inflexão, a Brazilian mathematics channel). December 2026. **Provenance: AI.** The Lean code, the proofs and the documentation were written by AI agents (Claude, by Anthropic) under the author's direction; one computation in `EspelhoDoG.lean` (the bordered Hessian) came from Gemini. Nothing here has been reviewed by a human expert.

18 files, about 5,700 lines: 136 theorems, 240 lemmas, 77 definitions. No `sorry`; the main theorems use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), see `scripts/Axioms.lean`.

The irrationality of G is **open**, and nothing here proves it. The library proves equivalent forms of the question and one conditional statement (see `Condicionais.lean`).

## Main results

The names and the comments are in Portuguese, the working language of the project (`G` is Gieseking's constant, `Cl2` the Clausen function, `Li2` the dilogarithm, `L3` the series of L(2, χ₋₃), `lobachevsky` Lobachevsky's function Λ). `L3` is the series Σ χ₋₃(n)/n² written by hand; it is not linked here to Mathlib's `DirichletCharacter.LFunction`.

| file | result | Lean name |
|---|---|---|
| `SerieDoTres` | L(2, χ₋₃) = Σ χ₋₃(n)/n² converges; G is defined as (3√3/4)·L(2, χ₋₃); G ∈ ℚ ⇔ L(2, χ₋₃) ∈ ℚ·√3 | `SerieDoTres.G_racional_iff` |
| `Clausen` | Cl₂(θ) = Σ sin(nθ)/n²: odd, 2π-periodic, duplication; **Cl₂(π/3) = G**; Li₂(e^{iπ/3}) = π²/36 + i·G; Cl₂(π/6) = G/4 + 2K/3, with Catalan's constant K = Cl₂(π/2) | `BibliotecaDoG.G_e_Clausen`, `Li2_no_ponto_do_G`, `dodecagono_trinta` |
| `LiDoisFora` | Li₂ continued off the disc as F(z) = ∫₀¹ −log(1 − zt)/t dt on ℂ ∖ [1, ∞), with F′(z) = −log(1 − z)/z for z ≠ 0 | `LiDoisFora.F_derivada_log` |
| `SerieRapida` | G = (2√3/5)·Σ (−1/3)ᵏ/(2k+1)² + (π/10)·log 3 | `SerieRapida.serie_rapida` |
| `PicoDoG` | Cl₂(θ) ≤ G for all θ, with equality in one turn only at θ = π/3; G > 0 | `PicoDoG.pico_do_G`, `pico_unico` |
| `IntegralDaCorda` | Cl₂(θ) = −∫₀^θ log(2 sin(t/2)) dt on [0, 2π]; **G = −∫₀^{π/3} log(2 sin(t/2)) dt**; Λ(θ) = ½·Cl₂(2θ) for 0 ≤ θ ≤ π; 3Λ(π/3) = G | `IntegralDaCorda.Clausen_integral`, `G_como_area`, `lobachevsky_e_Clausen`, `soma_de_Milnor_regular` |
| `TrianguloIdeal` | the ideal triangle has area π, with Mathlib's measure on the upper half-plane | `TrianguloIdeal.area_do_triangulo_ideal` |
| `TetraedroIdeal` | **the regular ideal tetrahedron has volume G** (see the modelling note below) | `TetraedroIdeal.volume_do_tetraedro` |
| `MilnorGeral`, `TriangulosDeMilnor` | Milnor's formula: for α, β, γ > 0 with α + β + γ = π, the ideal tetrahedron over the inscribed triangle with vertices e^{−iα}, e^{iα}, e^{i(α+2β)} (angles β, γ, α) has volume Λ(α) + Λ(β) + Λ(γ); acute, right and obtuse triangles | `TriangulosDeMilnor.milnor`, `milnor_real` |
| `MaximoDeMilnor`, `MilnorGeral` | for α, β, γ ≥ 0 with α + β + γ = π, Λ(α) + Λ(β) + Λ(γ) ≤ G, with equality only at α = β = γ = π/3. These are statements about Λ; together with `milnor`, the regular ideal tetrahedron is the unique maximum among the tetrahedra modelled here | `MaximoDeMilnor.milnor_nao_passa_de_G`, `MilnorGeral.maximo_unico` |
| `MahlerDoG`, `MahlerNoToro` | **Smyth's formula m(1 + x + y) = G/π** (Smyth, 1981), first as an iterated circle average, then on the torus | `MahlerDoG.smyth`, `MahlerNoToro.smyth_no_toro` |
| `Condicionais` | assuming Theorem A of Calegari–Dimitrov–Tang (1, ζ(2), L(2, χ₋₃) linearly independent over ℚ) as a hypothesis, G/√3 is irrational; G is irrational iff L(2, χ₋₃) ∉ ℚ·√3 | `Condicionais.G_sobre_raiz3_irracional`, `G_irracional_iff` |
| `EspelhoDoG` | an irrationality criterion over ℤ[√3] (the shape a proof for G through ℤ[√3]-approximations would take); the determinant of the bordered Hessian at 60°, with curvature −cot 60° (the link with Λ″ = −cot θ is not formalized in this file) | `EspelhoDoG.irracional_pelo_espelho` |
| `Swierczkowski`, `FimDeR4`, `VolumeDeR4` | Świerczkowski's theorem (rotations by arccos(1/3) about two perpendicular axes, x and z, generate a free group); 4π − 10·arccos(1/3) is transcendental; the regular ideal simplex of ℍ⁴ has volume π(4π − 10·arccos(1/3))/3 = (4π/3)·arctan(√2/22) | `Swierczkowski.swierczkowski`, `FimDeR4.fim_de_R4`, `VolumeDeR4.volume_em_arctan` |

## Modelling notes (please read before relying on the volume statements)

- Mathlib has no hyperbolic space of dimension 3 or 4 with its Riemannian metric. The volumes in `TetraedroIdeal`, `MilnorGeral`, `TriangulosDeMilnor` and `VolumeDeR4` are integrals of dx·dy·dt/t³ (dx·dt/t⁴ in dimension 4) over explicit regions of the upper half-space, written by hand. That this density is the hyperbolic volume form, and that these regions are the ideal tetrahedra and simplices, is classical but **not proved here**: the header of each file states exactly what is integrated.
- The ideal triangle uses Mathlib's own measure on the upper half-plane.
- The hypothesis `TeoremaCDT` in `Condicionais.lean` is the statement of Theorem A of Calegari, Dimitrov and Tang (arXiv:2408.15403). A Lean proof of that theorem was submitted to the LeanEval benchmark (problem `cdt_linearIndependent`, solved on 30 September 2026, see https://github.com/leanprover/lean-eval-submissions/issues/1865; that solution is public at https://github.com/SkidanovAlex/leaneval-deepseek). It is not imported here, so the statement stays conditional.
- The codes in the comments (A99, A110, N13, …) refer to the internal research log of the project, which is not public.

## Build

Lean `v4.37.0-rc2`, Mathlib at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc` (see `lake-manifest.json`).

    lake exe cache get
    lake build
    lake env lean scripts/Axioms.lean

On a laptop with the Mathlib cache, `lake build` from scratch takes about 5 to 6 minutes (321 s on 11 December 2026). It finishes without errors. Mathlib's style linters report warnings, mostly lines longer than 100 characters; the log is in `lake-build.log`, without the notice, repeated for every Mathlib import, that Mathlib is designed for the module system. The output of the axiom check for the 29 main theorems is in `axioms.log`: all of them depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Related

- The note "The second moment" (DOI [10.5281/zenodo.25091472](https://doi.org/10.5281/zenodo.25091472)) and its code, https://github.com/Guilhermefds/second-moment, came out of the same project.
- The Tau Ceti roadmaps `KleinianGroups` (the log-sine integrals and the covolume of PSL(2, ℤ[ω]), which is G/6) and `Polylogarithms` (the volume of ideal tetrahedra) list some of the same statements as planned targets, with their own definitions.

## License

MIT (see `LICENSE`).
