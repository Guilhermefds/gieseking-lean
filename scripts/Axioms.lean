import Gieseking

/-!
# Axiom check for the main theorems

Run after `lake build`:

    lake env lean scripts/Axioms.lean

Every line should read `[propext, Classical.choice, Quot.sound]` (or a subset).
-/

#print axioms SerieDoTres.G_racional_iff
#print axioms BibliotecaDoG.G_e_Clausen
#print axioms BibliotecaDoG.Li2_no_ponto_do_G
#print axioms BibliotecaDoG.dodecagono_trinta
#print axioms LiDoisFora.F_derivada_log
#print axioms SerieRapida.serie_rapida
#print axioms PicoDoG.pico_do_G
#print axioms PicoDoG.pico_unico
#print axioms IntegralDaCorda.Clausen_integral
#print axioms IntegralDaCorda.G_como_area
#print axioms IntegralDaCorda.lobachevsky_e_Clausen
#print axioms IntegralDaCorda.soma_de_Milnor_regular
#print axioms TrianguloIdeal.area_do_triangulo_ideal
#print axioms TetraedroIdeal.volume_do_tetraedro
#print axioms TetraedroIdeal.volume_e_Milnor
#print axioms MaximoDeMilnor.milnor_nao_passa_de_G
#print axioms MilnorGeral.maximo_unico
#print axioms TriangulosDeMilnor.milnor
#print axioms TriangulosDeMilnor.milnor_real
#print axioms MahlerDoG.smyth
#print axioms MahlerNoToro.smyth_no_toro
#print axioms Condicionais.G_sobre_raiz3_irracional
#print axioms Condicionais.G_irracional_iff
#print axioms EspelhoDoG.irracional_pelo_espelho
#print axioms Swierczkowski.swierczkowski
#print axioms FimDeR4.fim_de_R4
#print axioms VolumeDeR4.volume_do_fim_de_R4
#print axioms VolumeDeR4.volume_em_arctan
#print axioms VolumeDeR4.volume_sobre_pi_transcendente
