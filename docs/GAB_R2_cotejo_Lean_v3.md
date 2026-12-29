# Cotejo de R2 con la base formal · v3

**Claude · 25 de diciembre de 2026.** Sustituye a la v2. Incorpora la revisión de las 45 filas hecha por Dodo y los módulos `GAB_R2_flechas.lean` y `GAB_R2_ciclo.lean`. Documento cotejado: `FAMILIA_GAB_Dodo_R2.tex`. Base: los 21 módulos de R1 y R2 certificados en Zorin (189 consultas). No se usa nada de R3.

**Resultado.** De 45 filas, 32 son completas, 13 son consecuencias y ninguna es parcial. Las pruebas de R2 no tienen errores conocidos, pero **el teorema principal necesita una corrección de redacción** (apartado 3): le falta la condición s ≥ 4.

## 1. Cómo leer la tabla

- **Completa:** hay un teorema con el mismo contenido, o más fuerte.
- **Consecuencia:** se deduce de teoremas certificados en uno o dos pasos elementales, pero esa frase no está escrita en Lean.
- **Parcial:** el teorema pide una hipótesis de más o deja fuera parte de la afirmación.

Hipótesis comunes de Lean, salvo aviso: `RetornoEn S H` y `0 < Q S H`, con S = 2a+3b−1.

## 2. Enunciado por enunciado

### Página 1

| N.º | Afirmación de R2 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 1 | Las semillas que no escapan llegan a ciclos | Completa | `GAB5.dicotomia` |
| 2 | Infinitos parámetros con cuenca infinita, con escape exponencial y con lineal | Consecuencia | `GAB13.infinitos_parametros` da infinitos parámetros para cada paridad de Q, con cuenca infinita. No enuncia la tasa de escape: hay que unirlo con `GAB15.exponencial_R1` (Q impar) y `GAB10.lineal_exacto` (Q par) |
| 3 | Procedimiento finito que decide si las excepciones son infinitas | Completa | `GABR3.excepciones_correcta`. Da tres respuestas. Solo decide entre infinitas (`some true`) y finitas (`some false`) cuando hay retorno con Q > 0; `none` significa que no lo hay. Cuenta también n = 0, que no cambia si son finitas o infinitas |
| 4 | «Para cada parámetro con retorno» | Consecuencia | Lean pide retorno **con Q > 0**. Para s ≥ 4 equivale a tener retorno, porque p_H = ⌊(2c+S)/3⌋ ≥ 1; esa equivalencia es aritmética y no está enunciada en Lean. Para s = 2, 3 no equivale. Ver corrección 1 del manuscrito |
| 5 | H = 1, 2, o H = 3 con s impar: finitas | Completa | `GAB12.excepciones_finitas`, con retorno y Q > 0. Sin esa condición la frase es falsa en s = 2, 3. Ver corrección 1 del manuscrito |
| 6 | Ciclo 1389 → 2083 → 3124 → 2302 → 1754 → 1389 | Completa | `GABR3.ciclo_1389` |
| 7 | n_j = 660 + 2t_j, creciente, con g(n_{j+1}) = n_j | Completa | `GABR3.cadena_660` |
| 8 | 8976 → 6204 → 4356 → 3124 | Consecuencia | Tres casos de `GABR3.cadena_660`, que hay que evaluar con j = 0, 1, 2 |
| 9 | En s = 660 el escape es exponencial para casi toda semilla | Consecuencia | `GAB13.regimen_660` con k = 0: densidad de Banach uno y una desigualdad exponencial entera. No es la formulación analítica literal |

### Página 2

| N.º | Afirmación de R2 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 10 | El dominio es invariante | Completa | `GABR3.dominio`: n ≥ 1 implica g(n) ≥ 1, que equivale a y ≥ 2a |
| 11 | y = 0 es punto fijo | Completa | `GABR2.y_cero` |
| 12 | Recurrencias de c_k y T_k; H, P, Q | Completa | `GAB10.paso_rec_T`, `GAB16.equivalencia` |
| 13 | c_i impar para 1 ≤ i < H | Completa | `GAB4.c_impar` |
| 14 | Un c_i repetido da ciclo ascendente | Completa | `GABR2.tramo_repite`: tras la repetición, el contador recorre el mismo tramo k − i niveles más arriba, para siempre. `GABR2.certificado_valido` añade que no hay retorno. La v2 citaba solo el segundo |
| 15 | Si ν₂(y) < H, se llega al impar y + c_v | Completa | `GABR3.sube_c` |
| 16 | Si 2^H divide a y, escapa | Completa | `GAB6.esc_multiplo2`, para y > 0 |
| 17 | Cada flecha de G es uno o más pasos reales | Completa | `GABR3.G_real` |
| 18 | (2w+S−2)/3 ≤ G(w) ≤ (2w+R)/3 | Completa | `GABR3.G_real`, multiplicado por 3 |
| 19 | G(w) < w si w > R; los impares hasta R no salen | Completa | `GABR3.G_intervalo` |
| 20 | Evitar † equivale a acabar en ciclo | Completa | `GABR3.evita_iff_ciclo` |

En 17, 18 y 19, «no ir a †» se expresa en Lean como «2^H no divide a h(w)», que es la definición de R2.

### Página 3

| N.º | Afirmación de R2 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 21 | s par: w' = S + 2⌈3t/2⌉ es impar, mayor que w, con h(w') = G(w') = w | Completa | `GABR3.rama_par`. ⌈3t/2⌉ se escribe (3t+1)/2 |
| 22 | s impar, H ≥ 2: s ≡ 5 mód 6 y c₁ = ⌊S/3⌋ impar | Completa | `GABR3.s_mod6`, `GAB11.c_uno` |
| 23 | A = (s−2)/3, A ≡ s mód 4, p = 3A | Consecuencia | Aritmética a partir de la fila 22 |
| 24 | h omite la clase s mód 4 | Completa | `GABR3.omite_impar` |
| 25 | c_i ≡ p mód 4 para 2 ≤ i < H; G(w) ∈ W | Completa | `GAB11.c_clase4`, `GABR3.G_en_W` |
| 26 | H ≥ 3: s ≡ 5, 7 mód 8, y B impar | Consecuencia | `GAB11.S_mod8` da las clases s ≡ 5, 7 mód 8. Que B = ⌊s/4⌋ es impar sale por aritmética y no está enunciado |
| 27 | Ramas z₀ y z₁: h(z₀) = w, h(z₁) = w−A, G(z_i) = w, z_i ≥ (3w−R)/2 > w | Completa | `GABR3.ramas_impar` |
| 28 | Con i = t mód 2, z_i ≡ p mód 4 | Completa | `GABR3.eleccion` |
| 29 | Los tres pasos z₁ → w−A → 3(w−A)/2 → w | Completa | `GABR3.rama1_pasos` |
| 30 | Las preimágenes crecen sin límite | Completa | `GAB11.inversas` |
| 31 | w_j < w_{j+1} ≤ (3w_j+2)/2 ≤ 2w_j | Consecuencia | `GAB15.inversa_cota` da las dos primeras; la última es aritmética, para w_j ≥ 2 |
| 32 | Al menos 1 + ⌊log₂(Y/w₀)⌋ semillas hasta Y | Consecuencia | `GAB15.semillas_log2`: si 2^K·w₀ ≤ Y, hay al menos K+1. Falta escribir K = ⌊log₂(Y/w₀)⌋ |

### Página 4

| N.º | Afirmación de R2 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 33 | Criterio por ciclo, H ≥ 3, con R < w ≤ ⌊3R/2⌋ | Completa | `GAB11.criterio_testigo` |
| 34 | H = 3, s impar: si 4 divide a h(w), también 8 | Completa | `GABR4.cuatro_da_ocho` |
| 35 | H = 2, 3 con s impar: cada flecha ordinaria en W cumple 3t' = 2t + iB | Completa | `GABR4.flecha_ordinaria`. Solo pide que la flecha no vaya a †. No pide que w evite † después, ni Q > 0 |
| 36 | Criterio para el conjunto de todas las excepciones | Completa | `GABR3.criterio_total` |
| 37 | Ese criterio, dicho con «G evita †» | Consecuencia | `criterio_total` habla de «acaba en ciclo». Se une con la fila 20 |
| 38 | Sin testigo, y ≤ 3R/2 | Completa | `GABR3.cota_total` (total), `GAB15.cuenca_finita_cota` (por ciclo) |
| 39 | H = 1, o H = 2 con s par: y ≤ S. En el segundo caso, s ≡ 0 mód 4 y G = h | Completa | `GAB12.cota_H1`, `cota_H2_par`, `GABR3.omite_par`, `H2_par` |
| 40 | H = 2, 3 con s impar: y ≤ (3/2)^(e+1)·R | Consecuencia | `GAB12.cota_s_impar` da una cota entera más fuerte, con 2S−1 en lugar de R. Se pasa a R con `GABR3.R_ge` |

El argumento de R2 para la fila 40 (d divide a t tras e pasos, unicidad hacia atrás) es parte de la prueba. Lean llega a la conclusión sin enunciarlo por separado.

### Página 5

| N.º | Afirmación de R2 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 41 | Ciclo 4m → 6m → 9m → 6m+x₁ → 4m+x₂ → 4m | Completa | `GABR5.cinco_pasos`, `ciclo_660`, `ciclo_720`: cada flecha por separado, para todo k |
| 42 | s = 660+2592k y 720+2592k: cuenca infinita, valores de x_i, m y Q | Completa | `GAB13.familia_660`, `familia_720` (cuenca infinita, H y Q), `GABR5.valores_660`, `valores_720` (tabla de x_i), `ciclo_660`, `ciclo_720` (m), `ciclo_dominio` (dominio). Para todo k y todo (a,b) |
| 43 | Escape exponencial en la primera | Consecuencia | `GAB13.regimen_660` da una cota por escalones, sin límite. La forma de R1 sale de `GAB15.exponencial_R1` |
| 44 | Escape lineal por fases en la segunda | Consecuencia | `GAB13.regimen_720` da el incremento exacto cada 8 pasos. Fase a fase, `GABR2.incremento_fase` |
| 45 | s = 143: H 8, R 1129, P 32. s = 252: H 3, R 668, P 6. Ambos con excepciones infinitas | Consecuencia | `GABR3.datos_143`, `datos_252`, `infinitas_143`, `infinitas_252`. Los testigos 1133 y 693 no figuran en los enunciados. Que 143 y 252 sean los primeros es cálculo [E] |

## 3. Correcciones para el manuscrito

**1. Condición s ≥ 4 en el teorema principal (página 1).** R2 la pone en la página 2 («Trabajamos con s ≥ 4»), pero no en el teorema. No es solo estilo. Para s = 2 y s = 3 hay retorno con H = 1 y Q = 0, y todas las semillas acaban en ciclos, así que las excepciones son infinitas. La frase «si H es 1 o 2, las excepciones son siempre finitas» es falsa en esos dos casos. Redacción propuesta:

> **Teorema [D].** Sea s = 2a + 3b ≥ 4. Hay infinitos parámetros con cuencas excepcionales infinitas, tanto en el escape exponencial como en el lineal. Para cada parámetro con retorno existe un procedimiento finito que decide la cuestión. Si la altura máxima H del primer retorno es 1 o 2, las excepciones son siempre finitas. También lo son para H = 3 y s impar.

Con s ≥ 4, todo retorno tiene Q > 0, que es la hipótesis de Lean.

**2. Párrafo «Alcance» (página 1).** Dice que la nota está pendiente de formalización en Lean. Ya no es así. Sigue pendiente el estudio bibliográfico.

No he modificado el manuscrito.

## 4. Cómo se ha aplicado la revisión de Dodo

- **Reclasificadas a consecuencia:** 2, 9 y 26.
- **Actualizadas a completa:** 34, 35 y 41.
- **Precisadas sin cambiar de estado:** 3, 4, 5, 8, 40, 42 y 45.
- **Confirmadas como consecuencia:** 23, 31, 32, 37, 43 y 44.
- **Fila 14, única diferencia.** Dodo señala con razón que `certificado_valido` solo da ausencia de retorno. El ciclo ascendente lo enuncia directamente `GABR2.tramo_repite`, que la v2 no citaba. Con esa referencia la mantengo como completa, a falta de que Dodo lo confirme.

## 5. Fuera de Lean

- **Cálculo [E]:** el censo hasta s = 1500 (488 y 16, 486 y 15), las 60 preimágenes comprobadas y que 143 y 252 sean los primeros de cada régimen.
- **Analítico:** logaritmos, límites y tasas. Lean certifica las desigualdades enteras correspondientes.
- **Texto:** la observación de que recortar un número finito de entradas no cambia la infinitud.
- **Novedad:** Lean no la certifica. Falta el estudio bibliográfico.

## 6. Límites de este cotejo

La correspondencia entre manuscrito y Lean la han revisado Claude, que escribió los módulos, y Dodo, que leyó enunciados sin volver a ejecutar Lean. Seis enunciados principales pasaron además una lectura ciega de Gemini. Ninguna revisión humana especializada ha intervenido todavía.
