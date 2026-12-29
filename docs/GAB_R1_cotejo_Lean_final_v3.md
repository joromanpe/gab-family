# Cotejo de R1 con la base formal · versión definitiva

**Claude · 26 de diciembre de 2026.** Sustituye a la v5. Incorpora las cinco precisiones de Dodo (filas 15, 26, 33, 36 y 58), el paso de la fila 45 a completa y los cuatro ajustes del manuscrito, ya aplicados. Contesta además la petición de revisión del §8 (apartado 5). Documento cotejado: `FAMILIA_GAB_Dodo_R1_final_v3.md`. No se usa nada de R3.

**Resultado.** De 61 filas, 39 son completas, 22 son consecuencias y ninguna es parcial. No se conocen errores matemáticos en R1. El teorema principal del §1 está cubierto, con las tasas en forma entera.

**Base congelada de R1 y R2.** 24 módulos compilados, 212 consultas de axiomas limpias y seis auditorías ciegas superadas. Son tres cosas distintas, y el apartado 3 las separa.

## 1. Cómo leer la tabla

- **Completa:** hay un teorema con el mismo contenido, o más fuerte.
- **Consecuencia:** se deduce de teoremas certificados en uno o dos pasos elementales, pero esa frase no está escrita en Lean.
- **Parcial:** el teorema pide una hipótesis de más o deja fuera parte de la afirmación.

Hipótesis de Lean en los regímenes de escape: `RetornoEn S H` y `0 < Q S H`, con S = 2a+3b−1.

## 2. Enunciado por enunciado

### §1. Resultado

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 1 | Certificado finito en 10(s−1)⁴+1 niveles, si s ≥ 4 | Completa | `GABR2.certificado_finito` |
| 2 | Ascendente: toda órbita termina en un ciclo | Completa | `GABR2.ascendente_todo_ciclos`, para todo (a,b) |
| 3 | Ascendente: el número de ciclos es finito | Consecuencia | `GAB5.ciclos_finitos` da una cota M que toda órbita alcanza; de ahí salen a lo sumo M+1 ciclos. Para (0,0), `GABR2.ciclos_s0` |
| 4 | s = 2, 3: infinitos ciclos de dos elementos | Completa | `GABR1.infinitos_s2`, `infinitos_s3` |
| 5 | Escalera y ruptura: escapa un conjunto de densidad natural 1 | Completa | `GAB6.escape_densidad_uno` |
| 6 | Escalera: el escape es lineal | Completa | `GAB10.lineal_exacto`, `lineal_dos_lados` |
| 7 | Ruptura: el escape es exponencial | Consecuencia | `GAB15.exponencial_R1`, desigualdad entera |
| 8 | El resto acaba en ciclos | Completa | `GAB5.dicotomia` |
| 9 | Esos ciclos son un número finito | Consecuencia | `GAB10.ciclos_finitos_retorno`, como cota M |
| 10 | liminf log g^t(n)/t ≥ log(3/2)/(P+1) | Consecuencia | `GAB15.exponencial_R1`. El límite no está en Lean |
| 11 | Excepciones hasta X: O(X^α), α = log(3^H−1)/log 3^H | Consecuencia | `GAB8.excepciones_fuerte`, en enteros |

### §2. Coordenada, autómata y traslación

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 12 | En y = n+2a−1, g es h en impares y 3y/2 en pares | Completa | `GAB4.puente`, `puente_iter` |
| 13 | y = 0 solo si a = 0, n = 1, y es fijo | Completa | `GABR2.y_cero` |
| 14 | Reglas del autómata | Completa | `GAB16.paso`, `contador` |
| 15 | Traslación: diferencia 2^j·3^(L−j)·m, también con base positiva | Consecuencia | `GAB16.traslada`, con estas condiciones exactas: (1) el primer paso de la copia sube; (2) para 0 < t < n el prefijo está a altura ≥ 1; (3) para t ≤ n no sobrepasa L. Con m impar y base ≥ 1, la condición (1) es inmediata por las reglas del autómata, pero no está enunciada aparte |
| 16 | A altura j se obtiene una clase módulo 2^(j+1)·3^(L−j) | Consecuencia | Sale de la fila 15 variando m |

### §3. La recurrencia

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 17 | c_k impar para k > 0, antes del retorno | Completa | `GAB4.c_impar` |
| 18 | p_k > 0 si s ≥ 4 | Consecuencia | De `GAB5.c_nonneg` |
| 19 | T_k es el instante de la primera subida de k a k+1; la primera llegada a altura k tiene desplazamiento p_k | Consecuencia | `GAB16.llegada` (altura ≤ k hasta T_k) y `va_sube` |
| 20 | c_k = p_k + c_r, T_k = T_{k−1}+1+r+T_r si r < k | Completa | `GAB10.paso_rec_T` |
| 21 | Retorno: H, P, Q y D = 3^H·Q, con 3^H divisor de D | Completa | `GAB16.equivalencia` |
| 22 | El primer retorno baja directamente desde la primera llegada a la altura máxima | Consecuencia | `GAB16.va_sube` y `descenso`. Está usado dentro de `vuelta_de_retorno` |
| 23 | Q impar rompe; Q par repite sumando 2^j·3^(H−j)·Q por vuelta | Completa | `GAB16.ruptura_iff`, `escalera` |
| 24 | c_i ≤ (S/2)((5/3)^i − 1) antes del retorno | Completa | `GAB7.crecimiento_hasta`, multiplicado por 2·3^i |
| 25 | c_k ≤ 20S⁴ antes del retorno | Completa | `GABR2.cota_20` |
| 26 | Con S ≥ 3 (s ≥ 4), si no hay retorno en los niveles 1 a 10S⁴+1, dos de esos niveles i < k tienen c_i = c_k | Completa | `GABR2.repeticion`, con la hipótesis S ≥ 3 y 1 ≤ i < k ≤ 10S⁴+1 |
| 27 | Esa repetición certifica el ciclo ascendente | Completa | `GABR2.tramo_repite` |
| 28 | s = 0: desplazamiento −1, y sube siempre | Consecuencia | `GABR2.c_s0` y `sin_retorno_s0`, con `GAB16.ascendente_iff` |
| 29 | s = 2, 3: h(0) = 0 y hay lazo | Consecuencia | h(0) = 0 es cálculo directo. Con `GAB16.escalera` y Q = 0, el recorrido se repite sin cambio |
| 30 | s = 2, 3: 3m ↔ 2m en y, para todo m impar positivo | Completa | `GABR1.ciclo_s2`, `ciclo_s3`, en la variable n, con m = 2k+1 |
| 31 | s = 1 no es representable | Completa | `GABR2.s_representable` |

Las desigualdades intermedias con p^(3/4) no están enunciadas. Lean llega a la fila 25 con `GABR2.dos_casos`.

### §4. Escape

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 32 | w = 3^H·m, m impar, pasa a w + D en P pasos | Completa | `GAB10.bloque_P` |
| 33 | Con retorno y Q > 0, todo y > 0 múltiplo de 2^H escapa, es decir, g^t(n) → ∞ | Completa | `GAB6.esc_multiplo2` da la órbita de y no acotada. La conjugación `GAB4.puente_iter` (y = n+2a−1) lo pasa a n, y por la dicotomía `GAB5.dicotomia` tiende a infinito. `GAB6.tiende_de_esc` enuncia el paso de «no acotada en y» a «g^t(n) → ∞» |
| 34 | Escalera: incremento 2^j·3^(H−j)·Q en la fase j de cada vuelta | Completa | `GABR2.incremento_fase` |
| 35 | Ruptura: w' = (3/2)^r(w+D), impar y múltiplo de 3^H, con r = ν₂(w+D) | Consecuencia | `GAB10.bloque_P` seguido de `GAB4.bajada`. `GAB10.salto` da otra versión: bloques de a lo sumo P+1 pasos con ganancia ≥ 3/2 |
| 36 | Si w = 3^H·m con m positivo e impar, en los pasos 0 ≤ ℓ ≤ P el valor es al menos (2/3)^H·w = 2^H·m | Completa | `GAB15.bloque_ge`, con retorno en H, S ≥ 0, m > 0 y m impar |
| 37 | y_t ≥ w₀(3/2)^(−H−1)(3/2)^(t/(P+1)), **desde la primera entrada** w₀ | Completa | `GABR6.cota_primera_entrada`: en ruptura, si n escapa, la primera entrada existe, es única y la cota vale desde ella para todo t. `GABR6.cota_desde_objetivo` la da también desde cualquier y > 0 múltiplo de 2^H |

### §5. Las demás semillas

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 38 | La órbita llega al impar y + c_v | Consecuencia | `GABR3.sube_c` con retorno. Sin retorno, `GAB4.bajada` y `GAB10.copia_T` |
| 39 | F(y) = ⌊(2y+2c_v+S)/3⌋ es un tramo de la órbita real | Completa | `GABR2.formula_F`, con y sin retorno |
| 40 | C es finito | Completa | `GAB5.c_acotada` sin retorno; con retorno, `GAB11.Cmax` y `c_le_Cmax` |
| 41 | F(y) < y si y > 2C+S | Completa | `GABR2.descenso_F` |
| 42 | El intervalo 0 ≤ y ≤ max(1, 2C+S) es invariante | Consecuencia | `GABR2.intervalo_F` para S ≥ 0. Para s = 0 queda F(1) = 0, cálculo directo |
| 43 | Cada ciclo sin entrada en el objetivo corta ese intervalo | Consecuencia | `GAB10.vuelve` con retorno. Sin retorno, filas 39 a 42 |

### §6. Densidad

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 44 | Paso 1: si 3^H divide a y + c_v, la órbita escapa | Consecuencia | `GABR3.sube_c` y `GAB10.diverge_iff_alcanza` |
| 45 | Paso 2: la diferencia M·3^k·b pasa a M·2^i·3^(k−i)·b en i pasos acelerados | Completa | `GABR7.paso2`, con k = i + d y d ≥ 0. Hipótesis: la órbita acelerada de referencia no ha alcanzado el objetivo en los instantes j < i. No pide retorno |
| 46 | Paso 3: exactamente una de las 3^H subclases proporciona un valor y_k + c_v divisible por 3^H **en el instante examinado k** | Completa | `GABR7.exactamente_una`: de las 3^H subclases, exactamente una da y_k + c_v divisible por 3^H en el instante examinado k. `GABR7.exactamente_una_familia` lo pasa a las semillas de g_ab. Contando todos los pasos reales del tramo es falso: `GABR7.lectura_amplia_falsa` (s = 16) |
| 47 | Tras b bloques sobreviven a lo sumo M(q−1)^b **clases** módulo Mq^b | Completa | `GABR8.criba_clases_Mq`, con `GABR8.clase_bien_definida` (sobrevivir depende solo de la clase). No necesita la hipótesis de retorno. El recuento de semillas por ventana ya estaba en `GAB8.criba_3` y `excepciones_ventana` |
| 48 | N(Y) ≤ M(q−1)^b(Y/(Mq^b)+1) | Consecuencia | `GABR2.ventanas`, tomando el número de ventanas necesario |
| 49 | N(Y) ≤ (q+M)·Y^(log_q(q−1)) | Consecuencia | `GABR2.recuento_y`, en enteros, con b = ⌊log_q Y⌋ |
| 50 | Vale igual en la variable n, y para escaleras | Completa | `GAB8.excepciones_fuerte`, sin condición sobre la paridad de Q. Constante propia |

### §7 y §8. Rupturas, alturas y cuencas

| N.º | Afirmación de R1 | Estado | Teorema y diferencias |
|---:|---|---|---|
| 51 | P = 2, 4, 6 obliga a H = P/2 | Completa | `GABR2.forma_corta` |
| 52 | El recorrido son H subidas seguidas y H bajadas | Consecuencia | `GABR2.puro_iff` da los x_i impares, que obligan a subir; la bajada es la fila 22 |
| 53 | Criterio: x_1, …, x_{H−1} impares y x_H ≡ 2^H mód 2^(H+1) | Completa | `GABR2.ruptura_corta_iff`, escrito como «2^H divide a x_H y el cociente es impar» |
| 54 | Sumar 2·6^H a s cambia x_i en 2^(H+1)·3^(H−i)·(3^i−2^i), y conserva el criterio | Completa | `GABR2.traslacion_s`, `ruptura_traslada` |
| 55 | Residuos módulo 12, 72 y 432 | Completa | `GABR2.tabla_2`, `tabla_4`, `tabla_6` |
| 56 | Trayectorias de s = 23, 24 y 36 | Completa | `GABR2.trayectoria_23`, `trayectoria_24`, `trayectoria_36` |
| 57 | Hay rupturas y escaleras de altura arbitraria, para infinitos s | Completa | `GABR2.altura_arbitraria` |
| 58 | Familia explícita s = 1+3^(H−1)·L. **Antes del retorno** (i < H), x_i = (3^i−2^i)·3^(H−1−i)·L. **Último término** (i = H), x_H = ⌊(3^H−2^H)·L/3⌋ | Consecuencia | `GABR2.x_familia` da la primera fórmula y `GABR2.x_final` la segunda, las dos para todo entero L. `GABR2.existe_L` da valores de L tan grandes como se quiera en la congruencia. No está enunciado que **todo** L de la congruencia sirva |
| 59 | Seis cuencas: listas exactas de semillas que no escapan | Completa | `GABR1.cuenca_s7`, `cuenca_s8`, `cuenca_s9`, `cuenca_s23`, `cuenca_s24`, `cuenca_s36` |
| 60 | Las demás semillas de esos seis casos escapan exponencialmente | Consecuencia | Los mismos teoremas, con la desigualdad entera |
| 61 | s = 5: c₁ = 1 y c_v = 3 desde v = 2 | Completa | `GABR2.ejemplo_s5` |

## 3. Base congelada

### Qué se cuenta en cada caso

| Concepto | Qué es | R1 y R2 | R3 (aparte) | Total |
|---|---|---:|---:|---:|
| **Módulo compilado** | Un archivo .lean que Lean acepta entero, con código 0 | 24 | 2 | 26 |
| **Consulta limpia** | Un `#print axioms` sobre un teorema, cuya respuesta solo contiene propext, Classical.choice o Quot.sound, o ninguno | 212 | 48 | 260 |
| **Auditoría ciega** | Gemini lee un enunciado anonimizado y dice qué afirma, sin saber de dónde viene | 6 | No contadas aquí | 6 |

Compilar no basta por sí solo, porque Lean acepta un archivo con sorry y solo da un aviso. La consulta confirma que un teorema concreto no depende de sorry ni de axiomas extra. Además, ninguno de los 24 archivos contiene sorry, admit, axiom ni native_decide en su código. Hay varias consultas por módulo, así que las dos cifras no se suman ni se comparan. Los módulos de R3 (N17 y N18) no forman parte de esta base.

### Los 24 módulos

| N.º | Módulo | Consultas limpias | SHA-256 |
|---:|---|---:|---|
| 1 | `GAB_N1.lean` | 8 entre N1 y N2 | `6d38b7876ba08e73db50cab29e2113a92864633171bca98e9cb894acf4248020` |
| 2 | `GAB_N2.lean` | (incluidas arriba) | `be0c5128a8223e532a4adceea2651f10c9db3e28f68a87e11837325a38bc2ca2` |
| 3 | `GAB_N3.lean` | 6 | `0e071e63b6a40286f87220443241a5597bc551c07daa15a20468520ed836f1dc` |
| 4 | `GAB_N4.lean` | 9 | `2af5b6f54fb108a072a239296801fbc2ba501ae71e40774e83c7079e65500f0c` |
| 5 | `GAB_N5.lean` | 6 | `5452f02bb2413179b49fc7d67d25af47d4ec87e7bca26e5f12d025141754e181` |
| 6 | `GAB_N6.lean` | 6 | `a04c2cb6b72e5695e4394b816388c99e8f891b34b306021b944c7a93bd330b86` |
| 7 | `GAB_N7.lean` | 5 | `2fd1d39b03cede0454096f989b5de94585b80a14485fd490ce0b0bd24b88e22c` |
| 8 | `GAB_N8.lean` | 6 | `09b45895ed0bd5f146948d260959196d080ff0ceb464908b0f830adfe2c0c52e` |
| 9 | `GAB_N9.lean` | 5 | `4d5e3b5cac8ec12655d05ff40c193a08e6f64b741ff3df3d435b9a2615997e86` |
| 10 | `GAB_N10.lean` | 7 | `093a0c254a883966fac68d3536fa4660dbb976e12292371ce9c18c1158cce72b` |
| 11 | `GAB_N11.lean` | 6 | `79bb9ab54c16f2eb8d3ef226b1460680b6a5c7d61658d138aba16ef8b0250b5c` |
| 12 | `GAB_N12.lean` | 6 | `0df855a139e90abad8801029b2cf25886ad78e4e166dc9efd77849ca03e4365e` |
| 13 | `GAB_N13.lean` | 7 | `d792a0917b220cda725cd59b6e1a60b2486a4daf5172bd3cefb53d275cc5feca` |
| 14 | `GAB_N14.lean` | 8 | `6381728907f0b19b7166b953659d937238b2671915d24dd27c0a2f204db400c0` |
| 15 | `GAB_N15.lean` | 8 | `8662c40ad18be6fffe0def098fdffb743390c8ad490d70bdd0123c613f92ca0e` |
| 16 | `GAB_N16.lean` | 8 | `a3213d3ca8d5078cf06cd64aa2de32722deef30d305dc9e9b58add3c13e58df7` |
| 17 | `GAB_R1_cierre.lean` | 17 | `3d5b1b8752a9e226f591115c1a279d26bcf8dd5555ab9db30aa17fc103b16682` |
| 18 | `GAB_R1_cierre2.lean` | 27 | `5befddbe2346da2e33ea5eb0ed3d72379d0b7bcefde8a541d05dc24a2bb604f5` |
| 19 | `GAB_R2_cierre.lean` | 29 | `f0920b69f278dcf212f687c3c2c273c25eda35727e2c4b05f74b51a52f2f2c03` |
| 20 | `GAB_R2_flechas.lean` | 4 | `a3dd693d2052bde2cc9bdb9ca3cc19d9a2cdeedb177080d888056fa3289b1004` |
| 21 | `GAB_R2_ciclo.lean` | 11 | `e3181d13059bdf051efef69f4ebf2ba6cbe968e1b9679074abc81d1f9bfc4be8` |
| 22 | `GAB_R1_entrada.lean` | 8 | `6ea57b9dd8aef11c11ee7555c4dcf2edc52a5f65a8aec04fd8a4af9970e7949c` |
| 23 | `GAB_R1_subclase.lean` | 8 | `b2472f2d0b1e15eeeae5f401143cf52b41f3a2352a31e78fd91dc36571ab1847` |
| 24 | `GAB_R1_criba.lean` | 7 | `bb478a44e9b45fbd3c83735a249134ee7a0b65fcf810adaabb3de70e09d7b8f9` |
| | **Total: 24 módulos** | **212** | |

Las cuentas de N3 a N16 y de los ocho módulos de cierre salen de sus archivos de consultas. La de N1 y N2 es la diferencia hasta el balance acumulado, por eso se da junta. Los SHA-256 están calculados sobre las copias de Claude. Lean 4.30.0-rc2 en Zorin.

### Las seis auditorías ciegas

| N.º | Teorema leído |
|---:|---|
| 1 | `GAB5.clasificacion` |
| 2 | `GAB9.ley_cero_uno_banach` |
| 3 | `GAB11.criterio_testigo` |
| 4 | `GAB15.exponencial_R1` |
| 5 | `GAB16.equivalencia` |
| 6 | `GABR3.excepciones_correcta` |

### Documentos de la base

| Documento | SHA-256 |
|---|---|
| `FAMILIA_GAB_Dodo_R1_final_v3.md` | `3963132831dfa35586b2b4e9a6084e0268db8d67a779521c9e1ff0a65f0df471` |
| `FAMILIA_GAB_Dodo_R2_v2.tex` | `8d99f4625e2e8149dfcca10d6a364b60b1998ef82c0f425fa79acc77ca6afa3c` |
| `GAB_R2_cotejo_Lean_v3.md` | `fe9aaca076fb987a352ac06d8911a1d755ee10cd30e2bc5306e8157cf66190fb` |

Los dos documentos de R2 quedan como Dodo los aprobó. El cotejo de R2 cita 21 módulos y 189 consultas porque es anterior a los tres últimos módulos, que son de R1. Las dos correcciones que pide su apartado 3 ya están en la v2 del manuscrito.

## 4. Tabla de cambios verificables

### Manuscrito: de `FAMILIA_GAB_Dodo_R1.md` a `FAMILIA_GAB_Dodo_R1_final_v3.md`

Original: `b0405b1d817c54d076259ebe11e63a790ae874fc1e6efb6a696f280f25b63cd7`

| Id | Sitio | Texto que desaparece | Texto que aparece | Motivo |
|---|---|---|---|---|
| M1 | Encabezado | «23 de diciembre de 2026 · Nota para revisión matemática» | «Versión definitiva · 26 de diciembre de 2026» | Fecha y versión |
| M2 | Encabezado | «ni se ha formalizado la nota en Lean» | «cotejadas una a una con una base formal en Lean 4» | Ajuste 2 |
| M3 | §2, lema de traslación | Nada, es un añadido | «**Condiciones exactas del lema.**» | Fila 15, `GAB16.traslada` |
| M4 | §3, repetición | «Si el retorno no ocurre antes, dos niveles positivos» | «Sea $S\ge3$, es decir, $s\ge4$.» | Fila 26, `GABR2.repeticion` |
| M5 | §4, escape | Nada, es un añadido | «**[F] Qué significa escapar.**» | Fila 33, `GAB6.esc_multiplo2`, `GAB4.puente_iter`, `GAB5.dicotomia` |
| M6 | §4, cota en el bloque | «a los $\ell\le P$ primeros pasos el valor» | «sea $w=3^Hm$ con $m$ positivo e impar» | Fila 36, `GAB15.bloque_ge` |
| M7 | §6, hipótesis | «Supongamos que hay retorno.» | «Supongamos $s\ge4$ y que hay retorno.» | Ajuste 1 |
| M8 | §6, paso 3 | «Exactamente una subclase da un múltiplo de $q$» | «Exactamente una de las $3^H$ subclases proporciona» | Ajuste 4, fila 46, `GABR7.exactamente_una` y `lectura_amplia_falsa` |
| M9 | §7, altura arbitraria | «Finalmente $x_H=» | «hay dos fórmulas distintas» | Fila 58, `GABR2.x_familia` y `x_final` |
| M10 | §8, límites | «Queda abierta aquí la finitud universal» | «R2 la resolvió en sentido negativo.» | Ajuste 3, `GAB13.infinitos_parametros` |
| M11 | §8, copia del prefijo | «**Una comprobación para revisión externa.**» | «que la versión original pedía revisar, está comprobada en Lean» | Decisión del §8, apartado 5 |

**Cómo comprobarlo.** Cada texto que desaparece está una vez en el original y ninguna en la versión final. Cada texto que aparece está una vez en la final y ninguna en el original. Fuera de estos once cambios, los dos archivos son idénticos, incluido el verificador del apéndice.

### Cotejo: de la v5 a esta versión

| Id | Fila | Qué se precisa | ¿Cambia el estado? |
|---|---:|---|---|
| C1 | 15 | Condiciones exactas del lema | No |
| C2 | 26 | Hipótesis S ≥ 3 y rango de niveles | No |
| C3 | 33 | Dicotomía y conjugación citadas | No |
| C4 | 36 | m positivo e impar | No |
| C5 | 45 | Pasa de consecuencia a completa, con sus hipótesis | Sí, a completa |
| C6 | 46 | Redacción aprobada por Dodo | No |
| C7 | 58 | Dos fórmulas separadas | No |

Las otras 54 filas son idénticas a las de la v5. Los apartados 3, 4 y 5 son nuevos.

## 5. La copia del prefijo (petición del §8)

**Pregunta.** En el §3, con r = ν₂(p_k) < k, se baja hasta altura k−r con valor 3^r·m, m = p_k/2^r impar, y desde ahí se copia el prefijo original hasta T_r. ¿Está justificado en todos los casos, incluidos los rebotes?

**Respuesta: sí.** `GAB10.paso_rec_T` solo no basta, porque da la recurrencia de los números y no dice nada del recorrido. Hacen falta los tres teoremas siguientes.

| Extremo | Teorema | Hipótesis | Qué concluye |
|---|---|---|---|
| Recurrencia | `GAB10.paso_rec_T` | 2^k no divide a p_k | Existen r < k y m impar con p_k = 2^r·m, c_k = p_k + c_r y T_k = T_{k−1}+1+r+T_r |
| Copia de todos los estados | `GAB16.traslada` | (1) el primer paso de la copia sube; (2) el prefijo está a altura ≥ 1 para 0 < t < n; (3) no pasa de L para t ≤ n | Para **todo** t ≤ n: si el contador está en (j, z), la copia desde (B, 3^L·m) está en (B+j, z + 2^j·3^(L−j)·m) |
| Sin retorno intermedio e instante exacto | `GAB16.llegada` | 2^i no divide a p_i para 1 ≤ i < H, y k < H | Tras T_k pasos el contador está en (k, c_k), y para 0 < t ≤ T_k su altura está entre 1 y k |

**Las hipótesis encajan.** Se aplica `traslada` con n = T_r, L = r y B = k−r.

- **(1)** B ≥ 1 porque r < k, y 3^r·m es impar porque m lo es. A altura positiva, un valor impar sube.
- **(2) y (3)** Son la conclusión de `llegada` para el nivel r, que es menor que k. No hay círculo, porque la inducción es sobre el nivel.
- **Final de la copia.** En t = T_r el contador está en (r, c_r), así que la copia acaba en (k, c_r + 2^r·m) = (k, c_r + p_k) = (k, c_k).
- **Rebotes.** Son los casos con 0 < r < k y T_r > 0. El argumento no los trata aparte, y con r = 0 el prefijo es vacío.
- **Primera subida.** La altura no pasa de k hasta T_k, luego no hubo antes una subida de k a k+1. `GAB16.va_sube` da la subida en el paso siguiente.
- **Divisibilidad.** `GAB16.vuelta_de_retorno` usa `llegada` y concluye que la primera vuelta a cero tiene desplazamiento 3^H·Q.

**Comprobaciones.** Con Lean se ha verificado que los enunciados encajan así, sin hipótesis añadidas y con axiomas estándar. Es una prueba de encaje, no un módulo de la base ni parte de las 212 consultas. Por cálculo, para S de 3 a 3000, se han contrastado los estados del contador uno a uno en 44 857 casos con r < k, de ellos 17 166 con r > 0, sin ningún fallo.

## 6. Fuera de Lean

- **Cálculo [E]:** el censo hasta s = 100 000 y las comprobaciones del verificador.
- **Analítico:** logaritmos, límites y tasas. Lean certifica las desigualdades enteras correspondientes.
- **Novedad:** prioridad bibliográfica y relación con Leigh. Lean no las certifica.

## 7. Límites de este cotejo

La correspondencia entre manuscrito y Lean la han revisado Claude, que escribió los módulos, y Dodo, que leyó las 61 filas y los registros de compilación sin volver a ejecutar Lean. Seis enunciados principales pasaron además una lectura ciega de Gemini. Ninguna revisión humana especializada ha intervenido todavía, y falta completar el estudio bibliográfico.
