# gab-family

**Escape y cuencas excepcionales infinitas en una familia equilibrada de funciones de Collatz generalizadas.**
Base formal de las rondas R1 y R2, congelada el 26 de diciembre de 2026.

José Luis Román Pérez · Investigador independiente, Asturias, España · ORCID [0009-0007-4342-1592](https://orcid.org/0009-0007-4342-1592)

English version: [README.md](README.md)

## Las funciones

Con a y b enteros no negativos y n ≥ 1:

```
g(n) = floor(3n/2) + a   si n es impar
g(n) = floor(2n/3) + b   si n es par
```

En la variable desplazada y = n + 2a − 1, la regla depende de un solo número, s = 2a + 3b; a solo interviene en el desplazamiento y en el punto de partida. Vista como función de seis ramas módulo 6, el producto de los multiplicadores es 6⁶ = d^d: los factores 3/2 y 2/3 se compensarían exactamente, en media geométrica, si todos los restos se visitaran por igual. Eso significa aquí «equilibrada». El caso s = 1, que no sale con ningún par (a, b), es el ejemplo de Chris Smyth (1993) recogido por Matthews, en el que todas las órbitas acaban en un ciclo.

## Un caso que se comprueba a mano

Con a = 2 y b = 1, sea y = n + 3, así que y ≥ 4. Entonces y pasa a 3y/2 si es par y a floor((2y+6)/3) si es impar.

- Si y = 3m es impar, los dos valores siguientes son 2m + 2 y 3m + 3. La órbita sigue siendo múltiplo de 3 y crece sin fin.
- Si y es par, al multiplicar por 3/2 hasta que sea impar sale un múltiplo impar de 3, y también crece sin fin.
- Si y es impar y al menos 7, el siguiente es menor pero al menos 6, así que pronto cae en uno de los casos anteriores. Solo queda y = 5, que es fijo.

Por tanto, todos los n se van a infinito salvo n = 2.

## Qué está demostrado

Para s ≥ 4, una recurrencia corta lo decide todo. Se empieza con c₀ = 0. Para k = 1, 2, … sea pₖ = floor((2cₖ₋₁ + s − 1)/3), y sea 2^r la mayor potencia de 2 que divide a pₖ. Si r < k, se pone cₖ = pₖ + c_r y se sigue. Si r ≥ k, hay *retorno* a la altura H = k.

Todos los resultados de esta tabla suponen s ≥ 4. Las *excepciones* son los valores iniciales que no se van a infinito cuando hay retorno.

| | Resultado | Dicho de forma sencilla |
|---|---|---|
| A | Dicotomía | Con retorno, los valores iniciales cuyas órbitas se van a infinito tienen densidad de Banach uno, y todas las demás órbitas acaban en un número finito de ciclos. Sin retorno, todas acaban en ciclos, y también son un número finito. |
| B | Certificado finito | Si hay retorno, llega antes de la altura 4(s−1). Si no lo hay, una repetición cᵢ = cₖ, como muy tarde en el nivel 10(s−1)⁴ + 1, lo certifica. |
| C | Cuántas excepciones | Con retorno, de los números de cualquier intervalo de longitud X, como mucho del orden de X^α no se van a infinito, con α = log(3^H − 1)/log(3^H) < 1. |
| D | Velocidad | Con retorno, toda órbita que escapa crece de forma lineal si p_H/2^H es par y al menos exponencial si es impar. |
| E | Cuencas infinitas | Con H ≤ 2, y con H = 3 si s es impar, las excepciones son finitas. Con H ≥ 3 hay una prueba finita, para cada ciclo, de si atrae infinitos valores iniciales. Un procedimiento finito decide además, para cada función con retorno, si sus excepciones son infinitas. |
| F | Infinitas funciones así | Para todo entero k ≥ 0, s = 660 + 2592k y s = 720 + 2592k tienen un ciclo con cuenca infinita de densidad cero. El escape es al menos exponencial en la primera familia y lineal en la segunda. Con a = 0 y b = 220 el ciclo es 1389 → 2083 → 3124 → 2302 → 1754 → 1389. |

Los valores pequeños son distintos: para s = 0, 2 y 3 todas las órbitas acaban en ciclos, y para s = 2 y 3 hay infinitos ciclos de dos elementos. Con s = 2 y 3 hay retorno, pero con p_H = 0, y por eso nada escapa. Que ahí todas las órbitas acaben en ciclos se deduce también de `GAB7.clasificacion_decidible`.

**Dónde está cada resultado en Lean** (todo en `lean/GAB_R1_criba.lean`):

| | Teoremas principales |
|---|---|
| A | `GAB5.clasificacion`, `GAB9.ley_cero_uno_banach`, `GABR2.ascendente_todo_ciclos`, `GAB5.ciclos_finitos`, `GAB10.ciclos_finitos_retorno` |
| B | `GAB7.altura_lt`, `GAB7.clasificacion_decidible`, `GABR2.repeticion`, `GABR2.certificado_valido` |
| C | `GAB8.excepciones_fuerte`, `GAB9.excepciones_intervalo` |
| D | `GAB10.lineal_dos_lados`, `GABR6.cota_primera_entrada` |
| E | `GAB12.excepciones_finitas`, `GAB11.criterio_testigo`, `GABR3.excepciones_correcta` |
| F | `GAB13.familia_660`, `GAB13.familia_720` |

Lean trabaja con desigualdades entre enteros. Las formas con logaritmos y O(X^α) salen de ellas en uno o dos pasos.

Los enunciados exactos, con todas las hipótesis, están en los manuscritos de `docs/`. Las tablas de cotejo de `docs/` dicen, para cada una de las 106 afirmaciones, qué teorema de Lean la demuestra: 71 directamente y 35 como consecuencia en uno o dos pasos.

## Cómo está comprobado

| Comprobación | Resultado |
|---|---|
| Módulos de Lean que compilan, Lean 4.30.0-rc2 | 24 de 24 |
| Consultas de axiomas, solo `propext`, `Classical.choice` y `Quot.sound` | 212 de 212 |
| Huellas SHA-256 de los 28 archivos congelados | 28 de 28 |
| Seis verificadores sobre los 4 módulos que cubren los 24: Lean 4.37, Lean paranoico, Nanoda, ConLeche, ConRon y Lean4Lean 4.30. Los dos primeros usan el núcleo de Lean. Los otros cuatro son programas externos, pero no del todo independientes entre sí: ConRon es un traslado de ConLeche, y Lean4Lean, del núcleo oficial | 24 de 24 aceptados |
| Una séptima ejecución, `leanchecker` 4.30, que también usa el núcleo de Lean, sobre los mismos 4 módulos | 4 de 4 aceptados |
| Los seis primeros sobre una demostración falsa a propósito | rechazada por los 6 |
| Lecturas ciegas de los enunciados principales por otra IA | 6 de 6 |

Ningún módulo usa `sorry`, `native_decide` ni axiomas propios.

**Para comprobar los resultados principales basta con Lean 4.30.0-rc2:**

```
lean lean/GAB_R1_criba.lean
```

Ese archivo contiene, letra por letra, el código de los 21 módulos desde N4. Los módulos de N4 a N16 y los de cierre son acumulativos: cada uno repite los anteriores, así que basta con comprobar el último. N1 (tres casos resueltos) necesita Mathlib, en la versión que indica `lean/lake-manifest.json`; los demás no necesitan nada más.

`verification/resumen.txt` es la primera ejecución y dice 23 de 24. La comprobación que faltaba terminó después y está en `GAB_N1.lean4lean_fresh.log`. El relato completo está en `docs/GAB_R1_R2_Multikernel_Verification.md`.

## Qué no se afirma

- Nada de esto demuestra ni refuta la conjetura de Collatz ni el problema de Mahler.
- Ningún matemático ha revisado todavía estos resultados.
- No conocemos una clasificación anterior de esta familia, pero la búsqueda bibliográfica no está terminada. En concreto, que casi todas las órbitas escapen con infinitas excepciones de densidad cero ya ocurre, en otra función, en Stolarsky (1998). Conocemos ese artículo por su resumen y por reseñas publicadas; aún no hemos leído el texto completo.
- Lean comprueba las demostraciones de los enunciados formales. Que esos enunciados digan lo mismo que los manuscritos se ha comprobado con tablas de cotejo y lecturas ciegas, no por una persona.

## Cómo se hizo

La pregunta y la dirección son mías. Las demostraciones, los módulos de Lean y las comprobaciones se desarrollaron con tres sistemas de IA: ChatGPT («Dodo») coordinó y auditó, Claude escribió la mayoría de los módulos de Lean y las tablas de cotejo, y Gemini hizo las auditorías ciegas. Yo compilé los módulos y ejecuté las comprobaciones en mi ordenador.

## Trabajos relacionados

- K. R. Matthews, *Generalized 3x+1 mappings: Markov chains and ergodic theory* (2010), ejemplo 8.8, debido a C. Smyth.
- G. M. Leigh, *A Markov process underlying the generalized Syracuse algorithm*, Acta Arith. 46 (1986), 125–143. Estas funciones están en su clase, con cadena de Markov infinita.
- K. B. Stolarsky, *A prelude to the 3x+1 problem*, J. Difference Equ. Appl. 4 (1998), 451–461.
- G. Venturini, *Iterates of number theoretic functions with periodic rational coefficients*, Stud. Appl. Math. 86 (1992), 185–218.

## Idioma

Los manuscritos, las tablas, el registro bibliográfico y los comentarios de los módulos están en español. El certificado de los verificadores está en inglés. Hay un artículo en inglés en preparación. En los manuscritos, [D] marca una demostración, [E] un cálculo, [F] una precisión y [H] algo abierto. «Dodo» es el nombre que damos a ChatGPT.

## Contenido

```
lean/            24 módulos de Lean (N1 … N16 y ocho módulos de cierre)
docs/            manuscritos R1 y R2, tablas de cotejo, registro bibliográfico y certificado de verificación
verification/    huellas, resultados de los verificadores y registros
scripts/         el programa que pasa los seis verificadores (hecho para las carpetas del autor; hay que adaptar las rutas)
```

## Licencia

Código de `lean/` y `scripts/`: MIT. Textos de `docs/`: CC BY 4.0.

## Cómo citarlo

Román Pérez, J. L. (2026). *gab-family: escape and infinite exceptional basins in a balanced family of generalized Collatz maps* (v1.0.0). Zenodo. DOI: [10.5281/zenodo.25772699](https://doi.org/10.5281/zenodo.25772699).

## Agradecimientos

Agradezco a Keith Matthews que respondiera a mis preguntas, que me enviara una copia del artículo de Venturini de 1992 y sus amables palabras de ánimo. No ha revisado estos resultados, y cualquier error es mío.
