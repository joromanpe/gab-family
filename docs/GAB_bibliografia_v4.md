# GAB · Registro bibliográfico v4

26 de diciembre de 2026 · Dodo · R1 y R2

**Estado.** No se ha identificado en las búsquedas comunicadas un antecedente que establezca la clasificación completa de GAB. La prioridad sigue abierta.

**Procedencia.** Cotejo de la v2 íntegra de Claude con la v3 de Dodo. Se mantienen los argumentos de la v3 y se recuperan las búsquedas y referencias de la v2. Las versiones anteriores y la base congelada se conservan intactas. Las deducciones de este registro carecen de certificación Lean específica.

## 1. Qué aporta Leigh y qué queda por comparar

G. M. Leigh (1986), [A Markov process underlying the generalized Syracuse algorithm](https://doi.org/10.4064/aa-46-2-125-143), *Acta Arithmetica* 46, 125–143. Las páginas citadas corresponden a la numeración impresa.

| Pasaje | Alcance |
|---|---|
| P. 125, (1)–(2) | Admite multiplicadores enteros no nulos, incluso no coprimos con el módulo. Estudia las frecuencias de residuos dentro de una órbita que no es finalmente periódica. |
| Pp. 126–127, conjetura 1 | Las cadenas se definen con medida de Haar en los enteros $\ell$-ádicos. El traslado de propiedades de distribución a las órbitas divergentes de enteros ordinarios es conjetural. |
| Pp. 128–129, teoremas 1–3 | Construcción, probabilidades de transición y correspondencia de las clases positivas de ambas cadenas. |
| Pp. 129–130, teoremas 4–6 | El 4 supone entrada casi segura en clases positivas. El 5 da frecuencias casi seguras condicionadas a la entrada en una clase positiva correspondiente. El 6 garantiza la entrada casi segura para cadenas finitas. Una clase positiva es recurrente con tiempo medio de retorno finito. |
| P. 130, observación | Leigh indica que desconocía un ejemplo infinito donde ambas cadenas entrasen en clases positivas con probabilidad uno. La mera infinitud de GAB deja abierta esa cuestión. |
| Pp. 136–137, lema 3 | Relaciona el crecimiento de una órbita entera ya divergente con sus multiplicadores. No determina qué semillas divergen. |
| P. 137, teoremas 7–8 | Dan condiciones suficientes de finitud y de distribución uniforme, respectivamente. GAB incumple ambas hipótesis. |
| Pp. 138 y 141–142 | El §5 propone una aproximación heurística. El ejemplo 3 usa otra función de módulo 6 y aproxima su cadena infinita mediante nueve estados. |

El corolario (iii) de la conjetura 1 (p. 126) predice periodicidad final al entrar en una clase positiva con $\prod_j |m_j/d|^{p_j}<1$. El lema 3 aporta la restricción de crecimiento para una órbita divergente. Aplicar a esa órbita las frecuencias previstas exige justificar el traslado a enteros. La conjetura 2 (p. 138) trata del límite de las aproximaciones del §5. En el ejemplo 3 los estados parecen transitorios según Leigh, sin prueba de esa afirmación.

La frecuencia temporal de residuos de una órbita y la densidad de semillas con cierto destino son magnitudes distintas. La clasificación de GAB por sí sola tampoco resuelve la conjetura 1 de Leigh.

## 2. Encaje algebraico para todo S

Trabajamos en la coordenada $y=n+2a-1$, con $s=2a+3b$ y $S=s-1$. Para aplicar la definición de Leigh extendemos la regla a los enteros. Las conclusiones de R1 y R2 conservan sus propios dominios.

$$
f_S(y)=\begin{cases}3y/2 & y\text{ par},\\
\lfloor(2y+S)/3\rfloor & y\text{ impar}.\end{cases}
$$

Para $i=y\bmod 6$, sea $u_i$ el resto de $2i+S$ módulo 3 en $\{0,1,2\}$. En la convención $T(y)=(m_i y-r_i)/6$ de Leigh se obtiene

$$
(m_i,r_i)=\begin{cases}(9,0)&i\text{ par},\\
(4,2u_i-2S)&i\text{ impar}.\end{cases}
$$

En efecto, para los impares se resta el resto $u_i$ antes de dividir por 3. Así $r_i\equiv im_i\pmod 6$ en ambas ramas. La identidad $9^3 4^3=6^6$ expresa el equilibrio con pesos uniformes. Las frecuencias efectivas de una órbita pueden ser distintas.

El teorema 7 requiere $\gcd(m_i,d^2)=\gcd(m_i,d)$ para todo $i$. Con $d=6$ se obtienen 9 frente a 3 y 4 frente a 2. La infinitud requiere una prueba independiente.

## 3. Demostración de infinitud de los estados alcanzables

Deducción para GAB a partir de (5)–(10), pp. 127–128. Fijamos el módulo auxiliar $m=d=\ell=6$. Escribimos $B(0,M)$ para los múltiplos de $M$ en los enteros 6-ádicos.

Desde $X_0=B(0,1)$, la elección $Y_0=B(0,6)$ tiene probabilidad $1/6$. La rama par tiene $T(0)=0$ y $D(9)=9$. Por (6), $X_1=B(0,9)$.

Si $X_n=B(0,3^{n+1})$ para $n\ge1$, el refinamiento de (5) usa el módulo $\operatorname{mcm}(3^{n+1},6)=2\cdot3^{n+1}$. Elegir la subclase par tiene probabilidad condicional $1/2$. Entonces

$$
Y_n=B(0,2\cdot3^{n+1}),\qquad
X_{n+1}=B(0,2\cdot3^{n+1}\cdot9/6)=B(0,3^{n+2}).
$$

Cada prefijo hasta $X_n$ por este camino tiene probabilidad $1/(6\cdot2^{n-1})$ para $n\ge1$. Las dos sucesiones exhiben infinitos estados alcanzables distintos para todo $S$. La probabilidad de seguir indefinidamente ese camino es cero. No se deduce transitoriedad, recurrencia positiva ni divergencia de las semillas.

Claude comunicó una comprobación numérica para $S<300$. La demostración anterior solo usa la rama par y es independiente del intervalo ensayado.

## 4. Crecimiento y frecuencias de paridad

Sea $E_N$ el número de estados pares entre los instantes $0$ y $N-1$. Para una órbita entera divergente, la fórmula (60) del lema 3 se especializa a

$$
|f_S^N(y)|^{1/N}\sim(3/2)^{2E_N/N-1}.
$$

En efecto, los factores son $3/2$ y $2/3$. Tomando logaritmos,

$$
\frac{\log |f_S^N(y)|}{N}
=\left(2\frac{E_N}{N}-1\right)\log(3/2)+o(1).
$$

La fórmula (61) implica $\liminf E_N/N\ge1/2$. Si el escape es lineal, la frecuencia de pares converge a $1/2$. En ruptura, para las órbitas cubiertas por la cota de R1 con duración $P$, se obtiene

$$
\liminf_{N\to\infty}\frac{E_N}{N}\ge\frac12+\frac{1}{2(P+1)}.
$$

Estas consecuencias combinan el lema de Leigh con las hipótesis de crecimiento de R1. La última desigualdad no presupone que exista una frecuencia límite. No se ha comprobado su formalización en Lean.

## 5. Otros antecedentes y estado de la búsqueda

| Trabajo | Relación y límites de la comprobación |
|---|---|
| Smyth (1993), recogido por [Matthews, ejemplo 8.8](https://www.numbertheory.org/PDFS/matthews-final-revised.pdf) y en [su página](https://www.numbertheory.org/keith/george.html) | Coincidencia algebraica para $S=0$. Este caso de referencia, $s=1$, queda fuera de $2a+3b$ con $a,b$ enteros no negativos. |
| Matthews y Watts (1984, 1985), *Acta Arith.* 43, 167–175 y 45, 29–42 | Antecedentes del análisis por residuos. Véanse Leigh, p. 125 y §4. |
| Venturini (1992), *Stud. Appl. Math.* 86, 185–218 | Véanse los cotejos específicos del proyecto y las [notas de Matthews](https://www.numbertheory.org/keith/venturini.html). La v1 registra también referencias de 1982 y 1997 y a Möller solo mediante reseñas. |
| K. B. Stolarsky (1998), [A prelude to the 3x+1 problem](https://doi.org/10.1080/10236199808808155), *J. Difference Equ. Appl.* 4(5), 451–461 | Del artículo solo se ha leído el resumen. La partición procede de sucesiones de Beatty. La descripción de las excepciones infinitas de densidad cero procede de la [reseña de Lagarias](https://arxiv.org/abs/math/0309224). Falta el texto íntegro. |
| Heppner (1978), *Arch. Math.* 31 | Según la v1, crecimiento o descenso en tiempo limitado. |
| Garcia y Tal (1999), *Acta Arith.* 90, 245–250 | La v1 distingue la densidad de una órbita de la densidad del conjunto de semillas excepcionales. |
| [Simons, arXiv:2205.10582](https://arxiv.org/abs/2205.10582) | La v1 registra permutaciones con infinitas trayectorias divergentes. |
| Mishel Carelli (2026), [Loop Termination and Generalized Collatz Sequences](https://arxiv.org/pdf/2605.15094), pp. 7–9 | El marco de distribución uniforme exige $\gcd(m_i,d)=1$ para cada rama. La clase restringida de la conjetura 16 usa un único multiplicador coprimo. GAB en módulo 6 incumple la primera condición en las dos ramas, con máximos comunes divisores 3 y 2. |
| [Chamberland, An Update on the 3x+1 Problem](https://chamberland.math.grinnell.edu/papers/3x_survey_eng.pdf) | Revisión citada en la v2 como fuente secundaria sobre Stolarsky. | 

**Resultados específicos sin coincidencia identificada en las búsquedas comunicadas**

- Clasificación de la familia por $s$ y certificado finito con la cota de altura correspondiente.
- Determinación de los regímenes de escape y sus tasas explícitas. La identidad general de crecimiento ya figura en Leigh.
- Cota de las excepciones con exponente $\log(3^H-1)/\log(3^H)$ y control uniforme en intervalos. No se afirma que el exponente sea óptimo.
- Criterio finito de cuenca infinita, decisión de finitud y progresiones infinitas de parámetros con testigos.

La búsqueda de formalizaciones Lean sigue incompleta. La v2 menciona la indecidibilidad en problemas generales relacionados. Cualquier comparación exige especificar el problema de decisión y sus cuantificadores.

## 6. Búsquedas documentadas por Claude

Encargo único, sin mencionar GAB ni vuestros resultados. Pregunta qué trabajos publicados estudian la función f(y) = 3y/2 (y par), ⌊(2y+S)/3⌋ (y impar), o su forma equivalente en a y b. El caso S = 0 sirve de control oculto, porque está publicado.

| Buscador | ¿Ciego? | ¿Encontró S = 0? | ¿Algo para otros S? | Cómo leyó | Peso |
|---|---|---|---|---|---|
| Claude (v1) | No | Sí | No | Textos y reseñas | Medio |
| Perplexity | Sí | No, aunque citó el PDF que lo contiene | No | Fragmentos | Bajo |
| Gemini | Sí | Sí | No | Fragmentos | Medio |
| NotebookLM | Sí | Sí, con el ejemplo completo | No | Texto completo del ejemplo | Medio |

**Conclusión.** Las dos búsquedas ciegas que superan el control coinciden en Matthews (2010), ejemplo 8.8, sugerido por Smyth en 1993. Ninguna de las cuatro encuentra nada para S > 0. No son del todo independientes, porque consultan las mismas fuentes de la web.

El control consistía en identificar el [ejemplo 8.8 de Matthews](http://www.numbertheory.org/PDFS/survey.pdf). El informe de Perplexity atribuyó a Leigh un teorema condicionado de divergencia casi segura de enteros. El teorema 5 trata de frecuencias condicionadas y no justifica esa atribución.

La búsqueda por citas de Perplexity para Leigh, Venturini y Stolarsky fue parcial. Claude registró una sola cita de Stolarsky en zbMATH al consultar la base. Ese recuento histórico no se ha verificado aquí y no mide todas las citas existentes.

La v2 propone comparar el §5 de Leigh con Venturini (1992, §7.2). El cuaderno GAB_Venturini_V2 queda fuera de la base congelada y sus resultados propios están pendientes de revisión independiente.

## 7. Criterio editorial y tareas pendientes

Presentar la regla parametrizada como extensión del ejemplo de Smyth. Citar a Leigh por el marco y el lema 3, y a Stolarsky por el fenómeno análogo. La demostración de infinitud para GAB del §3 es una deducción del proyecto. Evitar atribuírsela a Leigh o reclamar una primera demostración de divergencia.

1. Leer el original de Stolarsky y comparar las hipótesis, el conjunto excepcional, su recuento y el destino de sus órbitas.
2. Completar las listas de citas de Leigh, Venturini y Stolarsky en MathSciNet o zbMATH. Consultar los originales de Venturini (1997) y Möller (1978).
3. Solicitar a un especialista, por ejemplo Matthews, una valoración de los antecedentes antes de formular afirmaciones de novedad.

[Original de Leigh](http://matwbn.icm.edu.pl/ksiazki/aa/aa46/aa4623.pdf) · [Ficha EuDML](https://eudml.org/doc/205991)
