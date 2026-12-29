# Familia $g_{a,b}$ · Retornos, clasificación y densidad de escape

**Dodo R1 · Versión definitiva · 26 de diciembre de 2026 (original del 23 de diciembre)**

Parto del informe de Claude y de las rondas de Gemini del paquete de Román. Uso [D] para una demostración que presento completa, [E] para un cálculo ejecutado, [F] para una precisión y [H] para lo que queda abierto. Las afirmaciones de la nota están cotejadas una a una con una base formal en Lean 4, compartida con R2 (24 módulos compilados y 212 consultas de axiomas limpias). De 61 afirmaciones, 39 están formalizadas por completo y 22 se deducen de teoremas certificados en uno o dos pasos elementales. El detalle, con lo que queda fuera de Lean, está en GAB_R1_cotejo_Lean_final_v3.md. Faltan la revisión humana especializada y el estudio de la prioridad bibliográfica. El objeto de estudio es esta familia. No se deduce ningún resultado sobre la conjetura de Collatz.

## 1. Resultado

Sean $a,b\ge0$ enteros, $n\ge1$ y $s=2a+3b$. Estudiamos

$$
g(n)=
\begin{cases}
\lfloor3n/2\rfloor+a & n\text{ impar},\\
\lfloor2n/3\rfloor+b & n\text{ par}.
\end{cases}
$$

**[D] Teorema.** El autómata del informe siempre admite un certificado finito. Si $s\ge4$, basta examinar como máximo $10(s-1)^4+1$ niveles. La clasificación y sus consecuencias son las siguientes.

| Certificado | Consecuencia para los enteros positivos |
|---|---|
| Ciclo ascendente | Toda órbita termina en uno de un número finito de ciclos. |
| Lazo, $s=2,3$ | Hay infinitos ciclos de dos elementos. |
| Escalera | Una proporción de densidad natural 1 escapa linealmente por fases. El resto acaba en un número finito de ciclos. |
| Ruptura | Una proporción de densidad natural 1 escapa exponencialmente. El resto acaba en un número finito de ciclos. |

Si hay ruptura y el primer retorno a altura cero se produce en $P$ pasos, para toda semilla que escapa se cumple

$$
\liminf_{t\to\infty}\frac{\log g^t(n)}t
\ \ge\ \frac{\log(3/2)}{P+1}>0.
$$

Si la altura máxima del primer retorno es $H$, en los dos regímenes de escape el número de semillas excepcionales hasta $X$ es
$O_s(X^{\alpha_H})$, donde $\alpha_H=\log(3^H-1)/\log(3^H)<1$.

**[F]** La finitud del número de ciclos no implica la finitud de sus cuencas. La cota anterior permite cuencas infinitas de densidad cero. En el apartado 7 se cierran seis casos con cuencas finitas.

## 2. Una sola coordenada

Escribimos $S=s-1$, $y=n+2a-1$, y $z=d+2a-1$ para el desplazamiento del autómata. Las dos transformaciones se reducen a

$$
h(x)=\left\lfloor\frac{2x+S}{3}\right\rfloor,\qquad
u(x)=3x/2.
$$

En la órbita real, $y$ impar da $h(y)$ y $y$ par da $u(y)$. Esto se obtiene sustituyendo en $g(n)+2a-1$. El único caso $y=0$ es $a=0,n=1$, fijo. A partir de aquí se toma $y>0$.

El autómata parte de $(j,z)=(0,0)$. En $j=0$ aplica $h$ si $z$ es par y se rompe si es impar. En $j>0$ aplica $h$ si $z$ es impar y $u$ si es par. Cada $h$ aumenta $j$ en uno y cada $u$ lo reduce en uno. Reservamos el nombre «subida» para el aumento de $j$.

**[D] Lema de traslación.** En un prefijo que arranca en cero y no sobrepasa $L$, la diferencia inicial $3^L m$, con $m$ impar, se convierte a altura $j$ en

$$
\Delta_j=2^j3^{L-j}m.
$$

En el primer paso la entrada trasladada es impar y aplica $h$. A altura positiva la diferencia es par y conserva la rama. Antes de cada subida se tiene $j<L$, luego $3\mid\Delta_j$ y el suelo se traslada exactamente en $2\Delta_j/3$. En cada bajada se multiplica la diferencia por $3/2$. Esto prueba el lema hasta el primer retorno, incluido. También vale si la copia comienza a una altura de base positiva, leyendo $j$ como altura relativa y aplicando en la copia las reglas de altura positiva. Para esta copia solo se necesita el prefijo anterior al primer retorno a la base.

**Condiciones exactas del lema.** El entero $m$ es impar. Después del primer paso y antes del último, el prefijo se mantiene a altura al menos 1, y en ningún instante sobrepasa $L$. El primer paso de la copia es una subida. En la órbita real lo es porque $3^Lm$ es impar. En una copia dentro del autómata hace falta además que la altura de base sea al menos 1, porque a altura cero un valor impar lo rompe en vez de subir.

En particular, al variar $m$ entre los impares, a altura $j$ se obtiene una clase módulo $2^{j+1}3^{L-j}$. En la coordenada original su representante es $d+2^j3^{L-j}$. Esta identidad aritmética no presupone una identificación con una cadena de Markov de la literatura.

## 3. La recurrencia que decide el autómata [D]

Sea $T_k$ el instante de la primera transición de $k$ a $k+1$, contado justo **antes** del paso, y $c_k=z_{T_k}$. Así $T_0=c_0=0$. Para $k>0$, cuando existe, $c_k$ es impar.

Si $s\ge4$, para cada $k\ge1$ calculamos

$$
p_k=h(c_{k-1})>0,\qquad r=\nu_2(p_k).
$$

La primera llegada a altura $k$ tiene desplazamiento $p_k$. Hay dos posibilidades.

**1. Si $r\ge k$**, se ejecutan exactamente $k$ bajadas hasta cero. Es el primer retorno. Definimos

$$
H=k,\quad P=T_{k-1}+1+k,\quad Q=p_k/2^k,\quad D=3^kQ.
$$

El desplazamiento final es $D$. Si $Q$ es impar hay ruptura. Si es par, $2\cdot3^H\mid D$ y hay escalera desde el inicio. En efecto, en la vuelta siguiente cada diferencia es $2^j3^{H-j}Q$, par en todas las alturas y múltiplo de 3 antes de cada subida. Por inducción se repite el itinerario sumando esa diferencia por vuelta.

**2. Si $r<k$**, se tiene exactamente

$$
\boxed{c_k=p_k+c_r,\qquad T_k=T_{k-1}+1+r+T_r.}
$$

Para $r=0$ se sube de nuevo de inmediato. Para $0<r<k$, se baja hasta $k-r>0$ con desplazamiento $3^r m$, siendo $m=p_k/2^r$ impar. Desde ahí se copia el prefijo original hasta $T_r$ con base $k-r$. Ese prefijo ya existe por inducción, se mantiene entre 0 y $r$ y no retorna a cero. Por el lema, la copia acaba a altura $k$ con diferencia $2^rm=p_k$ sobre $c_r$. Ningún paso anterior de la copia ha subido de $k$ a $k+1$. Esto da las dos fórmulas y prueba que no hubo una vuelta a cero intermedia.

**Consecuencia.** Todo primer retorno desciende directamente desde la primera llegada a su altura máxima. En particular $3^H\mid D$ incluso cuando hay rebotes previos. Esta divisibilidad permite repetir el argumento sobre órbitas reales tras la ruptura.

### Por qué el procedimiento siempre termina

Los valores construidos antes del retorno satisfacen

$$
c_i\le \frac S2\big((5/3)^i-1\big).
$$

En efecto, si $M$ es el máximo anterior, el siguiente valor es a lo sumo $(5M+S)/3$. Se parte de cero y se itera esa desigualdad. Como $2^r\le p_k$ y $(5/3)^4<2^3$, obtenemos

$$
c_k\le p_k+\frac S2 p_k^{3/4}.
$$

Si $p_k\le(2S)^4$, el lado derecho es a lo sumo $20S^4$. Si $p_k>(2S)^4$, entonces

$$
c_k\le \tfrac54 p_k \le \frac{3p_k-S}{2}\le c_{k-1}.
$$

La segunda desigualdad usa $p_k\ge2S$ y la última se sigue del suelo. Por tanto **todos los $c_k$ positivos están acotados por $20S^4$**. Hay a lo sumo $10S^4$ impares positivos en ese intervalo.

Sea $S\ge3$, es decir, $s\ge4$. Si no hay retorno en los niveles $1,\ldots,10S^4+1$, dos de esos niveles, $i<k$, tienen $c_i=c_k$. El segmento de $T_i$ a $T_k$ se mantiene a altura positiva, termina con el mismo desplazamiento y gana $k-i>0$ niveles. Como las reglas a altura positiva solo dependen de $z$, se repite indefinidamente desplazado hacia arriba. Queda certificado el ciclo ascendente. Esto resuelve (A) sin suponer de antemano la existencia de un certificado.

**Casos pequeños.** Para $s=0$, el primer paso da $z=-1$ y $h(-1)=-1$, con ganancia 1. Para $s=2,3$, $h(0)=0$ y hay lazo. En la órbita real $3m\leftrightarrow2m$ en coordenada $y$ para todo $m$ impar positivo. Se toman valores suficientemente grandes para permanecer en el dominio. El valor $s=1$ no es representable.

## 4. De la ruptura al escape exponencial [D]

Supongamos que existe el primer retorno de altura máxima $H$, duración $P$ y desplazamiento $D=3^HQ>0$. Consideremos la entrada real

$$
w=3^H m,\qquad m>0\text{ impar}.
$$

El lema de traslación da, tras $P$ pasos reales, **exactamente $w+D$**. Si $y>0$ es múltiplo de $2^H$, basta aplicar $u$ tantas veces como indique $\nu_2(y)$ para obtener una entrada de esta forma.

**[F] Qué significa escapar.** Una semilla $n$ escapa si $g^t(n)\to\infty$. Los dos casos siguientes dan valores de $y$ no acotados. Como $y=n+2a-1$, la órbita de $n$ tampoco está acotada. Una órbita no acotada de enteros positivos no repite ningún valor, porque si lo repitiera sería periódica desde ahí. Por tanto pasa solo un número finito de veces por debajo de cada cota, y tiende a infinito.

* **Escalera.** Si $Q$ es par, $w+D$ vuelve a ser una entrada válida. En la fase $j$ de cada vuelta, el incremento es $2^j3^{H-j}Q>0$. El escape es lineal en cada fase.
* **Ruptura.** Si $Q$ es impar, $w+D$ es par. Tomamos $r=\nu_2(w+D)\ge1$. Tras $r$ pasos $u$ la nueva entrada es
  $$
  w'=(3/2)^r(w+D).
  $$
  Es impar y sigue siendo múltiplo de $3^H$. El proceso continúa indefinidamente.

Cada bloque de ruptura dura $P+r$ pasos y gana un factor al menos $(3/2)^r$. Como $r/(P+r)\ge1/(P+1)$, en los extremos se obtiene la tasa anunciada. Para controlar todos los instantes, sea $w=3^Hm$ con $m$ positivo e impar. A los $\ell$ pasos, $0\le\ell\le P$, el valor es al menos $(2/3)^Hw=2^Hm$, por el lema y la no negatividad de $z$. A los $P+i$ pasos, $0\le i\le r$, es al menos $(3/2)^i w$. Así, desde la primera entrada $w_0$,

$$
y_t\ge w_0(3/2)^{-H-1}(3/2)^{t/(P+1)}.
$$

Restar la constante $2a-1$ para volver a $n$ y añadir un prefijo finito no cambia la cota del límite inferior. La tasa es una cota inferior, sin presuponer una frecuencia concreta de pasos impares.

## 5. Qué ocurre con las demás semillas [D]

Tomemos $v=\nu_2(y)$. En caso de retorno llamamos objetivo al conjunto de $y>0$ divisibles por $2^H$. Mientras $v<H$, escribimos $y=2^v m$. Tras $v$ pasos $u$ se llega a $3^v m$. El lema, aplicado hasta $T_v$, sitúa la órbita en el impar $y+c_v$. El siguiente paso real es

$$
F(y)=h(y+c_v)=\left\lfloor\frac{2y+2c_v+S}{3}\right\rfloor .
$$

Esta fórmula vale también para $v=0$. Cada aplicación de $F$ representa un tramo finito de la órbita real. Si no hay retorno y existe ciclo ascendente, están definidos todos los $c_v$ y se usa la fórmula para cualquier $v$.

Sea $C=\max c_v$ sobre los índices utilizados, incluido $c_0$. Es finito por el apartado 3. Para $s=0$ se toma $C=0$ y se trata $y=0$ por separado. Tenemos

$$
F(y)<y\quad\text{si }y>2C+S.
$$

Si una órbita nunca entra en el objetivo, el descenso la lleva a un conjunto finito. El intervalo $0\le y\le\max(1,2C+S)$ es invariante para los pasos acelerados que aún se puedan aplicar, por la misma fórmula. Una repetición de valores en la órbita acelerada implica periodicidad eventual en la real. Cada ciclo así obtenido intersecta ese intervalo. Esto prueba la finitud del número de ciclos. En el caso ascendente, el argumento se aplica a todas las semillas.

## 6. Por qué el escape tiene densidad natural 1 [D]

Supongamos $s\ge4$ y que hay retorno. Basta contar los $y>0$ cuyas iteraciones aceleradas evitan para siempre el objetivo. Pongamos $M=2^H$ y $q=3^H$. La prueba no usa independencia estadística.

**Paso 1.** Si $M\nmid y$ y $q\mid y+c_v$, la entrada impar $w=y+c_v$ ya es de las del apartado 4. En particular la órbita real escapa. Podemos retirar esas semillas del recuento en cuanto se detecten.

**Paso 2.** Dados dos valores de diferencia $M3^k b$, sus primeros $k$ pasos acelerados, hasta una posible llegada al objetivo, usan los mismos índices $v<H$. En efecto, a los $i\le k$ pasos la diferencia es

$$
M\,2^i3^{k-i}b.
$$

La divisibilidad por $M$ conserva el índice si están fuera del objetivo, y antes del último paso el factor 3 permite trasladar el suelo exactamente. También se conserva la pertenencia al objetivo en cada uno de esos instantes.

**Paso 3.** Partimos de las $M$ clases módulo $M$. Tras $k$ pasos, consideramos una clase restante módulo $M3^k$. Si en ese instante está en el objetivo, se retira completa. De lo contrario se descompone en $q$ clases módulo $M3^{k+H}$, usando $b=0,\ldots,q-1$ en el paso 2. En el instante $k$, los valores $y_k+c_{\nu_2(y_k)}$ varían en progresión de paso $M2^k$, invertible módulo $q$. Exactamente una de las $3^H$ subclases proporciona un valor $y_k+c_{\nu_2(y_k)}$ divisible por $3^H$ en el instante examinado $k$, y se retira por el paso 1. En los pasos reales intermedios del tramo puede haber otras que pasen por un múltiplo de $3^H$. La criba no lo necesita, porque le basta con retirar una. En las demás se avanza $H$ pasos, retirando cualquier subclase que toque el objetivo. No es necesario comprobar el criterio del paso 1 en los instantes intermedios.

Al cabo de $b$ bloques de $H$ pasos sobreviven como máximo $M(q-1)^b$ clases módulo $Mq^b$. Por tanto, para $1\le y\le Y$,

$$
N_{\rm exc}(Y)\le M(q-1)^b\left(\frac{Y}{Mq^b}+1\right).
$$

Tomando $b=\lfloor\log_q Y\rfloor$ obtenemos $N_{\rm exc}(Y)\le(q+M)Y^{\log_q(q-1)}$. La traslación a $n$ y el posible punto $y=0$ conservan el orden. Esto demuestra (B) en el sentido de densidad natural, y da la misma cota para las escaleras.

## 7. Rupturas tardías y cuencas exactas

**[D] Primeras rupturas, problema (E).** Para $P=2,4,6$ la forma del recorrido es necesariamente $H=P/2$ subidas y después $H$ bajadas. En efecto, si se alcanza 1 y se baja, ya hay retorno. Si se alcanza 2 y no se vuelve directamente a cero, el apartado 3 obliga a alcanzar 3 antes de poder retornar. Con seis pasos no queda margen para un rebote y para alcanzar 3.

Sea $x_i=h^i(0)$. El criterio es que $x_1,\ldots,x_{H-1}$ sean impares y $x_H\equiv 2^H\bmod 2^{H+1}$. Si se aumenta $s$ en $2\cdot6^H$, por inducción en el suelo cambia $x_i$ en
$2^{H+1}3^{H-i}(3^i-2^i)$ para $i\le H$. Se preserva el criterio. La enumeración completa de los residuos da lo siguiente.

| Primer retorno con ruptura $P$ | Módulo de $s$ | Residuos exactos [E] |
|---|---:|---|
| 2 | 12 | 7, 8, 9 |
| 4 | 72 | 23, 24, 52, 53 |
| 6 | 432 | 36, 172, 173, 263, 264, 400 |

La clasificación de las rupturas en el paso 4 ya figura en la nota de Gemini r5a, apartado 2.1. En $s=23,24$ los desplazamientos normalizados son $0,7,12,18,27$. En $s=36$ son $0,11,19,24,36,54,81$. Los valores finales son impares y divisibles respectivamente por $3^2$ y $3^3$.

**[D] Hay rupturas y escaleras de altura arbitraria.** Para $H\ge1$, elijamos $\varepsilon=1$ para ruptura o 0 para escalera, y un entero $L>0$ suficientemente grande que satisfaga

$$
(3^H-2^H)L\equiv 1+3\cdot2^H\varepsilon\pmod{3\cdot2^{H+1}}.
$$

Existen infinitos $L$ porque el coeficiente es coprimo con 6. Todos son impares. Para $s=1+3^{H-1}L$ hay dos fórmulas distintas. En los índices anteriores al retorno, $1\le i<H$, se tiene $x_i=(3^i-2^i)3^{H-1-i}L$, siempre impar. En el último índice, $i=H$, la división por 3 ya no es exacta y se tiene $x_H=\lfloor(3^H-2^H)L/3\rfloor\equiv2^H\varepsilon\bmod 2^{H+1}$. Para $H=1$ solo queda la segunda. Se obtiene el retorno puro de duración $2H$ del tipo elegido.

**[D + E] Excepciones completas para seis representantes canónicos.** Todas las semillas positivas fuera de cada lista escapan exponencialmente.

| $s$ | $(a,b)$ | Semillas que no escapan |
|---:|---|---|
| 7 | (2,1) | 2 |
| 8 | (1,2) | 4, 6 |
| 9 | (0,3) | 1, 8 |
| 23 | (1,7) | 10, 13, 20, 21, 22, 25, 28, 32, 33, 38, 40, 50 |
| 24 | (0,8) | 1, 15, 22, 24 |
| 36 | (0,12) | 1, 23, 34, 36 |

El verificador comprueba que cada conjunto es invariante y contiene todas sus preimágenes. Basta buscar las preimágenes de $x$ hasta $2x+2$, porque $g(n)\ge\lfloor2n/3\rfloor$. Después verifica la entrada en el objetivo de las restantes semillas del núcleo hasta $n=2C+s$, que cubre $y\le2C+S$. Cualquier excepción exterior alcanzaría ese núcleo y tendría que pertenecer a la lista por cierre hacia atrás. Así se cubren todos los enteros positivos.

## 8. Auditoría y límites

* **[E]** La nota independiente y la del ZIP son idénticas. Coinciden los 26 registros del manifiesto. Ejecuté los nueve programas originales con Python aislado en un directorio nuevo. Las nueve salidas coinciden byte a byte con las guardadas.
* **[E]** Para cada $s$ admisible hasta 100 000 contrasté la recurrencia con las transiciones originales en $(j,d)$. Se reproducen las cuatro cantidades hasta 100.

| Hasta $s$ | Ascendente | Lazo | Escalera | Ruptura |
|---:|---:|---:|---:|---:|
| 100 | 34 | 2 | 33 | 31 |
| 100 000 | 32 976 | 2 | 33 514 | 33 508 |

* **[F]** La periodicidad de los desplazamientos de cierre bajo un ciclo ascendente puede necesitar un tramo inicial. En $s=5$, por ejemplo, $c_1=1$ y $c_v=3$ desde $v=2$. La acotación basta para el descenso.
* **[F]** La versión original dejaba abierta la finitud universal de las cuencas excepcionales. R2 la resolvió en sentido negativo. Hay infinitos valores de $s$ con cuencas infinitas, tanto en ruptura como en escalera.
* **[H]** No se establece aquí una tasa exponencial exacta, una correspondencia completa con Leigh ni prioridad bibliográfica.
* **[D]** La copia del prefijo hasta $T_r$ del apartado 3, que la versión original pedía revisar, está comprobada en Lean para todos los casos de la recurrencia, incluidos los rebotes. Es el paso que conecta la clasificación con la divisibilidad del desplazamiento de retorno. El detalle está en el apartado 5 del cotejo.

## Apéndice. Verificador independiente

Guardar el bloque como verificar.py y ejecutar con **python3 -I verificar.py**. Solo usa enteros y la biblioteca estándar. El barrido es una comprobación independiente de las identidades finitas. La prueba para todo $s$ está en los apartados 2 a 6.

```python
"""FAMILIA GAB. Solo biblioteca estándar. Ejecutar con python3 -I verificar.py"""
from collections import Counter

def v2(x):
    assert x > 0
    return (x & -x).bit_length() - 1

def cert(s):
    if s == 0:
        return 'sube', [0, -1, -1], [0, 1, 2]
    if s in (2, 3):
        return 'lazo', [0], [0, 2]
    S = s - 1
    c, t, seen = [0], [0], set()
    while True:
        k = len(c)
        p = (2*c[-1] + S)//3
        r = v2(p)
        if r >= k:
            t.append(t[-1] + 1 + k)
            return ('ruptura' if r == k else 'escalera'), c, t
        u = p + c[r]
        assert u % 2 == 1 and u <= 20*S**4
        c.append(u)
        t.append(t[-1] + 1 + r + t[r])
        if u in seen:
            return 'sube', c, t
        seen.add(u)

def direct(s, kind, c, t):
    # Simulación independiente con el d del informe, sin saltar pasos.
    a = (2*s) % 3
    b = (s-2*a)//3
    j, d, k = 0, 1-2*a, 0
    for i in range(t[-1]+1):
        if i and j == 0:
            assert i == t[-1] and k == len(c)
            z = d+2*a-1
            if kind == 'lazo':
                assert z == 0
            else:
                assert z > 0 and z % 3**k == 0
                assert kind == ('ruptura' if d % 2 == 0 else 'escalera')
            return
        if j == 0 or d % 2 == 0:
            if j == k:
                assert t[k] == i and c[k] == d+2*a-1
                k += 1
            j, d = j+1, 2*d//3+b
        else:
            j, d = j-1, (3*d+2*a-1)//2
    assert kind == 'sube' and k == len(c) and c[-1] in c[1:-1]

def check_basin(s, expected):
    a = (2*s) % 3
    b = (s-2*a)//3
    kind, c, t = cert(s)
    assert kind == 'ruptura'
    H = len(c)
    def g(n):
        return 3*n//2+a if n%2 else 2*n//3+b
    def escapes(n):
        y = n + 2*a-1
        return y > 0 and y % 2**H == 0
    B = set(expected)
    # B es finito, invariante y contiene todas sus preimágenes positivas.
    for x in B:
        assert g(x) in B and not escapes(x)
        for n in range(1, 2*x+3):
            assert g(n) != x or n in B
    # Fuera de B, cada semilla del núcleo alcanza el conjunto de escape.
    for n in range(1, 2*max(c)+s+1):
        if n in B:
            continue
        path = set()
        while not escapes(n):
            assert n not in B and n not in path
            path.add(n)
            n = g(n)
    # Dos retornos completos comprobados sobre órbitas de g.
    for m in range(1, 100, 2):
        w = 3**H*m
        n = w-2*a+1
        if n < 1:
            continue
        for _ in range(2):
            for i in range(t[-1]):
                n = g(n)
            p = (2*c[-1]+s-1)//3
            D = 3**H*(p//2**H)
            assert n+2*a-1 == w+D
            r = v2(w+D)
            for i in range(r):
                n = g(n)
            w = ((w+D) >> r)*3**r
            assert w == n+2*a-1 and w%2 and w%3**H == 0
    print(s, sorted(B))

counts = Counter()
res = {2: [], 4: [], 6: []}
for s in range(100001):
    if s == 1:
        continue
    kind, c, t = cert(s)
    direct(s, kind, c, t)
    counts[kind] += 1
    if kind == 'ruptura' and t[-1] in res and s < 2*6**(t[-1]//2):
        res[t[-1]].append(s)
    if s in (100, 100000):
        print(s, dict(counts))
# Segunda comprobación de los residuos, incluidos 0, 1, 2 y 3
# mediante representantes positivos de al menos 4.
for H in (1, 2, 3):
    M = 2*6**H
    residues = []
    for s in range(4, M+4):
        x = 0
        for i in range(1, H+1):
            x = (2*x+s-1)//3
            if i < H and x % 2 == 0:
                break
        else:
            if x % 2**(H+1) == 2**H:
                residues.append(s % M)
    assert sorted(residues) == res[2*H]
print(res)
for s, B in [(7,[2]), (8,[4,6]), (9,[1,8]),
             (23,[10,13,20,21,22,25,28,32,33,38,40,50]),
             (24,[1,15,22,24]), (36,[1,23,34,36])]:
    check_basin(s, B)
```

### Salida obtenida

```text
100 {'sube': 34, 'lazo': 2, 'ruptura': 31, 'escalera': 33}
100000 {'sube': 32976, 'lazo': 2, 'ruptura': 33508, 'escalera': 33514}
{2: [7, 8, 9], 4: [23, 24, 52, 53], 6: [36, 172, 173, 263, 264, 400]}
7 [2]
8 [4, 6]
9 [1, 8]
23 [10, 13, 20, 21, 22, 25, 28, 32, 33, 38, 40, 50]
24 [1, 15, 22, 24]
36 [1, 23, 34, 36]
```
