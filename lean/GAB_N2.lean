/-
  GAB · Núcleo Lean N2 · 25 de diciembre de 2026

  Segundo bloque de lemas formales de la familia g_ab, ya para cualquier s.
  Trabajamos en la coordenada y = n + 2a - 1, con S = s - 1:
      y par   ↦ 3y/2,
      y impar ↦ h(y) = ⌊(2y + S)/3⌋.

  Qué queda comprobado aquí si compila sin errores:
    1. La copia de un paso con exponentes: si y - z = 2^(j+1)·3^i·m,
       un paso par da diferencia 2^j·3^(i+1)·m y, si i ≥ 1, un paso impar
       da 2^(j+2)·3^(i-1)·m.
    2. El lema de copia general. Desde 3^H·m con m impar, la órbita copia el
       prefijo que sale de 0 (con el paso h forzado al principio):
           f^(t+1)(3^H m) = z_t + 2^(j_t)·3^(i_t)·m,
       mientras ese prefijo sea válido (altura j ≥ 1 y, antes de cada paso
       impar, exponente i ≥ 1). Además i_t + j_t = H en todo el tramo.
    3. El bloque de retorno: si el prefijo vuelve a altura 0 en el paso P
       con z = 3^H·Q, entonces f^P(3^H m) = 3^H (m + Q).
    4. La escalera: si además Q es par, f^(kP)(3^H m) = 3^H (m + kQ),
       y la órbita crece linealmente.
    5. La ruptura: si Q es impar, m + Q es par y el paso siguiente
       multiplica por 3/2.
    6. Como comprobación, los bloques de N1 (s = 7, 36 y 252) salen como
       casos particulares, con las condiciones verificadas por `decide`.

  Aquí H = L + 1, para no tener que suponer H ≥ 1.

  No importa Mathlib: solo usa el núcleo de Lean 4 (omega, split, decide,
  ac_rfl, simp, cases, induction). Compilado con Lean 4.30.0-rc2
  (commit 3dc1a088). Sin "sorry".
-/

namespace GAB2

/-! ## 1. El mapa, el paso impar y la iteración -/

/-- El mapa en la coordenada y. Con divisor positivo, `/` en ℤ es la parte entera. -/
def f (S y : Int) : Int := if y % 2 = 0 then 3 * y / 2 else (2 * y + S) / 3

/-- El paso impar. En el arranque desde 0 se aplica aunque 0 sea par. -/
def h (S y : Int) : Int := (2 * y + S) / 3

/-- `fit S k y` es f aplicado k veces a y. -/
def fit (S : Int) : Nat → Int → Int
  | 0, y => y
  | k + 1, y => f S (fit S k y)

theorem fit_add (S : Int) (a b : Nat) (y : Int) :
    fit S (a + b) y = fit S a (fit S b y) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; show f S (fit S (a + b) y) = f S (fit S a (fit S b y)); rw [ih]

/-! ## 2. Desplazamientos de un paso -/

/-- A un y par se le suma 2e: la imagen se desplaza 3e. -/
theorem shift_even (S y e : Int) (hy : y % 2 = 0) :
    f S (y + 2 * e) = f S y + 3 * e := by
  unfold f
  repeat' split
  all_goals omega

/-- A un y impar se le suma 6e: la imagen se desplaza 4e. -/
theorem shift_odd (S y e : Int) (hy : y % 2 = 1) :
    f S (y + 2 * (3 * e)) = f S y + 4 * e := by
  unfold f
  repeat' split
  all_goals omega

/-! ## 3. La copia de un paso con exponentes -/

theorem copy_even (S z m : Int) (i j : Nat) (hz : z % 2 = 0) :
    f S (z + 2 ^ (j + 1) * 3 ^ i * m) = f S z + 2 ^ j * 3 ^ (i + 1) * m := by
  have e1 : (2 : Int) ^ (j + 1) * 3 ^ i * m = 2 * (2 ^ j * 3 ^ i * m) := by
    rw [Int.pow_succ]; ac_rfl
  have e2 : (2 : Int) ^ j * 3 ^ (i + 1) * m = 3 * (2 ^ j * 3 ^ i * m) := by
    rw [Int.pow_succ]; ac_rfl
  rw [e1, e2]
  exact shift_even S z _ hz

theorem copy_odd (S z m : Int) (i j : Nat) (hz : z % 2 = 1) :
    f S (z + 2 ^ (j + 1) * 3 ^ (i + 1) * m) = f S z + 2 ^ (j + 1 + 1) * 3 ^ i * m := by
  have e1 : (2 : Int) ^ (j + 1) * 3 ^ (i + 1) * m = 2 * (3 * (2 ^ j * 3 ^ i * m)) := by
    rw [Int.pow_succ, Int.pow_succ]; ac_rfl
  have e2 : (2 : Int) ^ (j + 1 + 1) * 3 ^ i * m = 4 * (2 ^ j * 3 ^ i * m) := by
    rw [Int.pow_succ, Int.pow_succ, show (4 : Int) = 2 * 2 from rfl]; ac_rfl
  rw [e1, e2]
  exact shift_odd S z _ hz

/-- El arranque: desde 3^(L+1)·m, el paso h deja la diferencia 2·3^L·m respecto a h(0). -/
theorem copy_start (S m : Int) (L : Nat) :
    h S (3 ^ (L + 1) * m) = h S 0 + 2 ^ 1 * 3 ^ L * m := by
  have e1 : (3 : Int) ^ (L + 1) * m = 3 * (3 ^ L * m) := by
    rw [Int.pow_succ]; ac_rfl
  have e2 : (2 : Int) ^ 1 * 3 ^ L * m = 2 * (3 ^ L * m) := by
    rw [Int.pow_one]; ac_rfl
  rw [e1, e2]
  unfold h
  omega

theorem odd_pow3 (L : Nat) : (3 : Int) ^ L % 2 = 1 := by
  induction L with
  | zero => decide
  | succ L ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide

/-! ## 4. El prefijo desde 0 y el lema de copia general -/

/-- Estado del prefijo: valor z, exponente de 3 (i) y altura (j). -/
structure Est where
  z : Int
  i : Nat
  j : Nat

/-- Un paso del prefijo: par baja la altura, impar la sube. -/
def paso (S : Int) (p : Est) : Est :=
  if p.z % 2 = 0 then ⟨3 * p.z / 2, p.i + 1, p.j - 1⟩
  else ⟨(2 * p.z + S) / 3, p.i - 1, p.j + 1⟩

/-- `pre S L t` es el estado tras t + 1 pasos, empezando en 0 con h forzado. -/
def pre (S : Int) (L : Nat) : Nat → Est
  | 0 => ⟨h S 0, L, 1⟩
  | t + 1 => paso S (pre S L t)

/-- Condición para poder copiar el paso siguiente. -/
abbrev valido (p : Est) : Prop := 1 ≤ p.j ∧ (p.z % 2 = 1 → 1 ≤ p.i)

/-- En un tramo válido, i + j = H = L + 1. -/
theorem suma (S : Int) (L n : Nat) (hv : ∀ t, t < n → valido (pre S L t)) :
    (pre S L n).i + (pre S L n).j = L + 1 := by
  induction n with
  | zero => show L + 1 = L + 1; rfl
  | succ n ih =>
    have ih' := ih (fun t ht => hv t (by omega))
    obtain ⟨hj, hi⟩ := hv n (by omega)
    show (paso S (pre S L n)).i + (paso S (pre S L n)).j = L + 1
    unfold paso
    split
    · show (pre S L n).i + 1 + ((pre S L n).j - 1) = L + 1
      omega
    · rename_i hz
      have hi' := hi (by omega)
      show (pre S L n).i - 1 + ((pre S L n).j + 1) = L + 1
      omega

/-- **Lema de copia general.** Para m impar y un tramo válido del prefijo,
    f^(n+1)(3^(L+1) m) = z_n + 2^(j_n) 3^(i_n) m. -/
theorem copia (S m : Int) (L : Nat) (hm : m % 2 = 1) (n : Nat)
    (hv : ∀ t, t < n → valido (pre S L t)) :
    fit S (n + 1) (3 ^ (L + 1) * m)
      = (pre S L n).z + 2 ^ (pre S L n).j * 3 ^ (pre S L n).i * m := by
  induction n with
  | zero =>
    have hodd : (3 ^ (L + 1) * m) % 2 = 1 := by
      rw [Int.mul_emod, odd_pow3, hm]; decide
    show f S (3 ^ (L + 1) * m) = h S 0 + 2 ^ 1 * 3 ^ L * m
    unfold f
    rw [if_neg (by omega)]
    exact copy_start S m L
  | succ n ih =>
    have ih' := ih (fun t ht => hv t (by omega))
    obtain ⟨hj, hi⟩ := hv n (by omega)
    show f S (fit S (n + 1) (3 ^ (L + 1) * m))
      = (paso S (pre S L n)).z + 2 ^ (paso S (pre S L n)).j * 3 ^ (paso S (pre S L n)).i * m
    rw [ih']
    generalize pre S L n = p at hj hi ⊢
    obtain ⟨z, i, j⟩ := p
    cases j with
    | zero => exact absurd hj (by simp)
    | succ j =>
      by_cases hz : z % 2 = 0
      · have hf : f S z = 3 * z / 2 := by unfold f; rw [if_pos hz]
        unfold paso
        rw [if_pos hz]
        show f S (z + 2 ^ (j + 1) * 3 ^ i * m) = 3 * z / 2 + 2 ^ (j + 1 - 1) * 3 ^ (i + 1) * m
        rw [Nat.add_sub_cancel, copy_even S z m i j hz, hf]
      · have hz1 : z % 2 = 1 := by omega
        have hf : f S z = (2 * z + S) / 3 := by unfold f; rw [if_neg hz]
        cases i with
        | zero => exact absurd (hi hz1) (by simp)
        | succ i =>
          unfold paso
          rw [if_neg hz]
          show f S (z + 2 ^ (j + 1) * 3 ^ (i + 1) * m)
            = (2 * z + S) / 3 + 2 ^ (j + 1 + 1) * 3 ^ (i + 1 - 1) * m
          rw [Nat.add_sub_cancel, copy_odd S z m i j hz1, hf]

/-! ## 5. Bloque de retorno, escalera y ruptura -/

/-- **Bloque de retorno.** Si el prefijo vuelve a altura 0 tras P = n + 1 pasos
    con z = 3^H·Q, entonces f^P(3^H m) = 3^H (m + Q). -/
theorem retorno (S m Q : Int) (L n : Nat) (hm : m % 2 = 1)
    (hv : ∀ t, t < n → valido (pre S L t))
    (hj : (pre S L n).j = 0) (hz : (pre S L n).z = 3 ^ (L + 1) * Q) :
    fit S (n + 1) (3 ^ (L + 1) * m) = 3 ^ (L + 1) * (m + Q) := by
  have hs := suma S L n hv
  have hi : (pre S L n).i = L + 1 := by omega
  rw [copia S m L hm n hv, hj, hz, hi, Int.pow_zero, Int.one_mul, Int.mul_add, Int.add_comm]

/-- **Escalera.** Si además Q es par, cada bloque suma 3^H·Q:
    f^(kP)(3^H m) = 3^H (m + kQ). -/
theorem escalera (S m Q : Int) (L n : Nat) (hm : m % 2 = 1) (hQ : Q % 2 = 0)
    (hv : ∀ t, t < n → valido (pre S L t))
    (hj : (pre S L n).j = 0) (hz : (pre S L n).z = 3 ^ (L + 1) * Q) (k : Nat) :
    fit S (k * (n + 1)) (3 ^ (L + 1) * m) = 3 ^ (L + 1) * (m + k * Q) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_mul]
    show 3 ^ (L + 1) * m = 3 ^ (L + 1) * (m + ((0 : Nat) : Int) * Q)
    rw [Int.natCast_zero, Int.zero_mul, Int.add_zero]
  | succ k ih =>
    rw [Nat.succ_mul, fit_add, retorno S m Q L n hm hv hj hz, ih (m + Q) (by omega)]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    congr 1
    omega

/-- **Ruptura.** Si Q es impar, 3^H (m + Q) es par y el paso siguiente
    lo multiplica por 3/2: el resultado es 3^(H+1)·((m + Q)/2). -/
theorem ruptura (S m Q : Int) (L : Nat) (hm : m % 2 = 1) (hQ : Q % 2 = 1) :
    f S (3 ^ (L + 1) * (m + Q)) = 3 ^ (L + 1 + 1) * ((m + Q) / 2) := by
  have hw : m + Q = 2 * ((m + Q) / 2) := by omega
  generalize (m + Q) / 2 = w at hw ⊢
  rw [hw]
  have e1 : (3 : Int) ^ (L + 1) * (2 * w) = 2 * (3 ^ (L + 1) * w) := by ac_rfl
  have e2 : (3 : Int) ^ (L + 1 + 1) * w = 3 * (3 ^ (L + 1) * w) := by
    rw [Int.pow_succ (3 : Int) (L + 1)]; ac_rfl
  rw [e1, e2]
  unfold f
  rw [if_pos (by omega)]
  omega

/-! ## 6. Los bloques de N1 como casos particulares -/

/-- s = 7 (S = 6, H = 1, P = 2, Q = 1). -/
theorem s7 (m : Int) (hm : m % 2 = 1) :
    fit 6 2 (3 ^ 1 * m) = 3 ^ 1 * (m + 1) :=
  retorno 6 m 1 0 1 hm (by decide) (by decide) (by decide)

/-- s = 36 (S = 35, H = 3, P = 6, Q = 3, impar: ruptura). -/
theorem s36 (m : Int) (hm : m % 2 = 1) :
    fit 35 6 (3 ^ 3 * m) = 3 ^ 3 * (m + 3) :=
  retorno 35 m 3 2 5 hm (by decide) (by decide) (by decide)

theorem s36_ruptura (m : Int) (hm : m % 2 = 1) :
    f 35 (3 ^ 3 * (m + 3)) = 3 ^ 4 * ((m + 3) / 2) :=
  ruptura 35 m 3 2 hm (by decide)

/-- s = 252 (S = 251, H = 3, P = 6, Q = 22, par: escalera). -/
theorem s252 (m : Int) (hm : m % 2 = 1) :
    fit 251 6 (3 ^ 3 * m) = 3 ^ 3 * (m + 22) :=
  retorno 251 m 22 2 5 hm (by decide) (by decide) (by decide)

theorem s252_escalera (m : Int) (hm : m % 2 = 1) (k : Nat) :
    fit 251 (k * 6) (3 ^ 3 * m) = 3 ^ 3 * (m + k * 22) :=
  escalera 251 m 22 2 5 hm (by decide) (by decide) (by decide) (by decide) k

end GAB2
