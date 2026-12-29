/-
  GAB · Núcleo Lean N1 · 24 de diciembre de 2026

  Primeros lemas formales de la familia g_ab:
    n impar ↦ ⌊3n/2⌋ + a,   n par ↦ ⌊2n/3⌋ + b.

  Qué queda comprobado aquí si compila sin errores:
    1. Solo importa s = 2a + 3b (desplazamiento de 6).
    2. El cambio a la coordenada y = n + 2a - 1, con S = s - 1.
    3. La "copia" de un paso, que es el corazón de las pruebas de R1.
    4. Los bloques de retorno de s = 7, s = 36 y s = 252, y la diferencia
       entre 36 (Q = 3, impar) y 252 (Q = 22, par).
    5. Para s = 252, las órbitas de los múltiplos impares de 27 crecen
       linealmente: f^(6k)(27m) = 27(m + 22k).

  Sin "sorry". Solo usa omega, split_ifs, ring y push_cast.
  Compilar en DODO-MATH, dentro de un proyecto con Mathlib:
      lake env lean GAB_N1.lean
  Si no sale nada, todo está comprobado. Si sale algún error, pegarlo tal cual.
-/
import Mathlib.Tactic

namespace GAB

/-! ## 1. El mapa original y la dependencia de s -/

/-- El mapa g_ab sobre los naturales. La división de ℕ es la parte entera. -/
def g (a b n : ℕ) : ℕ := if n % 2 = 1 then 3 * n / 2 + a else 2 * n / 3 + b

/-- Solo importa s = 2a + 3b: cambiar (a, b) por (a - 3, b + 2)
    da el mismo mapa desplazado 6 unidades. -/
theorem g_shift (a b x : ℕ) (ha : 3 ≤ a) :
    g (a - 3) (b + 2) (x + 6) = g a b x + 6 := by
  unfold g
  split_ifs <;> omega

/-! ## 2. La coordenada y -/

/-- El mismo mapa sobre los enteros. Con divisor positivo, la división de ℤ
    es la parte entera por abajo. -/
def gz (a b n : ℤ) : ℤ := if n % 2 = 1 then 3 * n / 2 + a else 2 * n / 3 + b

/-- El mapa en la coordenada y: y par ↦ 3y/2, y impar ↦ ⌊(2y + S)/3⌋. -/
def f (S y : ℤ) : ℤ := if y % 2 = 0 then 3 * y / 2 else (2 * y + S) / 3

/-- Con y = n + 2a - 1 y S = 2a + 3b - 1, el mapa g_ab se convierte en f. -/
theorem conj_y (a b n : ℤ) :
    f (2 * a + 3 * b - 1) (n + 2 * a - 1) = gz a b n + 2 * a - 1 := by
  unfold f gz
  split_ifs <;> omega

/-! ## 3. La copia de un paso -/

/-- Sumar a un y par un número par 2e: la imagen se desplaza 3e. -/
theorem f_shift_even (S y e : ℤ) (hy : y % 2 = 0) :
    f S (y + 2 * e) = f S y + 3 * e := by
  unfold f
  split_ifs <;> omega

/-- Sumar a un y impar un múltiplo de 6, 6e: la imagen se desplaza 4e. -/
theorem f_shift_odd (S y e : ℤ) (hy : y % 2 = 1) :
    f S (y + 6 * e) = f S y + 4 * e := by
  unfold f
  split_ifs <;> omega

/-! ## 4. Bloques de retorno -/

/-- s = 7 (S = 6): H = 1, P = 2, Q = 1. Para m impar, 3m vuelve en 2 pasos a 3(m + 1). -/
theorem block_s7 (m : ℤ) (hm : m % 2 = 1) :
    f 6 (f 6 (3 * m)) = 3 * (m + 1) := by
  have h1 : f 6 (3 * m) = 2 + 2 * m := by unfold f; split_ifs <;> omega
  have h2 : f 6 (2 + 2 * m) = 3 + 3 * m := by unfold f; split_ifs <;> omega
  rw [h1, h2]; ring

/-- s = 36 (S = 35): H = 3, P = 6, Q = 3 (impar, ruptura).
    Cada paso es la fórmula de copia z_k + 2^(j_k) 3^(3 - j_k) m. -/
theorem block_s36 (m : ℤ) (hm : m % 2 = 1) :
    f 35 (f 35 (f 35 (f 35 (f 35 (f 35 (27 * m)))))) = 27 * (m + 3) := by
  have h1 : f 35 (27 * m) = 11 + 18 * m := by unfold f; split_ifs <;> omega
  have h2 : f 35 (11 + 18 * m) = 19 + 12 * m := by unfold f; split_ifs <;> omega
  have h3 : f 35 (19 + 12 * m) = 24 + 8 * m := by unfold f; split_ifs <;> omega
  have h4 : f 35 (24 + 8 * m) = 36 + 12 * m := by unfold f; split_ifs <;> omega
  have h5 : f 35 (36 + 12 * m) = 54 + 18 * m := by unfold f; split_ifs <;> omega
  have h6 : f 35 (54 + 18 * m) = 81 + 27 * m := by unfold f; split_ifs <;> omega
  rw [h1, h2, h3, h4, h5, h6]; ring

/-- En s = 36 el resultado 27(m + 3) es par, así que sigue un paso extra de 3/2:
    es lo que produce el escape exponencial. -/
theorem extra_s36 (m : ℤ) (hm : m % 2 = 1) :
    f 35 (27 * (m + 3)) = 81 * ((m + 3) / 2) := by
  unfold f
  split_ifs <;> omega

/-- s = 252 = 36 + 6^3 (S = 251): mismo H = 3 y P = 6, pero Q = 22 (par, escalera). -/
theorem block_s252 (m : ℤ) (hm : m % 2 = 1) :
    f 251 (f 251 (f 251 (f 251 (f 251 (f 251 (27 * m)))))) = 27 * (m + 22) := by
  have h1 : f 251 (27 * m) = 83 + 18 * m := by unfold f; split_ifs <;> omega
  have h2 : f 251 (83 + 18 * m) = 139 + 12 * m := by unfold f; split_ifs <;> omega
  have h3 : f 251 (139 + 12 * m) = 176 + 8 * m := by unfold f; split_ifs <;> omega
  have h4 : f 251 (176 + 8 * m) = 264 + 12 * m := by unfold f; split_ifs <;> omega
  have h5 : f 251 (264 + 12 * m) = 396 + 18 * m := by unfold f; split_ifs <;> omega
  have h6 : f 251 (396 + 18 * m) = 594 + 27 * m := by unfold f; split_ifs <;> omega
  rw [h1, h2, h3, h4, h5, h6]; ring

/-! ## 5. Iteración y escape lineal en s = 252 -/

/-- fit S k y = f aplicado k veces a y. -/
def fit (S : ℤ) : ℕ → ℤ → ℤ
  | 0, y => y
  | k + 1, y => fit S k (f S y)

theorem fit_add (S : ℤ) (a b : ℕ) (y : ℤ) :
    fit S (a + b) y = fit S a (fit S b y) := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    show fit S (a + b + 1) y = fit S a (fit S b (f S y))
    exact ih (f S y)

/-- Escape lineal: para m impar, cada bloque de 6 pasos suma 27·22.
    Así la órbita de 27m crece sin límite, de forma lineal. -/
theorem linear_s252 (m : ℤ) (hm : m % 2 = 1) (k : ℕ) :
    fit 251 (6 * k) (27 * m) = 27 * (m + 22 * k) := by
  induction k generalizing m with
  | zero => simp [fit]
  | succ k ih =>
    have h6 : fit 251 6 (27 * m) = 27 * (m + 22) := by
      show f 251 (f 251 (f 251 (f 251 (f 251 (f 251 (27 * m)))))) = 27 * (m + 22)
      exact block_s252 m hm
    have hm' : (m + 22) % 2 = 1 := by omega
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, fit_add, h6, ih (m + 22) hm']
    push_cast
    ring

end GAB
