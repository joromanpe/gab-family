/-
  GAB · Núcleo Lean N3 · 25 de diciembre de 2026

  Lleva la escalera de N2 al mapa original sobre los naturales:
      g_ab(n) = ⌊3n/2⌋ + a si n es impar,   ⌊2n/3⌋ + b si n es par.

  Qué queda comprobado aquí si compila sin errores:
    1. La traducción entre g_ab y la coordenada y, para cualquier número de pasos.
    2. Escalera en g_ab (condicional al prefijo): g^(kP)(n) = n + k·3^H·Q.
       Con Q > 0, la órbita no está acotada.
    3. Caso concreto, sin hipótesis sobre el prefijo. Si 2a + 3b = 252 y
       n + 2a ≡ 28 (mod 54), entonces g^(6k)(n) = n + 594k para todo k,
       y la órbita completa tiende a infinito.
    4. El ejemplo más simple, a = 0 y b = 84: vale para todo n ≡ 28 (mod 54).

  La primera parte (namespace GAB2) es una copia literal de GAB_N2.lean, para
  que el archivo se compile solo. Lo nuevo está en el namespace GAB3.
  No importa Mathlib. Sin huecos en las pruebas.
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

namespace GAB3
open GAB2

/-- El mapa original sobre los naturales (`/` es la parte entera). -/
def g (a b n : Nat) : Nat := if n % 2 = 1 then 3 * n / 2 + a else 2 * n / 3 + b

/-- `git a b k n` es g_ab aplicado k veces a n. -/
def git (a b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => g a b (git a b k n)

theorem git_add (a b j k n : Nat) : git a b (j + k) n = git a b j (git a b k n) := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add]
    show g a b (git a b (j + k) n) = g a b (git a b j (git a b k n))
    rw [ih]

/-! ## 1. Traducción entre g_ab y f -/

theorem puente (a b n : Nat) :
    f (2 * a + 3 * b - 1) (n + 2 * a - 1) = (g a b n : Int) + 2 * a - 1 := by
  unfold f g
  repeat' split
  all_goals omega

theorem puente_iter (a b n k : Nat) :
    fit (2 * a + 3 * b - 1) k (n + 2 * a - 1) = (git a b k n : Int) + 2 * a - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show f _ (fit _ k _) = (g a b (git a b k n) : Int) + 2 * a - 1
    rw [ih, puente]

/-! ## 2. La escalera en g_ab, condicional al prefijo -/

theorem escalera_g (a b n L p : Nat) (m Q : Int)
    (hn : (n : Int) + 2 * a - 1 = 3 ^ (L + 1) * m) (hm : m % 2 = 1) (hQ : Q % 2 = 0)
    (hv : ∀ t, t < p → valido (pre (2 * a + 3 * b - 1) L t))
    (hj : (pre (2 * a + 3 * b - 1) L p).j = 0)
    (hz : (pre (2 * a + 3 * b - 1) L p).z = 3 ^ (L + 1) * Q) (k : Nat) :
    (git a b (k * (p + 1)) n : Int) = n + k * (3 ^ (L + 1) * Q) := by
  have h1 := puente_iter a b n (k * (p + 1))
  rw [hn, escalera _ m Q L p hm hQ hv hj hz k, Int.mul_add, ← hn] at h1
  have e : (3 : Int) ^ (L + 1) * (k * Q) = k * (3 ^ (L + 1) * Q) := by ac_rfl
  rw [e] at h1
  omega

theorem no_acotada (a b n L p : Nat) (m Q : Int)
    (hn : (n : Int) + 2 * a - 1 = 3 ^ (L + 1) * m) (hm : m % 2 = 1) (hQ : Q % 2 = 0)
    (hv : ∀ t, t < p → valido (pre (2 * a + 3 * b - 1) L t))
    (hj : (pre (2 * a + 3 * b - 1) L p).j = 0)
    (hz : (pre (2 * a + 3 * b - 1) L p).z = 3 ^ (L + 1) * Q) (hpos : 0 < Q) (B : Nat) :
    ∃ k, B < git a b k n := by
  refine ⟨(B + 1) * (p + 1), ?_⟩
  have h := escalera_g a b n L p m Q hn hm hQ hv hj hz (B + 1)
  have hc : (0 : Int) < 3 ^ (L + 1) * Q := Int.mul_pos (Int.pow_pos (by decide)) hpos
  have h2 : ((B + 1 : Nat) : Int) * 1 ≤ ((B + 1 : Nat) : Int) * (3 ^ (L + 1) * Q) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ## 3. El caso 2a + 3b = 252 -/

/-- Fórmula exacta: cada 6 pasos la órbita sube 594. -/
theorem s252_exacto (a b n : Nat) (hs : 2 * a + 3 * b = 252)
    (hn : (n + 2 * a) % 54 = 28) (k : Nat) :
    git a b (6 * k) n = n + 594 * k := by
  have hS : (2 * a + 3 * b - 1 : Int) = 251 := by omega
  have h := escalera_g a b n 2 5 (((n : Int) + 2 * a - 1) / 27) 22
    (by show _ = (27 : Int) * _; omega) (by omega) (by decide)
    (by rw [hS]; decide) (by rw [hS]; decide) (by rw [hS]; decide) k
  have e : (3 : Int) ^ (2 + 1) * 22 = 594 := by decide
  rw [e, Nat.mul_comm k] at h
  change (git a b (6 * k) n : Int) = _ at h
  omega

/-- Un paso no puede bajar de 2n/3 (menos el redondeo). -/
theorem cota (a b n : Nat) : 2 * n ≤ 3 * g a b n + 2 := by
  unfold g
  split <;> omega

/-- La órbita completa tiende a infinito, no solo cada seis pasos. -/
theorem s252_infinito (a b n : Nat) (hs : 2 * a + 3 * b = 252)
    (hn : (n + 2 * a) % 54 = 28) (B : Nat) :
    ∃ K, ∀ k, K ≤ k → B < git a b k n := by
  refine ⟨6 * (B + 1), fun k hk => ?_⟩
  have hx := s252_exacto a b n hs hn (k / 6)
  have hd : k = k % 6 + 6 * (k / 6) := by omega
  have hr : k % 6 < 6 := Nat.mod_lt _ (by decide)
  have hq : B + 1 ≤ k / 6 := by omega
  rw [hd, git_add, hx]
  have hbig : 594 * (B + 1) ≤ n + 594 * (k / 6) := by omega
  generalize n + 594 * (k / 6) = x at hbig ⊢
  have c0 := cota a b x
  have c1 := cota a b (git a b 1 x)
  have c2 := cota a b (git a b 2 x)
  have c3 := cota a b (git a b 3 x)
  have c4 := cota a b (git a b 4 x)
  change 2 * x ≤ 3 * git a b 1 x + 2 at c0
  change 2 * git a b 1 x ≤ 3 * git a b 2 x + 2 at c1
  change 2 * git a b 2 x ≤ 3 * git a b 3 x + 2 at c2
  change 2 * git a b 3 x ≤ 3 * git a b 4 x + 2 at c3
  change 2 * git a b 4 x ≤ 3 * git a b 5 x + 2 at c4
  have h0 : git a b 0 x = x := rfl
  have hc : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hc with e | e | e | e | e | e <;> rw [e] <;> omega

/-! ## 4. El ejemplo más simple: a = 0, b = 84 -/

/-- n impar ↦ ⌊3n/2⌋, n par ↦ ⌊2n/3⌋ + 84. Para todo n ≡ 28 (mod 54). -/
theorem ejemplo (n : Nat) (hn : n % 54 = 28) (k : Nat) :
    git 0 84 (6 * k) n = n + 594 * k :=
  s252_exacto 0 84 n (by decide) (by omega) k

theorem ejemplo_infinito (n : Nat) (hn : n % 54 = 28) (B : Nat) :
    ∃ K, ∀ k, K ≤ k → B < git 0 84 k n :=
  s252_infinito 0 84 n (by decide) (by omega) B

end GAB3
