/-
  GAB · Núcleo Lean N4 · 25 de diciembre de 2026
  Retorno general con Q > 0: escape a infinito.

      g_ab(n) = ⌊3n/2⌋ + a si n es impar,   ⌊2n/3⌋ + b si n es par.
      S = 2a + 3b - 1,   y = n + 2a - 1,   h(y) = ⌊(2y + S)/3⌋.

  Recurrencia:  c_0 = 0,  p_i = h(c_{i-1}),  λ_i = ν₂(p_i),  c_i = p_i + c_{λ_i}.
  Hay retorno en H si H ≥ 1 es el primer índice con 2^H ∣ p_H.
  Entonces Q = p_H / 2^H. (Con p_H = 0 también hay retorno, con Q = 0.)

  Qué queda comprobado aquí si compila sin errores:
    1. `copia`: el lema de copia sale solo de la recurrencia.
    2. `bloque`: con retorno en H, un mismo número P ≥ 1 de pasos lleva
       3^H·m a 3^H·(m + Q) para todo m impar.
    3. `tiende_de_no_acotada`: para cualquier F : ℕ → ℕ, una órbita no
       acotada tiende a infinito.
    4. `escape`: si hay retorno con Q > 0, toda semilla n con
       n + 2a - 1 = 3^H·m, m > 0 (par o impar), tiende a infinito. Q par o impar.
    5. `escape_infinitas`: hay infinitas semillas así.
    6. `escalera_general`: si además Q es par, f^(kP)(3^H m) = 3^H (m + kQ).

  Las definiciones f, h, fit, g, git son las de N2 y N3. Archivo independiente,
  sin Mathlib. Lean 4.30.0-rc2.
-/

namespace GAB4

/-! ## 1. Definiciones -/

def f (S y : Int) : Int := if y % 2 = 0 then 3 * y / 2 else (2 * y + S) / 3

def h (S y : Int) : Int := (2 * y + S) / 3

def fit (S : Int) : Nat → Int → Int
  | 0, y => y
  | k + 1, y => f S (fit S k y)

def g (a b n : Nat) : Nat := if n % 2 = 1 then 3 * n / 2 + a else 2 * n / 3 + b

def git (a b : Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => g a b (git a b k n)

/-- Valoración 2-ádica (con el convenio v2 0 = 0, que no se usa). -/
def v2 (n : Nat) : Nat :=
  if h0 : n = 0 then 0 else if n % 2 = 0 then v2 (n / 2) + 1 else 0
termination_by n
decreasing_by omega

/-- La recurrencia c_i. El último `else` solo se alcanza si ya hubo retorno. -/
def c (S : Int) : Nat → Int
  | 0 => 0
  | i + 1 =>
    if _h : v2 (h S (c S i)).natAbs < i + 1
    then h S (c S i) + c S (v2 (h S (c S i)).natAbs)
    else 0
termination_by i => i

/-- p_i = h(c_{i-1}), para i ≥ 1. -/
def p (S : Int) (i : Nat) : Int := h S (c S (i - 1))

/-- Primer retorno en la altura H. -/
def RetornoEn (S : Int) (H : Nat) : Prop :=
  1 ≤ H ∧ (2 : Int) ^ H ∣ p S H ∧ ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i

/-- Q = p_H / 2^H. -/
def Q (S : Int) (H : Nat) : Int := p S H / 2 ^ H

/-- La sucesión u tiende a infinito. -/
def TiendeInf (u : Nat → Nat) : Prop := ∀ B, ∃ K, ∀ k, K ≤ k → B < u k

/-! ## 2. Lemas auxiliares -/

theorem fit_add (S : Int) (a b : Nat) (y : Int) :
    fit S (a + b) y = fit S a (fit S b y) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    show f S (fit S (a + b) y) = f S (fit S a (fit S b y))
    rw [ih]

theorem v2_spec (n : Nat) (hn : n ≠ 0) : ∃ u, n = 2 ^ v2 n * u ∧ u % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold v2
    rw [dif_neg hn]
    by_cases he : n % 2 = 0
    · rw [if_pos he]
      obtain ⟨u, hu, ho⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨u, ?_, ho⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← hu]
      omega
    · rw [if_neg he]
      exact ⟨n, by simp, by omega⟩

theorem v2_int (x : Int) (hx : x ≠ 0) : ∃ u : Int, x = 2 ^ v2 x.natAbs * u ∧ u % 2 = 1 := by
  obtain ⟨u, hu, ho⟩ := v2_spec x.natAbs (by omega)
  have hc : (x.natAbs : Int) = 2 ^ v2 x.natAbs * (u : Int) := by
    have := congrArg (Nat.cast : Nat → Int) hu
    rw [Int.natCast_mul, Int.natCast_pow] at this
    exact this
  rcases Int.natAbs_eq x with e | e
  · exact ⟨u, by rw [← hc]; exact e, by omega⟩
  · exact ⟨-u, by rw [Int.mul_neg, ← hc]; exact e, by omega⟩

/-- Antes del retorno, λ_i < i y se cumple la recurrencia. -/
theorem paso_rec (S : Int) (i : Nat) (hnr : ¬ (2 : Int) ^ (i + 1) ∣ p S (i + 1)) :
    ∃ l u, l < i + 1 ∧ p S (i + 1) = 2 ^ l * u ∧ u % 2 = 1 ∧
      c S (i + 1) = p S (i + 1) + c S l := by
  have hp : p S (i + 1) = h S (c S i) := rfl
  have h0 : p S (i + 1) ≠ 0 := fun e => hnr (by rw [e]; exact Int.dvd_zero _)
  obtain ⟨u, hu, ho⟩ := v2_int _ h0
  have hl : v2 (p S (i + 1)).natAbs < i + 1 := by
    apply Nat.lt_of_not_le
    intro hle
    apply hnr
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨2 ^ d * u, ?_⟩
    rw [← Int.mul_assoc, ← Int.pow_add, ← hd]
    exact hu
  refine ⟨_, u, hl, hu, ho, ?_⟩
  rw [hp] at hl ⊢
  rw [c, dif_pos hl]

theorem pow2_par (i : Nat) (m : Int) : (2 ^ (i + 1) * m) % 2 = 0 := by
  have e : (2 : Int) ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [Int.pow_succ]; ac_rfl
  omega

/-- c_i es impar para 1 ≤ i < H. -/
theorem c_impar (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (h1 : 1 ≤ i) (hi : i < H) : c S i % 2 = 1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨l, u, hl, hp, ho, hc⟩ := paso_rec S i (hnr _ h1 hi)
      rw [hc]
      cases l with
      | zero =>
        have e0 : c S 0 = 0 := by rw [c]
        rw [Int.pow_zero, Int.one_mul] at hp
        omega
      | succ l =>
        have := ih (l + 1) hl (by omega) (by omega)
        have := pow2_par l u
        omega

/-- v pasos pares seguidos: 2^v·w ↦ 3^v·w. -/
theorem bajada (S : Int) (v : Nat) (w : Int) : fit S v (2 ^ v * w) = 3 ^ v * w := by
  induction v generalizing w with
  | zero => simp [fit]
  | succ v ih =>
    have e1 : (2 : Int) ^ (v + 1) * w = 2 ^ v * (2 * w) := by rw [Int.pow_succ]; ac_rfl
    have e2 : (3 : Int) ^ v * (2 * w) = 2 * (3 ^ v * w) := by ac_rfl
    have e3 : (3 : Int) ^ (v + 1) * w = 3 * (3 ^ v * w) := by rw [Int.pow_succ]; ac_rfl
    show f S (fit S v (2 ^ (v + 1) * w)) = _
    rw [e1, ih, e2, e3]
    unfold f
    rw [if_pos (by omega)]
    omega

/-- Paso impar desde c_i + 2^i·3m. -/
theorem subida (S : Int) (i : Nat) (m : Int) (ho : (c S i + 2 ^ i * (3 * m)) % 2 = 1) :
    f S (c S i + 2 ^ i * (3 * m)) = p S (i + 1) + 2 ^ (i + 1) * m := by
  have e1 : (2 : Int) ^ i * (3 * m) = 3 * (2 ^ i * m) := by ac_rfl
  have e2 : (2 : Int) ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [Int.pow_succ]; ac_rfl
  have hp : p S (i + 1) = (2 * c S i + S) / 3 := rfl
  unfold f
  rw [if_neg (by omega), hp, e1, e2]
  omega

theorem impar_en (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (hi : i < H) (m : Int) (hm : m % 2 = 1) :
    (c S i + 2 ^ i * (3 * m)) % 2 = 1 := by
  cases i with
  | zero =>
    have e0 : c S 0 = 0 := by rw [c]
    rw [e0, Int.pow_zero]; omega
  | succ i =>
    have := c_impar S H hnr (i + 1) (by omega) hi
    have := pow2_par i (3 * m)
    omega

/-! ## 3. Copia y bloque de retorno, sin hipótesis sobre el prefijo -/

/-- **Copia.** Para i < H hay un número k de pasos, el mismo para todo m impar,
    que lleva 3^i·m a c_i + 2^i·m. -/
theorem copia (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (hi : i < H) :
    ∃ k, ∀ m : Int, m % 2 = 1 → fit S k (3 ^ i * m) = c S i + 2 ^ i * m := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      refine ⟨0, fun m _ => ?_⟩
      have e0 : c S 0 = 0 := by rw [c]
      rw [e0]; simp [fit]
    | succ i =>
      obtain ⟨k1, h1⟩ := ih i (by omega) (by omega)
      obtain ⟨l, u, hl, hp, ho, hc⟩ := paso_rec S i (hnr _ (by omega) hi)
      obtain ⟨k2, h2⟩ := ih l hl (by omega)
      refine ⟨k2 + (l + (1 + k1)), fun m hm => ?_⟩
      have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
      obtain ⟨d, hd⟩ : ∃ d, i + 1 = l + (d + 1) := ⟨i - l, by omega⟩
      have e2 : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ l * (u + 2 ^ (d + 1) * m) := by
        rw [hp, hd, Int.pow_add, Int.mul_add]; ac_rfl
      have hodd : (u + 2 ^ (d + 1) * m) % 2 = 1 := by
        have := pow2_par d m
        omega
      rw [fit_add, fit_add, fit_add, e1, h1 (3 * m) (by omega)]
      change fit S k2 (fit S l (f S (c S i + 2 ^ i * (3 * m)))) = _
      rw [subida S i m (impar_en S H hnr i (by omega) m hm), e2, bajada,
        h2 _ hodd, ← e2, hc]
      omega

/-- **Bloque de retorno.** P ≥ 1 no depende de m. -/
theorem bloque (S : Int) (H : Nat) (hR : RetornoEn S H) :
    ∃ P, 1 ≤ P ∧ ∀ m : Int, m % 2 = 1 →
      fit S P (3 ^ H * m) = 3 ^ H * (m + Q S H) := by
  obtain ⟨h1, hd, hnr⟩ := hR
  cases H with
  | zero => omega
  | succ i =>
    obtain ⟨k1, hk⟩ := copia S (i + 1) hnr i (by omega)
    refine ⟨(i + 1) + (1 + k1), by omega, fun m hm => ?_⟩
    have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
    have e2 : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ (i + 1) * (m + Q S (i + 1)) := by
      rw [Int.mul_add]
      unfold Q
      rw [Int.mul_ediv_cancel' hd, Int.add_comm]
    rw [fit_add S (i + 1) (1 + k1), fit_add S 1 k1, e1, hk (3 * m) (by omega)]
    change fit S (i + 1) (f S (c S i + 2 ^ i * (3 * m))) = _
    rw [subida S i m (impar_en S (i + 1) hnr i (by omega) m hm), e2, bajada]

/-- **Escalera general.** Q par: crecimiento lineal para todo s con retorno. -/
theorem escalera_general (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : Q S H % 2 = 0) :
    ∃ P, 1 ≤ P ∧ ∀ (k : Nat) (m : Int), m % 2 = 1 →
      fit S (k * P) (3 ^ H * m) = 3 ^ H * (m + k * Q S H) := by
  obtain ⟨P, hP, hb⟩ := bloque S H hR
  refine ⟨P, hP, fun k => ?_⟩
  induction k with
  | zero => intro m _; simp [fit]
  | succ k ih =>
    intro m hm
    rw [Nat.succ_mul, fit_add, hb m hm, ih _ (by omega)]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    congr 1
    omega

/-- Con Q > 0, desde 3^H·m siempre se llega a 3^H·m' con m' > m. -/
theorem sube (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (m : Int) (hm : 0 < m) :
    ∃ k m', m < m' ∧ fit S k (3 ^ H * m) = 3 ^ H * m' := by
  by_cases he : m % 2 = 0
  · refine ⟨1, 3 * (m / 2), by omega, ?_⟩
    show f S (3 ^ H * m) = _
    have e1 : (3 : Int) ^ H * m = 2 * (3 ^ H * (m / 2)) := by
      rw [show (2 : Int) * (3 ^ H * (m / 2)) = 3 ^ H * (2 * (m / 2)) by ac_rfl]
      congr 1
      omega
    have e2 : (3 : Int) ^ H * (3 * (m / 2)) = 3 * (3 ^ H * (m / 2)) := by ac_rfl
    rw [e1, e2]
    unfold f
    rw [if_pos (by omega)]
    omega
  · obtain ⟨P, _, hb⟩ := bloque S H hR
    exact ⟨P, m + Q S H, by omega, hb m (by omega)⟩

theorem sube_mucho (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (m : Int) (hm : 0 < m) (B : Nat) :
    ∃ k m', (B : Int) < m' ∧ fit S k (3 ^ H * m) = 3 ^ H * m' := by
  induction B with
  | zero => exact ⟨0, m, by omega, rfl⟩
  | succ B ih =>
    obtain ⟨k, m', h1, h2⟩ := ih
    obtain ⟨j, m'', h3, h4⟩ := sube S H hR hQ m' (by omega)
    exact ⟨j + k, m'', by omega, by rw [fit_add, h2, h4]⟩

/-! ## 4. Lema genérico: una órbita no acotada tiende a infinito -/

/-- La órbita de x por F. -/
def orb (F : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => F (orb F x k)

theorem max_inicial (u : Nat → Nat) (n : Nat) : ∃ M, ∀ k, k < n → u k ≤ M := by
  induction n with
  | zero => exact ⟨0, fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + u n, fun k hk => ?_⟩
    by_cases e : k = n
    · rw [e]; omega
    · have := hM k (by omega); omega

theorem orb_igual (F : Nat → Nat) (x i j : Nat) (e : orb F x i = orb F x j) (r : Nat) :
    orb F x (i + r) = orb F x (j + r) := by
  induction r with
  | zero => exact e
  | succ r ih =>
    show F (orb F x (i + r)) = F (orb F x (j + r))
    rw [ih]

/-- Si un valor se repite, la órbita está acotada. -/
theorem acotada_si_repite (F : Nat → Nat) (x i j : Nat) (hij : i < j)
    (e : orb F x i = orb F x j) : ∃ M, ∀ k, orb F x k ≤ M := by
  obtain ⟨M, hM⟩ := max_inicial (orb F x) j
  refine ⟨M, fun k => ?_⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < j
    · exact hM k hk
    · have h1 := orb_igual F x i j e (k - j)
      rw [show j + (k - j) = k by omega] at h1
      rw [← h1]
      exact ih _ (by omega)

/-- **Lema genérico.** Órbita no acotada ⟹ tiende a infinito. -/
theorem tiende_de_no_acotada (F : Nat → Nat) (x : Nat)
    (hna : ∀ B, ∃ k, B < orb F x k) : TiendeInf (orb F x) := by
  have hinj : ∀ i j, i < j → orb F x i ≠ orb F x j := by
    intro i j hij e
    obtain ⟨M, hM⟩ := acotada_si_repite F x i j hij e
    obtain ⟨k, hk⟩ := hna M
    have := hM k
    omega
  have key : ∀ B, ∃ K, ∀ k, K ≤ k → B ≤ orb F x k := by
    intro B
    induction B with
    | zero => exact ⟨0, fun k _ => Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨K, hK⟩ := ih
      by_cases hv : ∃ k1, orb F x k1 = B
      · obtain ⟨k1, hk1⟩ := hv
        refine ⟨K + k1 + 1, fun k hk => ?_⟩
        have h1 := hK k (by omega)
        have h2 := hinj k1 k (by omega)
        omega
      · refine ⟨K, fun k hk => ?_⟩
        have h1 := hK k hk
        have h2 : orb F x k ≠ B := fun e => hv ⟨k, e⟩
        omega
  exact fun B => key (B + 1)

/-! ## 5. Traducción a g_ab y teorema final -/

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

theorem git_orb (a b n k : Nat) : git a b k n = orb (g a b) n k := by
  induction k with
  | zero => rfl
  | succ k ih => show g a b (git a b k n) = g a b (orb (g a b) n k); rw [ih]

theorem pow3_pos (H : Nat) : (1 : Int) ≤ 3 ^ H := by
  have : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  omega

theorem mul_pow3_ge (H : Nat) (m : Int) (hm : 0 ≤ m) : m ≤ 3 ^ H * m := by
  have := Int.mul_le_mul_of_nonneg_right (pow3_pos H) hm
  omega

/-- **Teorema N4.** Si s = 2a + 3b tiene retorno en H con Q > 0, toda semilla n
    con n + 2a - 1 = 3^H·m, m > 0, tiene órbita que tiende a infinito. -/
theorem escape (a b H n : Nat) (m : Int)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hn : (n : Int) + 2 * a - 1 = 3 ^ H * m) (hm : 0 < m) :
    TiendeInf (fun k => git a b k n) := by
  have hna : ∀ B, ∃ k, B < orb (g a b) n k := by
    intro B
    obtain ⟨k, m', h1, h2⟩ := sube_mucho _ H hR hQ m hm (B + 2 * a)
    refine ⟨k, ?_⟩
    have h3 := puente_iter a b n k
    rw [hn, h2] at h3
    have h4 := mul_pow3_ge H m' (by omega)
    rw [← git_orb]
    omega
  intro B
  obtain ⟨K, hK⟩ := tiende_de_no_acotada (g a b) n hna B
  exact ⟨K, fun k hk => by show B < git a b k n; rw [git_orb]; exact hK k hk⟩

/-- Hay semillas arbitrariamente grandes que escapan. -/
theorem escape_infinitas (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (N : Nat) :
    ∃ n, N < n ∧ TiendeInf (fun k => git a b k n) := by
  have hg := mul_pow3_ge H ((N : Int) + 2 * a + 1) (by omega)
  refine ⟨(3 ^ H * ((N : Int) + 2 * a + 1) - 2 * a + 1).toNat, by omega, ?_⟩
  exact escape a b H _ ((N : Int) + 2 * a + 1) hR hQ (by omega) (by omega)

/-! ## 6. Control: la definición de retorno no es vacía -/

theorem retorno_s7 : RetornoEn 6 1 ∧ Q 6 1 = 1 := by
  have h1 : p 6 1 = 2 := by simp [p, c, h]
  refine ⟨⟨by decide, by rw [h1]; decide, fun i h2 h3 => by omega⟩, by unfold Q; rw [h1]; decide⟩

theorem retorno_s252 : RetornoEn 251 3 ∧ Q 251 3 = 22 := by
  have c1 : c 251 1 = 83 := by simp [c, h, v2]
  have c2 : c 251 2 = 139 := by rw [c, c1]; simp [c, h, v2]
  have p1 : p 251 1 = 83 := by simp [p, c, h]
  have p2 : p 251 2 = 139 := by show h 251 (c 251 1) = _; rw [c1]; decide
  have p3 : p 251 3 = 176 := by show h 251 (c 251 2) = _; rw [c2]; decide
  refine ⟨⟨by decide, by rw [p3]; decide, fun i h2 h3 => ?_⟩, by unfold Q; rw [p3]; decide⟩
  have : i = 1 ∨ i = 2 := by omega
  rcases this with e | e
  · rw [e, p1]; decide
  · rw [e, p2]; decide

/-- (a, b) = (2, 1), s = 7, Q impar: toda semilla n ≡ 0 (mod 3), n ≥ 3, escapa. -/
theorem ejemplo_s7 (n : Nat) (h0 : 0 < n) (h3 : n % 3 = 0) :
    TiendeInf (fun k => git 2 1 k n) :=
  escape 2 1 1 n ((n : Int) / 3 + 1) retorno_s7.1 (by show 0 < Q 6 1; rw [retorno_s7.2]; decide)
    (by rw [Int.pow_one]; omega) (by omega)

end GAB4
