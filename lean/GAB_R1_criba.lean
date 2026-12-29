/-
  GAB · R1, fila 47 del cotejo v4 · 26 de diciembre de 2026
  R1 §6, paso 3: tras b bloques de la criba sobreviven a lo sumo M(q−1)^b clases módulo M·q^b,
  con M = 2^H y q = 3^H. Se cuentan clases residuales, no semillas.

  `Sobrevive`: la clase no toca el objetivo en los instantes 0..H·b y su valor examinado no es
     múltiplo de q en los instantes H·j, j < b.
  `clase_bien_definida`: sobrevivir depende solo de la clase módulo 2^H·3^(H·b).
  `paso_criba`: un bloque multiplica el número de clases a lo sumo por q − 1.
  `criba_clases`, `criba_clases_Mq`: la cota de la fila 47.
  `no_vacuo_criba`: no vacuidad (s = 16, H = 2).

  Las partes GAB4 a GABR7 son copia literal de GAB_R1_subclase.lean. Lo nuevo está en el
  namespace GABR8. Sin Mathlib. Lean 4.30.0-rc2.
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

namespace GAB5
open GAB4

/-! ## 1. Repetición, ciclos y dicotomía (para cualquier F : ℕ → ℕ) -/

/-- La órbita de x acaba en un ciclo. -/
def AcabaEnCiclo (F : Nat → Nat) (x : Nat) : Prop :=
  ∃ i d, 0 < d ∧ ∀ k, i ≤ k → orb F x (k + d) = orb F x k

theorem ciclo_de_repite (F : Nat → Nat) (x i j : Nat) (hij : i < j)
    (e : orb F x i = orb F x j) : AcabaEnCiclo F x := by
  refine ⟨i, j - i, by omega, fun k hk => ?_⟩
  have h1 := orb_igual F x i j e (k - i)
  rw [show i + (k - i) = k by omega, show j + (k - i) = k + (j - i) by omega] at h1
  exact h1.symm

theorem no_tiende_de_ciclo (F : Nat → Nat) (x : Nat) (hc : AcabaEnCiclo F x) :
    ¬ TiendeInf (orb F x) := by
  intro ht
  obtain ⟨i, d, hd, h1⟩ := hc
  obtain ⟨M, hM⟩ := acotada_si_repite F x i (i + d) (by omega) (h1 i (Nat.le_refl _)).symm
  obtain ⟨K, hK⟩ := ht M
  have h2 := hK K (Nat.le_refl _)
  have h3 := hM K
  omega

/-- Sin valores repetidos, la órbita tiende a infinito. -/
theorem tiende_sin_repetir (F : Nat → Nat) (x : Nat)
    (hinj : ∀ i j, i < j → orb F x i ≠ orb F x j) : TiendeInf (orb F x) := by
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

/-- **Dicotomía.** Toda órbita acaba en un ciclo o tiende a infinito. -/
theorem dicotomia (F : Nat → Nat) (x : Nat) :
    AcabaEnCiclo F x ∨ TiendeInf (orb F x) := by
  by_cases hr : ∃ i j, i < j ∧ orb F x i = orb F x j
  · obtain ⟨i, j, hij, e⟩ := hr
    exact Or.inl (ciclo_de_repite F x i j hij e)
  · exact Or.inr (tiende_sin_repetir F x (fun i j hij e => hr ⟨i, j, hij, e⟩))

/-! ## 2. Los c_i están acotados cuando no hay retorno -/

/-- Ausencia de retorno en todas las alturas. -/
def SinRetorno (S : Int) : Prop := ∀ i, 1 ≤ i → ¬ (2 : Int) ^ i ∣ p S i

theorem c_nonneg (S : Int) (hS : 0 ≤ S) (i : Nat) : 0 ≤ c S i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => rw [c]; omega
    | succ i =>
      rw [c]
      have h1 := ih i (by omega)
      have h2 : 0 ≤ h S (c S i) := by unfold h; omega
      split
      · rename_i hl
        have := ih _ hl
        omega
      · omega

/-- 3^i (2c_j + S) ≤ 5^i S para j ≤ i. -/
theorem crecimiento (S : Int) (hS : 0 ≤ S) (hn : SinRetorno S) (i : Nat) :
    ∀ j, j ≤ i → 3 ^ i * (2 * c S j + S) ≤ 5 ^ i * S := by
  induction i with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this
    have e0 : c S 0 = 0 := by rw [c]
    rw [e0]; simp
  | succ i ih =>
    have h5 : 0 ≤ (5 : Int) ^ i * S := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) hS
    have e5 : (5 : Int) ^ (i + 1) * S = 5 * (5 ^ i * S) := by rw [Int.pow_succ]; ac_rfl
    have h3 : (0 : Int) ≤ 3 ^ i := Int.le_of_lt (Int.pow_pos (by decide))
    have e3 : ∀ z : Int, (3 : Int) ^ (i + 1) * z = 3 * (3 ^ i * z) := by
      intro z; rw [Int.pow_succ]; ac_rfl
    intro j hj
    rw [e3, e5]
    by_cases hj2 : j ≤ i
    · have := ih j hj2
      omega
    · have : j = i + 1 := by omega
      subst this
      obtain ⟨l, u, hl, _, _, hc⟩ := paso_rec S i (hn (i + 1) (by omega))
      have a1 := ih i (Nat.le_refl _)
      have a2 := ih l (by omega)
      have hp : p S (i + 1) = (2 * c S i + S) / 3 := rfl
      have a3 : 3 * (2 * c S (i + 1) + S) ≤ 2 * (2 * c S i + S) + 3 * (2 * c S l + S) := by
        rw [hc, hp]; omega
      have a4 := Int.mul_le_mul_of_nonneg_left a3 h3
      have b1 : (3 : Int) ^ i * (3 * (2 * c S (i + 1) + S)) = 3 * (3 ^ i * (2 * c S (i + 1) + S)) := by
        ac_rfl
      have b2 : (3 : Int) ^ i * (2 * (2 * c S i + S) + 3 * (2 * c S l + S))
          = 2 * (3 ^ i * (2 * c S i + S)) + 3 * (3 ^ i * (2 * c S l + S)) := by
        rw [Int.mul_add]
        congr 1 <;> ac_rfl
      rw [b1, b2] at a4
      omega

/-- (6/5)^l supera cualquier N a partir de l = 4N. -/
theorem seis_cinco (N l : Nat) (hl : 4 * N ≤ l) : N * 5 ^ l ≤ 6 ^ l := by
  have h1 : ∀ n : Nat, (n + 1) * 5 ^ (4 * n) ≤ 6 ^ (4 * n) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have e5 : (5 : Nat) ^ (4 * (n + 1)) = 625 * 5 ^ (4 * n) := by
        rw [show 4 * (n + 1) = 4 + 4 * n by omega, Nat.pow_add]
      have e6 : (6 : Nat) ^ (4 * (n + 1)) = 1296 * 6 ^ (4 * n) := by
        rw [show 4 * (n + 1) = 4 + 4 * n by omega, Nat.pow_add]
      have b1 : (n + 1 + 1) * (625 * 5 ^ (4 * n)) ≤ (2 * (n + 1)) * (625 * 5 ^ (4 * n)) :=
        Nat.mul_le_mul_right _ (by omega)
      have b2 : (2 * (n + 1)) * (625 * 5 ^ (4 * n)) = 1250 * ((n + 1) * 5 ^ (4 * n)) := by
        rw [show (1250 : Nat) = 2 * 625 from rfl]; ac_rfl
      rw [e5, e6]
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h2 := h1 N
  have h3 : N * 5 ^ (4 * N) ≤ 6 ^ (4 * N) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) h2
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.mul_le_mul h3 (Nat.pow_le_pow_left (by decide) d)

/-- Para l grande, 2c_l + S ≤ 2^l. -/
theorem c_pequeno (S : Int) (hS : 0 ≤ S) (hn : SinRetorno S) (l : Nat)
    (hl : 4 * S.toNat ≤ l) : 2 * c S l + S ≤ 2 ^ l := by
  have h1 := crecimiento S hS hn l l (Nat.le_refl _)
  have h2 : (S.toNat : Int) * 5 ^ l ≤ 6 ^ l := by
    have := Int.ofNat_le.mpr (seis_cinco S.toNat l hl)
    rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at this
    exact this
  rw [Int.toNat_of_nonneg hS, Int.mul_comm] at h2
  have e6 : (6 : Int) ^ l = 3 ^ l * 2 ^ l := by
    rw [← Int.mul_pow]; rfl
  rw [e6] at h2
  exact Int.le_of_mul_le_mul_left (Int.le_trans h1 h2) (Int.pow_pos (by decide))

theorem max_c (S : Int) (n : Nat) : ∃ M : Int, 0 ≤ M ∧ ∀ k, k < n → c S k ≤ M := by
  obtain ⟨M, hM⟩ := max_inicial (fun k => (c S k).toNat) n
  refine ⟨M, by omega, fun k hk => ?_⟩
  have := hM k hk
  simp only at this
  omega

/-- **Acotación.** Sin retorno, la sucesión c_i está acotada. -/
theorem c_acotada (S : Int) (hS : 0 ≤ S) (hn : SinRetorno S) :
    ∃ C : Int, 0 ≤ C ∧ ∀ i, c S i ≤ C := by
  obtain ⟨M, hM0, hM⟩ := max_c S (4 * S.toNat)
  refine ⟨3 * M + S, by omega, fun i => ?_⟩
  induction i with
  | zero => rw [c]; omega
  | succ i ih =>
    obtain ⟨l, u, hl, hpu, ho, hc⟩ := paso_rec S i (hn (i + 1) (by omega))
    have hp : p S (i + 1) = (2 * c S i + S) / 3 := rfl
    have hc0 := c_nonneg S hS i
    have hpos : 0 ≤ p S (i + 1) := by rw [hp]; omega
    by_cases hb : l < 4 * S.toNat
    · have := hM l hb
      omega
    · have h1 := c_pequeno S hS hn l (by omega)
      have h2l : (0 : Int) < 2 ^ l := Int.pow_pos (by decide)
      have hu : 1 ≤ u := by
        apply Int.not_lt.mp
        intro hu0
        have hu1 : u ≤ -1 := by omega
        have := Int.mul_le_mul_of_nonneg_left hu1 (Int.le_of_lt h2l)
        omega
      have h2 := Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt h2l)
      rw [← hpu] at h2
      omega

/-! ## 3. Sin retorno, toda órbita baja una y otra vez a una zona fija -/

theorem c_impar' (S : Int) (hn : SinRetorno S) (i : Nat) (h1 : 1 ≤ i) : c S i % 2 = 1 :=
  c_impar S (i + 1) (fun j hj _ => hn j hj) i h1 (by omega)

/-- Desde y > 0 se llega a un impar w con y ≤ w ≤ y + C. -/
theorem a_impar (S : Int) (hS : 0 ≤ S) (hn : SinRetorno S) (C : Int) (hC : ∀ i, c S i ≤ C)
    (y : Int) (hy : 0 < y) :
    ∃ k w, fit S k y = w ∧ w % 2 = 1 ∧ y ≤ w ∧ w ≤ y + C := by
  obtain ⟨u, hu, ho⟩ := v2_int y (by omega)
  generalize v2 y.natAbs = v at hu
  obtain ⟨k, hk⟩ := copia S (v + 1) (fun j hj _ => hn j hj) v (by omega)
  refine ⟨k + v, c S v + y, ?_, ?_, ?_, ?_⟩
  · rw [fit_add, hu, bajada, hk u ho]
  · cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar' S hn (v + 1) (by omega)
      have := pow2_par v u
      omega
  · have := c_nonneg S hS v
    omega
  · have := hC v
    omega

/-- Una vuelta: de un impar w > 0 a otro impar w' > 0, con al menos un paso,
    w' ≤ (2w + S)/3 + C. -/
theorem vuelta (S : Int) (hS : 1 ≤ S) (hn : SinRetorno S) (C : Int) (hC : ∀ i, c S i ≤ C)
    (w : Int) (hw : 0 < w) (ho : w % 2 = 1) :
    ∃ k w', 1 ≤ k ∧ fit S k w = w' ∧ w' % 2 = 1 ∧ 0 < w' ∧ w' ≤ (2 * w + S) / 3 + C := by
  obtain ⟨k, w', h1, h2, h3, h4⟩ :=
    a_impar S (by omega) hn C hC ((2 * w + S) / 3) (by omega)
  refine ⟨k + 1, w', by omega, ?_, h2, by omega, h4⟩
  rw [fit_add]
  have e : fit S 1 w = (2 * w + S) / 3 := by
    show f S w = _
    unfold f
    rw [if_neg (by omega)]
  rw [e, h1]

/-- Desde un impar w > 0 se llega a un impar ≤ S + 3C. -/
theorem baja (S : Int) (hS : 1 ≤ S) (hn : SinRetorno S) (C : Int) (hC : ∀ i, c S i ≤ C)
    (N : Nat) : ∀ w : Int, w.toNat ≤ N → 0 < w → w % 2 = 1 →
    ∃ k w', fit S k w = w' ∧ w' % 2 = 1 ∧ 0 < w' ∧ w' ≤ S + 3 * C := by
  induction N with
  | zero => intro w h1 h2; omega
  | succ N ih =>
    intro w h1 h2 ho
    by_cases hb : w ≤ S + 3 * C
    · exact ⟨0, w, rfl, ho, h2, hb⟩
    · obtain ⟨k, w1, _, e1, o1, p1, b1⟩ := vuelta S hS hn C hC w h2 ho
      obtain ⟨j, w2, e2, o2, p2, b2⟩ := ih w1 (by omega) p1 o1
      exact ⟨j + k, w2, by rw [fit_add, e1, e2], o2, p2, b2⟩

/-- Y se vuelve a esa zona en tiempos tan grandes como se quiera. -/
theorem recurrente (S : Int) (hS : 1 ≤ S) (hn : SinRetorno S) (C : Int)
    (hC : ∀ i, c S i ≤ C) (y : Int) (hy : 0 < y) (K : Nat) :
    ∃ k w, K ≤ k ∧ fit S k y = w ∧ w % 2 = 1 ∧ 0 < w ∧ w ≤ S + 3 * C := by
  induction K with
  | zero =>
    obtain ⟨k, w, e1, o1, b1, _⟩ := a_impar S (by omega) hn C hC y hy
    obtain ⟨j, w2, e2, o2, p2, b2⟩ := baja S hS hn C hC w.toNat w (Nat.le_refl _) (by omega) o1
    exact ⟨j + k, w2, by omega, by rw [fit_add, e1, e2], o2, p2, b2⟩
  | succ K ih =>
    obtain ⟨k, w, hk, e1, o1, p1, b1⟩ := ih
    obtain ⟨j, w2, hj, e2, o2, p2, b2⟩ := vuelta S hS hn C hC w p1 o1
    exact ⟨j + k, w2, by omega, by rw [fit_add, e1, e2], o2, p2, by omega⟩

/-! ## 4. El caso Q = 0: S = 1 y S = 2 -/

/-- La órbita de y por f repite algún valor. -/
def Repite (S y : Int) : Prop := ∃ i j, i < j ∧ fit S i y = fit S j y

theorem repite_atras (S y : Int) (k : Nat) (hr : Repite S (fit S k y)) : Repite S y := by
  obtain ⟨i, j, hij, e⟩ := hr
  exact ⟨i + k, j + k, by omega, by rw [fit_add, fit_add, e]⟩

theorem q_cero (S : Int) (h1 : 1 ≤ S) (h2 : S ≤ 2) (N : Nat) :
    ∀ y : Int, y.toNat ≤ N → 0 < y → Repite S y := by
  induction N with
  | zero => intro y a b; omega
  | succ N ih =>
    intro y hy hpos
    by_cases he : y % 2 = 0
    · obtain ⟨u, hu, ho⟩ := v2_int y (by omega)
      generalize v2 y.natAbs = v at hu
      cases v with
      | zero => rw [Int.pow_zero, Int.one_mul] at hu; omega
      | succ v =>
        apply repite_atras S y (v + 1)
        rw [hu, bajada]
        have e3 : (3 : Int) ^ (v + 1) * u = 3 * (3 ^ v * u) := by rw [Int.pow_succ]; ac_rfl
        have hz : (3 ^ v * u) % 2 = 1 := by
          have h3 : ∀ n : Nat, (3 : Int) ^ n % 2 = 1 := by
            intro n
            induction n with
            | zero => decide
            | succ n ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide
          rw [Int.mul_emod, h3, ho]; decide
        rw [e3]
        generalize (3 : Int) ^ v * u = z at hz
        refine ⟨0, 2, by omega, ?_⟩
        show 3 * z = f S (f S (3 * z))
        have a1 : f S (3 * z) = 2 * z := by unfold f; rw [if_neg (by omega)]; omega
        have a2 : f S (2 * z) = 3 * z := by unfold f; rw [if_pos (by omega)]; omega
        rw [a1, a2]
    · have ef : f S y = (2 * y + S) / 3 := by unfold f; rw [if_neg he]
      by_cases hy1 : y = 1
      · refine ⟨0, 1, by omega, ?_⟩
        show y = f S y
        rw [ef]; omega
      · apply repite_atras S y 1
        show Repite S (f S y)
        rw [ef]
        exact ih _ (by omega) (by omega)

/-! ## 5. Vuelta a g_ab -/

/-- Si no hay retorno con Q > 0 y S ≥ 1: o no hay retorno, o S ≤ 2. -/
theorem casos (S : Int) (_hS : 1 ≤ S) (hno : ¬ ∃ H, RetornoEn S H ∧ 0 < Q S H) :
    SinRetorno S ∨ S ≤ 2 := by
  by_cases hS2 : S ≤ 2
  · exact Or.inr hS2
  · refine Or.inl (fun i => ?_)
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro h1 hd
      apply hno
      refine ⟨i, ⟨h1, hd, fun j hj hji => ih j hji hj⟩, ?_⟩
      have hc := c_nonneg S (by omega) (i - 1)
      have hp : 0 < p S i := by unfold p h; omega
      have e := Int.mul_ediv_cancel' hd
      have h2 : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
      apply Int.lt_of_not_ge
      intro hq
      have := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt h2)
      unfold Q at this
      omega

/-- Semillas con y > 0. -/
theorem ciclo_pos (a b n : Nat) (hab : 1 ≤ 2 * (a : Int) + 3 * b - 1)
    (hno : ¬ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H)
    (hy : 0 < (n : Int) + 2 * a - 1) : AcabaEnCiclo (g a b) n := by
  rcases casos _ hab hno with hn | h2
  · rcases dicotomia (g a b) n with hc | ht
    · exact hc
    · exfalso
      obtain ⟨C, hC0, hC⟩ := c_acotada _ (by omega) hn
      obtain ⟨K, hK⟩ := ht (2 * a + 3 * b - 1 + 3 * C + 1 : Int).toNat
      obtain ⟨k, w, hk, e, _, _, hw⟩ := recurrente _ hab hn C hC _ hy K
      have h1 := hK k hk
      rw [← git_orb] at h1
      have h3 := puente_iter a b n k
      omega
  · obtain ⟨i, j, hij, e⟩ := q_cero _ hab h2 _ _ (Nat.le_refl _) hy
    rw [puente_iter, puente_iter] at e
    refine ciclo_de_repite (g a b) n i j hij ?_
    rw [← git_orb, ← git_orb]
    omega

theorem orb_suc (F : Nat → Nat) (x k : Nat) : orb F x (k + 1) = orb F (F x) k := by
  induction k with
  | zero => rfl
  | succ k ih => show F (orb F x (k + 1)) = F (orb F (F x) k); rw [ih]

theorem ciclo_atras (F : Nat → Nat) (x : Nat) (hc : AcabaEnCiclo F (F x)) :
    AcabaEnCiclo F x := by
  obtain ⟨i, d, hd, h1⟩ := hc
  refine ⟨i + 1, d, hd, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 + d = (j + d) + 1 by omega, orb_suc, orb_suc]
  exact h1 j (by omega)

/-- **Todo acaba en ciclos** si no hay retorno con Q > 0. Para toda semilla n ≥ 0. -/
theorem todo_ciclos (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0))
    (hno : ¬ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H)
    (n : Nat) : AcabaEnCiclo (g a b) n := by
  have hab : 1 ≤ 2 * (a : Int) + 3 * b - 1 := by omega
  -- semillas positivas: y > 0, o bien n = 1 y a = 0 (y = 0, punto fijo)
  have hpos : ∀ n : Nat, 0 < n → AcabaEnCiclo (g a b) n := by
    intro n hn
    by_cases hy : 0 < (n : Int) + 2 * a - 1
    · exact ciclo_pos a b n hab hno hy
    · have hn1 : n = 1 := by omega
      have ha : a = 0 := by omega
      subst hn1; subst ha
      refine ciclo_de_repite _ 1 0 1 (by omega) ?_
      show 1 = g 0 b 1
      unfold g; simp
  by_cases hn : 0 < n
  · exact hpos n hn
  · have : n = 0 := by omega
    subst this
    by_cases hb : b = 0
    · subst hb
      refine ciclo_de_repite _ 0 0 1 (by omega) ?_
      show 0 = g a 0 0
      unfold g; simp
    · apply ciclo_atras
      apply hpos
      unfold g; simp; omega

/-- **Teorema N5 (clasificación del escape).** Para (a, b) ≠ (0, 0), alguna órbita
    de g_ab tiende a infinito si y solo si s = 2a + 3b tiene retorno con Q > 0. -/
theorem clasificacion (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    (∃ n, TiendeInf (fun k => git a b k n)) ↔
      ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H := by
  constructor
  · rintro ⟨n, hn⟩
    apply Classical.byContradiction
    intro hno
    refine no_tiende_de_ciclo _ n (todo_ciclos a b h0 hno n) (fun B => ?_)
    obtain ⟨K, hK⟩ := hn B
    exact ⟨K, fun k hk => by rw [← git_orb]; exact hK k hk⟩
  · rintro ⟨H, hR, hQ⟩
    obtain ⟨n, _, hn⟩ := escape_infinitas a b H hR hQ 0
    exact ⟨n, hn⟩

/-- **Finitud de ciclos.** Sin retorno hay una cota M, que solo depende de (a, b),
    tal que toda órbita pasa por algún valor ≤ M. Por tanto cada ciclo contiene
    un número ≤ M, y hay a lo sumo M + 1 ciclos. -/
theorem ciclos_finitos (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0))
    (hn : SinRetorno (2 * a + 3 * b - 1)) :
    ∃ M, ∀ n, ∃ k, git a b k n ≤ M := by
  obtain ⟨C, hC0, hC⟩ := c_acotada _ (by omega) hn
  refine ⟨(2 * a + 3 * b - 1 + 3 * C + 1 : Int).toNat, fun n => ?_⟩
  by_cases hy : 0 < (n : Int) + 2 * a - 1
  · obtain ⟨k, w, _, e, _, _, hw⟩ := recurrente _ (by omega) hn C hC _ hy 0
    have h3 := puente_iter a b n k
    exact ⟨k, by omega⟩
  · exact ⟨0, by show n ≤ _; omega⟩

/-- Q = 0 solo ocurre en s = 2 y s = 3, y ahí toda órbita acaba en un ciclo. -/
theorem s2_s3 (a b n : Nat) (hs : 2 * a + 3 * b = 2 ∨ 2 * a + 3 * b = 3) :
    AcabaEnCiclo (g a b) n := by
  apply todo_ciclos a b (by omega)
  rintro ⟨H, ⟨h1, _, hm⟩, hq⟩
  have p1 : p (2 * a + 3 * b - 1) 1 = 0 := by
    show h _ (c _ 0) = 0
    rw [c]; unfold h; omega
  by_cases hH : H = 1
  · subst hH
    unfold Q at hq
    rw [p1] at hq
    exact absurd hq (by decide)
  · exact hm 1 (by omega) (by omega) (by rw [p1]; exact Int.dvd_zero _)

end GAB5

namespace GAB6
open GAB4 GAB5

/-! ## 1. Contar -/

/-- Suma de u 0, …, u (n-1). -/
def suma (u : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => suma u n + u n

open Classical in
/-- Cuántos k < n cumplen P. -/
noncomputable def cuenta (P : Nat → Prop) (n : Nat) : Nat :=
  suma (fun k => if P k then 1 else 0) n

/-- P tiene densidad natural cero: para todo m, #{k < X : P k} ≤ X/m si X es grande. -/
def DensidadCero (P : Nat → Prop) : Prop :=
  ∀ m, ∃ X0, ∀ X, X0 ≤ X → m * cuenta P X ≤ X

/-- P tiene densidad natural uno: su complementario tiene densidad cero. -/
def DensidadUno (P : Nat → Prop) : Prop := DensidadCero (fun k => ¬ P k)

theorem suma_add (u : Nat → Nat) (a b : Nat) :
    suma u (a + b) = suma u a + suma (fun k => u (a + k)) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show suma u (a + b) + u (a + b) = suma u a + (suma (fun k => u (a + k)) b + u (a + b))
    rw [ih]; omega

theorem suma_mas (u v : Nat → Nat) (n : Nat) :
    suma (fun k => u k + v k) n = suma u n + suma v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show suma _ n + (u n + v n) = suma u n + u n + (suma v n + v n)
    rw [ih]; omega

theorem suma_le (u v : Nat → Nat) (n : Nat) (hle : ∀ k, k < n → u k ≤ v k) :
    suma u n ≤ suma v n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h1 := ih (fun k hk => hle k (by omega))
    have h2 := hle n (by omega)
    show suma u n + u n ≤ suma v n + v n
    omega

/-- Si todos los términos son ≤ c y uno es 0, la suma es ≤ (n-1)c. -/
theorem suma_con_cero (u : Nat → Nat) (c n : Nat) (hle : ∀ k, k < n → u k ≤ c) :
    suma u n ≤ n * c ∧ ((∃ k, k < n ∧ u k = 0) → suma u n + c ≤ n * c) := by
  induction n with
  | zero => exact ⟨by simp [suma], fun ⟨k, hk, _⟩ => by omega⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hle k (by omega))
    have h3 := hle n (by omega)
    have e : (n + 1) * c = n * c + c := Nat.succ_mul n c
    have es : suma u (n + 1) = suma u n + u n := rfl
    refine ⟨by omega, ?_⟩
    rintro ⟨k, hk, h0⟩
    by_cases hkn : k = n
    · subst hkn; omega
    · have := h2 ⟨k, by omega, h0⟩
      omega

/-- Reparto por restos módulo D. -/
theorem suma_restos (u : Nat → Nat) (D n : Nat) :
    suma u (D * n) = suma (fun v => suma (fun t => u (v + D * t)) n) D := by
  induction n with
  | zero =>
    have : ∀ d, suma (fun _ => 0) d = 0 := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih => show suma _ d + 0 = 0; rw [ih]
    exact (this D).symm
  | succ n ih =>
    rw [Nat.mul_succ, suma_add, ih, ← suma_mas]
    congr 1
    funext v
    show _ + u (D * n + v) = suma (fun t => u (v + D * t)) n + u (v + D * n)
    rw [Nat.add_comm (D * n) v]

theorem cuenta_restos (P : Nat → Prop) (D n : Nat) :
    cuenta P (D * n) = suma (fun v => cuenta (fun t => P (v + D * t)) n) D := suma_restos _ D n

theorem cuenta_add (P : Nat → Prop) (a b : Nat) :
    cuenta P (a + b) = cuenta P a + cuenta (fun k => P (a + k)) b := suma_add _ a b

theorem cuenta_mono (P R : Nat → Prop) (n : Nat) (hPR : ∀ k, P k → R k) :
    cuenta P n ≤ cuenta R n := by
  apply suma_le
  intro k _
  by_cases hp : P k
  · simp [hp, hPR k hp]
  · simp [hp]

theorem cuenta_le (P : Nat → Prop) (n : Nat) : cuenta P n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold cuenta at ih ⊢
    show suma _ n + _ ≤ n + 1
    by_cases hp : P n
    · simp only [hp, if_true]; omega
    · simp only [hp, if_false]; omega

theorem cuenta_nula (P : Nat → Prop) (n : Nat) (hP : ∀ k, ¬ P k) : cuenta P n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cuenta at ih ⊢
    show suma _ n + _ = 0
    rw [ih]; simp [hP n]

/-! ## 2. Familias y = r + 2^j·3^i·t que se mueven juntas -/

/-- La órbita de y por f no está acotada por arriba. -/
def Esc (S y : Int) : Prop := ∀ B : Nat, ∃ k, (B : Int) < fit S k y

theorem esc_atras (S y : Int) (k : Nat) (he : Esc S (fit S k y)) : Esc S y := by
  intro B
  obtain ⟨j, hj⟩ := he B
  exact ⟨j + k, by rw [fit_add]; exact hj⟩

theorem fam_par (S r t : Int) (i j : Nat) (hr : r % 2 = 0) :
    f S (r + 2 ^ (j + 1) * 3 ^ i * t) = 3 * r / 2 + 2 ^ j * 3 ^ (i + 1) * t := by
  have e1 : (2 : Int) ^ (j + 1) * 3 ^ i * t = 2 * (2 ^ j * 3 ^ i * t) := by
    rw [Int.pow_succ]; ac_rfl
  have e2 : (2 : Int) ^ j * 3 ^ (i + 1) * t = 3 * (2 ^ j * 3 ^ i * t) := by
    rw [Int.pow_succ]; ac_rfl
  rw [e1, e2]
  unfold f
  rw [if_pos (by omega)]
  omega

theorem fam_impar (S r t : Int) (i j : Nat) (hr : r % 2 = 1) :
    f S (r + 2 ^ (j + 1) * 3 ^ (i + 1) * t) = (2 * r + S) / 3 + 2 ^ (j + 2) * 3 ^ i * t := by
  have e1 : (2 : Int) ^ (j + 1) * 3 ^ (i + 1) * t = 2 * (3 * (2 ^ j * 3 ^ i * t)) := by
    rw [Int.pow_succ, Int.pow_succ]; ac_rfl
  have e2 : (2 : Int) ^ (j + 2) * 3 ^ i * t = 2 * (2 * (2 ^ j * 3 ^ i * t)) := by
    rw [Int.pow_succ, Int.pow_succ]; ac_rfl
  rw [e1, e2]
  unfold f
  rw [if_neg (by omega)]
  omega

/-- La familia llega, sin separarse, a una en la que i = 0 o j = 0. -/
def LlegaBorde (S r : Int) (i j : Nat) : Prop :=
  ∃ k r' i' j', 0 < r' ∧ (i' = 0 ∨ j' = 0) ∧
    ∀ t : Int, fit S k (r + 2 ^ j * 3 ^ i * t) = r' + 2 ^ j' * 3 ^ i' * t

/-- Si nunca llega al borde, sigue unida para siempre y el potencial
    2·r'·3^j'·2^i' - j' crece al menos 1 en cada paso. -/
theorem paseo (S r : Int) (hS : 3 ≤ S) (hr : 0 < r) (i j : Nat)
    (hno : ¬ LlegaBorde S r i j) (n : Nat) :
    ∃ r' i' j', 0 < r' ∧ i' + j' = i + j ∧
      (∀ t : Int, fit S n (r + 2 ^ j * 3 ^ i * t) = r' + 2 ^ j' * 3 ^ i' * t) ∧
      (n : Int) + j' ≤ 2 * (r' * (3 ^ j' * 2 ^ i')) + j := by
  induction n with
  | zero =>
    refine ⟨r, i, j, hr, rfl, fun t => rfl, ?_⟩
    have : 0 ≤ r * ((3 : Int) ^ j * 2 ^ i) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
        (Int.le_of_lt (Int.pow_pos (by decide))))
    omega
  | succ n ih =>
    obtain ⟨r', i', j', h0, hs, hf, hpot⟩ := ih
    cases i' with
    | zero => exact absurd ⟨n, r', 0, j', h0, Or.inl rfl, hf⟩ hno
    | succ x =>
      cases j' with
      | zero => exact absurd ⟨n, r', x + 1, 0, h0, Or.inr rfl, hf⟩ hno
      | succ z =>
        have hX : (0 : Int) < 3 ^ z * 2 ^ x :=
          Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
        by_cases he : r' % 2 = 0
        · refine ⟨3 * r' / 2, x + 2, z, by omega, by omega, fun t => ?_, ?_⟩
          · show f S (fit S n _) = _
            rw [hf, fam_par S r' t (x + 1) z he]
          · obtain ⟨q, hq⟩ : ∃ q, r' = 2 * q := ⟨r' / 2, by omega⟩
            have e0 : 3 * r' / 2 = 3 * q := by omega
            have e1 : r' * ((3 : Int) ^ (z + 1) * 2 ^ (x + 1)) = 2 * (6 * (q * (3 ^ z * 2 ^ x))) := by
              rw [hq, Int.pow_succ, Int.pow_succ, show (6 : Int) = 3 * 2 from rfl]; ac_rfl
            have e2 : 3 * r' / 2 * ((3 : Int) ^ z * 2 ^ (x + 2)) = 2 * (6 * (q * (3 ^ z * 2 ^ x))) := by
              rw [e0, Int.pow_succ, Int.pow_succ, show (6 : Int) = 3 * 2 from rfl]; ac_rfl
            rw [e1] at hpot
            rw [e2]
            omega
        · refine ⟨(2 * r' + S) / 3, x, z + 2, by omega, by omega, fun t => ?_, ?_⟩
          · show f S (fit S n _) = _
            rw [hf, fam_impar S r' t x z (by omega)]
          · have e1 : r' * ((3 : Int) ^ (z + 1) * 2 ^ (x + 1)) = (6 * r') * (3 ^ z * 2 ^ x) := by
              rw [Int.pow_succ, Int.pow_succ, show (6 : Int) = 3 * 2 from rfl]; ac_rfl
            have e2 : (2 * r' + S) / 3 * ((3 : Int) ^ (z + 2) * 2 ^ x)
                = (9 * ((2 * r' + S) / 3)) * (3 ^ z * 2 ^ x) := by
              rw [Int.pow_succ, Int.pow_succ, show (9 : Int) = 3 * 3 from rfl]; ac_rfl
            have h9 : 6 * r' + 1 ≤ 9 * ((2 * r' + S) / 3) := by omega
            have h10 := Int.mul_le_mul_of_nonneg_right h9 (Int.le_of_lt hX)
            rw [Int.add_mul, Int.one_mul] at h10
            rw [e1] at hpot
            rw [e2]
            omega

theorem pot_cota (i j : Nat) : (3 : Int) ^ j * 2 ^ i ≤ 6 ^ (i + j) := by
  have h1 : 3 ^ j * 2 ^ i ≤ 6 ^ j * 6 ^ i :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j) (Nat.pow_le_pow_left (by decide) i)
  rw [← Nat.pow_add, Nat.add_comm j i] at h1
  have := Int.ofNat_le.mpr h1
  rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow] at this
  exact this

/-- Si nunca llega al borde, toda la familia escapa. -/
theorem esc_sin_borde (S r : Int) (hS : 3 ≤ S) (hr : 0 < r) (i j : Nat)
    (hno : ¬ LlegaBorde S r i j) (t : Int) (ht : 0 ≤ t) :
    Esc S (r + 2 ^ j * 3 ^ i * t) := by
  intro B
  refine ⟨2 * (B * 6 ^ (i + j)) + j + 1, ?_⟩
  obtain ⟨r', i', j', h0, hs, hf, hpot⟩ :=
    paseo S r hS hr i j hno (2 * (B * 6 ^ (i + j)) + j + 1)
  rw [hf]
  have hM : (0 : Int) ≤ 2 ^ j' * 3 ^ i' * t :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
      (Int.le_of_lt (Int.pow_pos (by decide)))) ht
  have hB : (B : Int) < r' := by
    apply Int.not_le.mp
    intro hle
    have h1 := Int.mul_le_mul_of_nonneg_left (pot_cota i' j') (Int.le_of_lt h0)
    have h6 : (0 : Int) ≤ 6 ^ (i + j) := Int.le_of_lt (Int.pow_pos (by decide))
    have h2 := Int.mul_le_mul_of_nonneg_right hle h6
    rw [hs] at h1
    have ec : ((2 * (B * 6 ^ (i + j)) + j + 1 : Nat) : Int)
        = 2 * ((B : Int) * 6 ^ (i + j)) + j + 1 := by
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      rfl
    rw [ec] at hpot
    omega
  omega

/-! ## 3. En cada familia escapa al menos una subclase módulo 6^H -/

theorem resto_nulo (q : Nat) (A : Int)
    (hA : ∀ w : Int, ∃ v : Nat, v < q ∧ (q : Int) ∣ w + A * v) (r : Int) (H : Nat) :
    ∃ u : Nat, u < q ^ H ∧ (q : Int) ^ H ∣ r + A * u := by
  induction H with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ H ih =>
    obtain ⟨u, hu, w, hw⟩ := ih
    obtain ⟨v, hv, z, hz⟩ := hA w
    refine ⟨u + q ^ H * v, ?_, z, ?_⟩
    · have h1 : q ^ H * (v + 1) ≤ q ^ H * q := Nat.mul_le_mul_left _ hv
      rw [Nat.mul_succ] at h1
      rw [Nat.pow_succ]
      omega
    · rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.mul_add, ← Int.add_assoc, hw,
        show A * ((q : Int) ^ H * v) = q ^ H * (A * v) by ac_rfl, ← Int.mul_add, hz,
        Int.pow_succ]
      ac_rfl

theorem pow2_mod3 (j : Nat) : (2 : Int) ^ j % 3 = 1 ∨ (2 : Int) ^ j % 3 = 2 := by
  induction j with
  | zero => exact Or.inl (by decide)
  | succ j ih => rw [Int.pow_succ]; omega

theorem pow3_mod2 (i : Nat) : (3 : Int) ^ i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Int.pow_succ]; omega

theorem resto3 (j : Nat) (w : Int) : ∃ v : Nat, v < 3 ∧ ((3 : Nat) : Int) ∣ w + 2 ^ j * v := by
  have h1 := pow2_mod3 j
  generalize (2 : Int) ^ j = A at h1
  by_cases c0 : w % 3 = 0
  · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
  · by_cases c1 : (w + A) % 3 = 0
    · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
    · exact ⟨2, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩

theorem resto2 (i : Nat) (w : Int) : ∃ v : Nat, v < 2 ∧ ((2 : Nat) : Int) ∣ w + 3 ^ i * v := by
  have h1 := pow3_mod2 i
  generalize (3 : Int) ^ i = A at h1
  by_cases c0 : w % 2 = 0
  · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
  · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩

theorem pos_factor (A m : Int) (hA : 0 < A) (hm : 0 < A * m) : 0 < m := by
  apply Int.not_le.mp
  intro hle
  have := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hA)
  omega

/-- Un múltiplo positivo de 3^H escapa (N4). -/
theorem esc_multiplo (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (y : Int) (hy : 0 < y) (hd : (3 : Int) ^ H ∣ y) : Esc S y := by
  obtain ⟨m, rfl⟩ := hd
  have h3 : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  have hm : 0 < m := pos_factor _ m h3 hy
  intro B
  obtain ⟨k, m', h1, h2⟩ := sube_mucho S H hR hQ m hm B
  refine ⟨k, ?_⟩
  have := mul_pow3_ge H m' (by omega)
  omega

/-- Y un múltiplo positivo de 2^H también, tras H pasos pares. -/
theorem esc_multiplo2 (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (y : Int) (hy : 0 < y) (hd : (2 : Int) ^ H ∣ y) : Esc S y := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := pos_factor _ m (Int.pow_pos (by decide)) hy
  apply esc_atras S _ H
  rw [bajada]
  exact esc_multiplo S H hR hQ _ (Int.mul_pos (Int.pow_pos (by decide)) hm)
    (Int.dvd_mul_right _ _)

/-- Q > 0 obliga a S ≥ 3. -/
theorem S_ge_3 (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) : 3 ≤ S := by
  apply Int.not_lt.mp
  intro hS
  have hc : ∀ i, c S i ≤ 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      cases i with
      | zero => rw [c]; omega
      | succ i =>
        rw [c]
        have h1 := ih i (by omega)
        have h2 : h S (c S i) ≤ 0 := by unfold h; omega
        split
        · rename_i hl
          have := ih _ hl
          omega
        · omega
  have h1 := hc (H - 1)
  have hp : p S H ≤ 0 := by unfold p h; omega
  have e := Int.mul_ediv_cancel' hR.2.1
  have h2 : (0 : Int) < 2 ^ H := Int.pow_pos (by decide)
  have := Int.mul_pos h2 hQ
  unfold Q at this
  omega

/-- **Paso de criba.** En toda familia r + 2^j 3^i t hay un resto u < 6^H tal que
    todos los t ≡ u (mod 6^H) escapan. -/
theorem clase_que_escapa (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (r : Int) (hr : 0 < r) (i j : Nat) :
    ∃ u : Nat, u < 6 ^ H ∧ ∀ t : Nat, Esc S (r + 2 ^ j * 3 ^ i * ((u + 6 ^ H * t : Nat) : Int)) := by
  have e6 : (6 : Int) ^ H = 3 ^ H * 2 ^ H := by rw [← Int.mul_pow]; rfl
  by_cases hb : LlegaBorde S r i j
  · obtain ⟨k, r', i', j', h0, hor, hf⟩ := hb
    have hpos : ∀ x : Nat, 0 < r' + 2 ^ j' * 3 ^ i' * (x : Int) := by
      intro x
      have : (0 : Int) ≤ 2 ^ j' * 3 ^ i' * (x : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
          (Int.le_of_lt (Int.pow_pos (by decide)))) (by omega)
      omega
    rcases hor with e | e
    · subst e
      obtain ⟨u, hu, hd⟩ := resto_nulo 3 (2 ^ j') (resto3 j') r' H
      refine ⟨u, Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_left (by decide) H), fun t => ?_⟩
      apply esc_atras S _ k
      rw [hf]
      refine esc_multiplo S H hR hQ _ (hpos _) ?_
      have e : r' + 2 ^ j' * 3 ^ 0 * ((u + 6 ^ H * t : Nat) : Int)
          = (r' + 2 ^ j' * u) + 3 ^ H * (2 ^ H * (2 ^ j' * t)) := by
        rw [Int.pow_zero, Int.mul_one, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          Int.mul_add, ← Int.add_assoc]
        congr 1
        show (2 : Int) ^ j' * (6 ^ H * t) = _
        rw [e6]; ac_rfl
      rw [e]
      exact Int.dvd_add hd (Int.dvd_mul_right _ _)
    · subst e
      obtain ⟨u, hu, hd⟩ := resto_nulo 2 (3 ^ i') (resto2 i') r' H
      refine ⟨u, Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_left (by decide) H), fun t => ?_⟩
      apply esc_atras S _ k
      rw [hf]
      refine esc_multiplo2 S H hR hQ _ (hpos _) ?_
      have e : r' + 2 ^ 0 * 3 ^ i' * ((u + 6 ^ H * t : Nat) : Int)
          = (r' + 3 ^ i' * u) + 2 ^ H * (3 ^ H * (3 ^ i' * t)) := by
        rw [Int.pow_zero, Int.one_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
          Int.mul_add, ← Int.add_assoc]
        congr 1
        show (3 : Int) ^ i' * (6 ^ H * t) = _
        rw [e6]; ac_rfl
      rw [e]
      exact Int.dvd_add hd (Int.dvd_mul_right _ _)
  · exact ⟨0, Nat.pow_pos (by decide), fun t =>
      esc_sin_borde S r (S_ge_3 S H hR hQ) hr i j hb _ (by omega)⟩

/-! ## 4. La criba -/

/-- Entre 6^(HK) términos seguidos de r + 6^i t, a lo sumo (6^H - 1)^K no escapan. -/
theorem criba (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (K : Nat) :
    ∀ (r : Int) (i : Nat), 0 < r →
      cuenta (fun t => ¬ Esc S (r + 6 ^ i * (t : Int))) ((6 ^ H) ^ K) ≤ (6 ^ H - 1) ^ K := by
  induction K with
  | zero => intro r i _; exact cuenta_le _ _
  | succ K ih =>
    intro r i hr
    have hD : 0 < 6 ^ H := Nat.pow_pos (by decide)
    have e6 : ∀ x : Nat, (6 : Int) ^ x = 2 ^ x * 3 ^ x := by
      intro x; rw [← Int.mul_pow]; rfl
    obtain ⟨u, hu, hesc⟩ := clase_que_escapa S H hR hQ r hr i i
    rw [Nat.pow_succ, Nat.mul_comm ((6 ^ H) ^ K)]
    rw [cuenta_restos]
    have h1 := (suma_con_cero
      (fun v => cuenta (fun t => ¬ Esc S (r + 6 ^ i * ((v + 6 ^ H * t : Nat) : Int)))
        ((6 ^ H) ^ K)) ((6 ^ H - 1) ^ K) (6 ^ H) (fun v _ => ?_)).2 ⟨u, hu, ?_⟩
    · have e : 6 ^ H * (6 ^ H - 1) ^ K = (6 ^ H - 1) ^ (K + 1) + (6 ^ H - 1) ^ K := by
        obtain ⟨d, hd⟩ : ∃ d, 6 ^ H = d + 1 := ⟨6 ^ H - 1, by omega⟩
        rw [hd, Nat.add_sub_cancel, Nat.succ_mul, Nat.pow_succ, Nat.mul_comm d]
      rw [e] at h1
      exact Nat.le_of_add_le_add_right h1
    · have h2 := ih (r + 6 ^ i * (v : Int)) (i + H) (by
        have : (0 : Int) ≤ 6 ^ i * (v : Int) :=
          Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (by omega)
        omega)
      have e : ∀ t : Nat, r + 6 ^ i * ((v + 6 ^ H * t : Nat) : Int)
          = r + 6 ^ i * (v : Int) + 6 ^ (i + H) * (t : Int) := by
        intro t
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.mul_add, Int.pow_add,
          ← Int.add_assoc, ← Int.mul_assoc]
        rfl
      refine Nat.le_trans (cuenta_mono _ _ _ (fun t ht => ?_)) h2
      rw [e t] at ht
      exact ht
    · refine cuenta_nula (fun t => ¬ Esc S (r + 6 ^ i * ((u + 6 ^ H * t : Nat) : Int))) _ ?_
      intro t hn
      apply hn
      rw [e6]
      exact hesc t

/-- Las semillas y = x + 1 que no escapan, contadas hasta cualquier X. -/
theorem criba_X (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (K q : Nat) :
    cuenta (fun x => ¬ Esc S ((x : Int) + 1)) ((6 ^ H) ^ K * q) ≤ q * (6 ^ H - 1) ^ K := by
  induction q with
  | zero => exact Nat.le_of_eq (by rw [Nat.mul_zero, Nat.zero_mul]; rfl)
  | succ q ih =>
    rw [Nat.mul_succ, cuenta_add, Nat.succ_mul]
    apply Nat.add_le_add ih
    have h1 := criba S H hR hQ K (((6 ^ H) ^ K * q : Nat) + 1 : Int) 0 (by omega)
    refine Nat.le_trans (cuenta_mono _ _ _ (fun t ht => ?_)) h1
    intro he
    apply ht
    have e : (((6 ^ H) ^ K * q : Nat) + 1 : Int) + 6 ^ 0 * (t : Int)
        = (((6 ^ H) ^ K * q + t : Nat) : Int) + 1 := by
      rw [Int.pow_zero]; omega
    rw [e] at he
    exact he

/-- (1 + 1/d)^K supera cualquier constante. -/
theorem bernoulli (d K : Nat) : (d + K) * d ^ K ≤ d * (d + 1) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := Nat.mul_le_mul_right (d + 1) ih
    have e1 : d * (d + 1) ^ K * (d + 1) = d * (d + 1) ^ (K + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have e2 : (d + K) * d ^ K * (d + 1) = (d + K) * d ^ (K + 1) + (d + K) * d ^ K := by
      rw [Nat.mul_succ, Nat.pow_succ, Nat.mul_assoc]
    have e3 : (d + (K + 1)) * d ^ (K + 1) = (d + K) * d ^ (K + 1) + d * d ^ K := by
      rw [← Nat.add_assoc, Nat.succ_mul, Nat.pow_succ, Nat.mul_comm d]
    have h2 : d * d ^ K ≤ (d + K) * d ^ K := Nat.mul_le_mul_right _ (by omega)
    omega

theorem densidad_y (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) :
    DensidadCero (fun x => ¬ Esc S ((x : Int) + 1)) := by
  intro m
  obtain ⟨d, hd⟩ : ∃ d, 6 ^ H = d + 1 :=
    ⟨6 ^ H - 1, by have : 0 < 6 ^ H := Nat.pow_pos (by decide)
                   omega⟩
  have hd0 : 0 < d := by
    have h1 : 6 ^ 1 ≤ 6 ^ H := Nat.pow_le_pow_right (by decide) hR.1
    omega
  -- K con (1 + 2m) d^K ≤ (d+1)^K
  have hK : (1 + 2 * m) * d ^ (d * (2 * m)) ≤ (d + 1) ^ (d * (2 * m)) := by
    have h1 := bernoulli d (d * (2 * m))
    have e : (d + d * (2 * m)) * d ^ (d * (2 * m)) = d * ((1 + 2 * m) * d ^ (d * (2 * m))) := by
      have e2 : d + d * (2 * m) = d * (1 + 2 * m) := by rw [Nat.mul_add, Nat.mul_one]
      rw [e2, Nat.mul_assoc]
    rw [e] at h1
    exact Nat.le_of_mul_le_mul_left h1 hd0
  generalize d * (2 * m) = K at hK
  refine ⟨(d + 1) ^ K, fun X hX => ?_⟩
  have hN : 0 < (d + 1) ^ K := Nat.pow_pos (by omega)
  have h2 := criba_X S H hR hQ K (X / (d + 1) ^ K + 1)
  rw [hd, Nat.add_sub_cancel] at h2
  generalize (d + 1) ^ K = N at *
  generalize d ^ K = z at *
  have h3 : X ≤ N * (X / N + 1) := by
    have := Nat.div_add_mod X N
    have := Nat.mod_lt X hN
    rw [Nat.mul_succ]; omega
  have h4 : cuenta (fun x => ¬ Esc S ((x : Int) + 1)) X
      ≤ cuenta (fun x => ¬ Esc S ((x : Int) + 1)) (N * (X / N + 1)) := by
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h3
    rw [hw, cuenta_add]; omega
  have h5 : 1 ≤ X / N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
  have h6 : cuenta (fun x => ¬ Esc S ((x : Int) + 1)) X ≤ (2 * (X / N)) * z :=
    Nat.le_trans h4 (Nat.le_trans h2 (Nat.mul_le_mul_right _ (by omega)))
  have h7 : 2 * m * z ≤ N := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hK
  calc m * cuenta (fun x => ¬ Esc S ((x : Int) + 1)) X
      ≤ m * ((2 * (X / N)) * z) := Nat.mul_le_mul_left _ h6
    _ = (X / N) * (2 * m * z) := by ac_rfl
    _ ≤ (X / N) * N := Nat.mul_le_mul_left _ h7
    _ ≤ X := Nat.div_mul_le_self X N

/-! ## 5. Teoremas finales sobre g_ab -/

theorem tiende_de_esc (a b n : Nat) (he : Esc (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1)) :
    TiendeInf (fun k => git a b k n) := by
  have h1 := tiende_de_no_acotada (g a b) n (fun B => by
    obtain ⟨k, hk⟩ := he (B + 2 * a)
    refine ⟨k, ?_⟩
    rw [puente_iter] at hk
    rw [← git_orb]
    omega)
  intro B
  obtain ⟨K, hK⟩ := h1 B
  exact ⟨K, fun k hk => by show B < git a b k n; rw [git_orb]; exact hK k hk⟩

/-- **Teorema N6 (escape de densidad uno).** Si s = 2a + 3b tiene retorno con Q > 0,
    casi todo n (densidad natural uno) tiene órbita que tiende a infinito. -/
theorem escape_densidad_uno (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    DensidadUno (fun n => TiendeInf (fun k => git a b k n)) := by
  intro m
  obtain ⟨X0, hX0⟩ := densidad_y _ H hR hQ (2 * m)
  refine ⟨X0 + 4 * m + 2 * a, fun X hX => ?_⟩
  have h1 := hX0 (2 * a + X) (by omega)
  rw [cuenta_add] at h1
  have h2 : cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X
      ≤ 2 + cuenta (fun x => ¬ Esc (2 * a + 3 * b - 1) (((2 * a + x : Nat) : Int) + 1)) X := by
    have h3 : cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X
        ≤ cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) (2 + X) := by
      rw [Nat.add_comm, cuenta_add]; omega
    rw [cuenta_add] at h3
    have h4 := cuenta_le (fun n => ¬ TiendeInf (fun k => git a b k n)) 2
    have h5 := cuenta_mono (fun x => ¬ TiendeInf (fun k => git a b k (2 + x)))
      (fun x => ¬ Esc (2 * a + 3 * b - 1) (((2 * a + x : Nat) : Int) + 1)) X
      (fun x hx he => hx (tiende_de_esc a b (2 + x) (by
        have e : ((2 + x : Nat) : Int) + 2 * a - 1 = ((2 * a + x : Nat) : Int) + 1 := by omega
        rw [e]; exact he)))
    omega
  have h6 := Nat.mul_le_mul_left (2 * m) h2
  rw [Nat.mul_add] at h6
  rw [Nat.mul_add] at h1
  have e : 2 * m * cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X
      = 2 * (m * cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X) := Nat.mul_assoc _ _ _
  show m * cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X ≤ X
  omega

/-- Las semillas que acaban en un ciclo tienen entonces densidad cero. -/
theorem ciclos_densidad_cero (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    DensidadCero (fun n => AcabaEnCiclo (g a b) n) := by
  intro m
  obtain ⟨X0, h1⟩ := escape_densidad_uno a b H hR hQ m
  refine ⟨X0, fun X hX => Nat.le_trans (Nat.mul_le_mul_left _ (cuenta_mono _ _ _ ?_)) (h1 X hX)⟩
  intro n hc ht
  refine no_tiende_de_ciclo _ n hc (fun B => ?_)
  obtain ⟨K, hK⟩ := ht B
  exact ⟨K, fun k hk => by rw [← git_orb]; exact hK k hk⟩

/-- **Ley cero-uno.** Para (a, b) ≠ (0, 0): o toda órbita acaba en un ciclo, o
    casi toda órbita (densidad uno) tiende a infinito. El segundo caso es
    exactamente el retorno con Q > 0. -/
theorem ley_cero_uno (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ((∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        DensidadUno (fun n => TiendeInf (fun k => git a b k n))) ∨
    ((¬ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        ∀ n, AcabaEnCiclo (g a b) n) := by
  by_cases hr : ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H
  · obtain ⟨H, hR, hQ⟩ := hr
    exact Or.inl ⟨⟨H, hR, hQ⟩, escape_densidad_uno a b H hR hQ⟩
  · exact Or.inr ⟨hr, todo_ciclos a b h0 hr⟩

end GAB6

namespace GAB7
open GAB4 GAB5 GAB6

/-! ## 1. Cota de altura del retorno -/

/-- Crecimiento de c_j por debajo del retorno: 3^i (2c_j + S) ≤ 5^i S, j ≤ i < H. -/
theorem crecimiento_hasta (S : Int) (hS : 0 ≤ S) (H : Nat)
    (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i) (i : Nat) (hi : i < H) :
    ∀ j, j ≤ i → 3 ^ i * (2 * c S j + S) ≤ 5 ^ i * S := by
  induction i with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this
    have e0 : c S 0 = 0 := by rw [c]
    rw [e0]; simp
  | succ i ih =>
    have ih := ih (by omega)
    have h5 : 0 ≤ (5 : Int) ^ i * S := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) hS
    have e5 : (5 : Int) ^ (i + 1) * S = 5 * (5 ^ i * S) := by rw [Int.pow_succ]; ac_rfl
    have h3 : (0 : Int) ≤ 3 ^ i := Int.le_of_lt (Int.pow_pos (by decide))
    have e3 : ∀ z : Int, (3 : Int) ^ (i + 1) * z = 3 * (3 ^ i * z) := by
      intro z; rw [Int.pow_succ]; ac_rfl
    intro j hj
    rw [e3, e5]
    by_cases hj2 : j ≤ i
    · have := ih j hj2
      omega
    · have : j = i + 1 := by omega
      subst this
      obtain ⟨l, u, hl, _, _, hc⟩ := paso_rec S i (hnr (i + 1) (by omega) hi)
      have a1 := ih i (Nat.le_refl _)
      have a2 := ih l (by omega)
      have hp : p S (i + 1) = (2 * c S i + S) / 3 := rfl
      have a3 : 3 * (2 * c S (i + 1) + S) ≤ 2 * (2 * c S i + S) + 3 * (2 * c S l + S) := by
        rw [hc, hp]; omega
      have a4 := Int.mul_le_mul_of_nonneg_left a3 h3
      have b1 : (3 : Int) ^ i * (3 * (2 * c S (i + 1) + S)) = 3 * (3 ^ i * (2 * c S (i + 1) + S)) := by
        ac_rfl
      have b2 : (3 : Int) ^ i * (2 * (2 * c S i + S) + 3 * (2 * c S l + S))
          = 2 * (3 ^ i * (2 * c S i + S)) + 3 * (3 ^ i * (2 * c S l + S)) := by
        rw [Int.mul_add]
        congr 1 <;> ac_rfl
      rw [b1, b2] at a4
      omega

/-- **Cota de altura.** Un retorno en H con Q > 0 cumple 5·6^H ≤ 5^H·S,
    es decir, 5·(6/5)^H ≤ S = s - 1. -/
theorem cota_altura (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) :
    5 * 6 ^ H ≤ 5 ^ H * S := by
  have hS := S_ge_3 S H hR hQ
  obtain ⟨h1, hd, hnr⟩ := hR
  have e := Int.mul_ediv_cancel' hd
  have h2 : (0 : Int) < 2 ^ H := Int.pow_pos (by decide)
  have hge : (2 : Int) ^ H ≤ p S H := by
    have hq1 : 1 ≤ Q S H := hQ
    have := Int.mul_le_mul_of_nonneg_left hq1 (Int.le_of_lt h2)
    unfold Q at this
    omega
  cases H with
  | zero => omega
  | succ i =>
    have a1 := crecimiento_hasta S (by omega) (i + 1) hnr i (by omega) i (Nat.le_refl _)
    have hp : p S (i + 1) = (2 * c S i + S) / 3 := rfl
    have a2 : 3 * (2 : Int) ^ (i + 1) ≤ 2 * c S i + S := by omega
    have a3 := Int.mul_le_mul_of_nonneg_left a2 (show (0 : Int) ≤ 3 ^ i from Int.le_of_lt (Int.pow_pos (by decide)))
    have e6 : (6 : Int) ^ (i + 1) = 3 ^ i * (3 * 2 ^ (i + 1)) := by
      have : (6 : Int) ^ (i + 1) = 3 ^ (i + 1) * 2 ^ (i + 1) := by rw [← Int.mul_pow]; rfl
      rw [this, Int.pow_succ (3 : Int) i]; ac_rfl
    have e5 : (5 : Int) ^ (i + 1) * S = 5 * (5 ^ i * S) := by rw [Int.pow_succ]; ac_rfl
    rw [e6, e5]
    omega

/-- Si la cota falla en i, falla en todo H ≥ i. -/
theorem cota_sigue (S : Int) (i d : Nat) (hf : 5 ^ i * S < 5 * 6 ^ i) :
    5 ^ (i + d) * S < 5 * 6 ^ (i + d) := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    have h6 : (0 : Int) < 6 ^ (i + d) := Int.pow_pos (by decide)
    have e5 : (5 : Int) ^ (i + (d + 1)) * S = 5 * (5 ^ (i + d) * S) := by
      rw [← Nat.add_assoc, Int.pow_succ]; ac_rfl
    have e6 : (6 : Int) ^ (i + (d + 1)) = 6 * 6 ^ (i + d) := by
      rw [← Nat.add_assoc, Int.pow_succ]; ac_rfl
    rw [e5, e6]; omega

/-- Cota burda, solo para garantizar que la búsqueda termina. -/
theorem altura_lt (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) :
    H < 4 * S.toNat := by
  have hS := S_ge_3 S H hR hQ
  apply Nat.not_le.mp
  intro hle
  have h1 := cota_altura S H hR hQ
  have h2 := Int.ofNat_le.mpr (seis_cinco S.toNat H hle)
  rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.toNat_of_nonneg (by omega),
    Int.mul_comm] at h2
  have h3 : (0 : Int) < 6 ^ H := Int.pow_pos (by decide)
  have h4 : (5 : Int) ^ H * S ≤ 6 ^ H := h2
  omega

/-! ## 2. El algoritmo -/

/-- Búsqueda del retorno. `l` guarda c_{i-1}, …, c_0. Para en el primer i con
    2^i ∣ p_i (y mira si p_i > 0), o cuando 5·6^i > 5^i·S. -/
def busca (S : Int) : Nat → Nat → List Int → Bool
  | 0, _, _ => false
  | k + 1, i, l =>
    let q := h S (l.getD 0 0)
    if q % 2 ^ i = 0 then decide (0 < q)
    else if 5 ^ i * S < 5 * 6 ^ i then false
    else busca S k (i + 1) ((q + l.getD (i - 1 - v2 q.natAbs) 0) :: l)

/-- `escapa a b` decide si s = 2a + 3b tiene retorno con Q > 0. -/
def escapa (a b : Nat) : Bool :=
  let S : Int := 2 * a + 3 * b - 1
  busca S (4 * S.toNat) 1 [0]

theorem busca_ok (S : Int) (k : Nat) : ∀ (i : Nat) (l : List Int), 1 ≤ i →
    (∀ j, j < i → l.getD (i - 1 - j) 0 = c S j) →
    (∀ j, 1 ≤ j → j < i → ¬ (2 : Int) ^ j ∣ p S j) →
    (∀ H, RetornoEn S H → 0 < Q S H → H < i + k) →
    (busca S k i l = true ↔ ∃ H, RetornoEn S H ∧ 0 < Q S H) := by
  induction k with
  | zero =>
    intro i l _ _ hnr hb
    constructor
    · intro hf; exact absurd hf (by simp [busca])
    · rintro ⟨H, hR, hQ⟩
      exact absurd hR.2.1 (hnr H hR.1 (hb H hR hQ))
  | succ k ih =>
    intro i l hi hl hnr hb
    have hq : h S (l.getD 0 0) = p S i := by
      have := hl (i - 1) (by omega)
      rw [show i - 1 - (i - 1) = 0 by omega] at this
      rw [this]; rfl
    unfold busca
    simp only [hq]
    have h2 : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    by_cases hd : p S i % 2 ^ i = 0
    · rw [if_pos hd]
      have hdv : (2 : Int) ^ i ∣ p S i := Int.dvd_of_emod_eq_zero hd
      have hR : RetornoEn S i := ⟨hi, hdv, hnr⟩
      have e : 2 ^ i * Q S i = p S i := Int.mul_ediv_cancel' hdv
      constructor
      · intro hp
        have hp : 0 < p S i := by simpa using hp
        exact ⟨i, hR, pos_factor _ _ h2 (by omega)⟩
      · rintro ⟨H, hRH, hQH⟩
        have hHi : H = i := by
          rcases Nat.lt_trichotomy H i with hlt | heq | hgt
          · exact absurd hRH.2.1 (hnr H hRH.1 hlt)
          · exact heq
          · exact absurd hdv (hRH.2.2 i hi hgt)
        subst hHi
        have := Int.mul_pos h2 hQH
        have hp : 0 < p S H := by omega
        simpa using hp
    · rw [if_neg hd]
      have hnd : ¬ (2 : Int) ^ i ∣ p S i := fun hdv => hd (Int.emod_eq_zero_of_dvd hdv)
      have hnr' : ∀ j, 1 ≤ j → j < i + 1 → ¬ (2 : Int) ^ j ∣ p S j := by
        intro j h1 hj
        by_cases e : j = i
        · rw [e]; exact hnd
        · exact hnr j h1 (by omega)
      by_cases hs : 5 ^ i * S < 5 * 6 ^ i
      · rw [if_pos hs]
        constructor
        · intro hf; exact absurd hf (by simp)
        · rintro ⟨H, hR, hQ⟩
          have hge : i ≤ H := by
            apply Nat.not_lt.mp
            intro hlt
            exact hnr H hR.1 hlt hR.2.1
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
          have a1 := cota_sigue S i d hs
          have a2 := cota_altura S _ hR hQ
          omega
      · rw [if_neg hs]
        apply ih (i + 1) _ (by omega) _ hnr' (fun H hR hQ => by have := hb H hR hQ; omega)
        intro j hj
        by_cases e : j = i
        · subst e
          rw [show j + 1 - 1 - j = 0 by omega]
          obtain ⟨x, rfl⟩ : ∃ x, j = x + 1 := ⟨j - 1, by omega⟩
          have h0 : p S (x + 1) ≠ 0 := fun e => hnd (by rw [e]; exact Int.dvd_zero _)
          obtain ⟨u, hu, _⟩ := v2_int _ h0
          have hlt : v2 (p S (x + 1)).natAbs < x + 1 := by
            apply Nat.not_le.mp
            intro hle
            obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
            apply hnd
            refine ⟨2 ^ d * u, ?_⟩
            rw [← Int.mul_assoc, ← Int.pow_add, ← hd']
            exact hu
          have hc : c S (x + 1) = p S (x + 1) + c S (v2 (p S (x + 1)).natAbs) := by
            have hp : p S (x + 1) = h S (c S x) := rfl
            rw [hp] at hlt ⊢
            rw [c, dif_pos hlt]
          rw [hc, ← hl _ hlt]
          rfl
        · rw [show i + 1 - 1 - j = (i - 1 - j) + 1 by omega]
          exact hl j (by omega)

/-- **Corrección del algoritmo.** -/
theorem escapa_ok (a b : Nat) : escapa a b = true ↔
    ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H := by
  unfold escapa
  apply busca_ok
  · omega
  · intro j hj
    have : j = 0 := by omega
    subst this
    rw [c]; rfl
  · intro j h1 h2; omega
  · intro H hR hQ
    have := altura_lt _ H hR hQ
    omega

/-! ## 3. Clasificación decidible -/

/-- **Teorema N7.** Para (a, b) ≠ (0, 0), el cálculo finito `escapa a b` decide:
    si da `true`, casi toda órbita tiende a infinito; si da `false`, toda órbita
    acaba en un ciclo. -/
theorem clasificacion_decidible (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    (escapa a b = true → DensidadUno (fun n => TiendeInf (fun k => git a b k n))) ∧
    (escapa a b = false → ∀ n, AcabaEnCiclo (g a b) n) := by
  constructor
  · intro he
    obtain ⟨H, hR, hQ⟩ := (escapa_ok a b).mp he
    exact escape_densidad_uno a b H hR hQ
  · intro he
    apply todo_ciclos a b h0
    intro hr
    rw [(escapa_ok a b).mpr hr] at he
    exact absurd he (by decide)

/-- La existencia de alguna órbita divergente es decidible, con `escapa`. -/
theorem escapa_iff_diverge (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    escapa a b = true ↔ ∃ n, TiendeInf (fun k => git a b k n) :=
  (escapa_ok a b).trans (clasificacion a b h0).symm

/-! ## 4. Cota explícita de las excepciones -/

/-- Si X + 2a ≤ 6^(HK), a lo sumo (6^H - 1)^K + 2 semillas n < X no tienden a infinito. -/
theorem excepciones (a b H K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hX : X + 2 * a ≤ (6 ^ H) ^ K) :
    cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X ≤ (6 ^ H - 1) ^ K + 2 := by
  have h1 := criba_X _ H hR hQ K 1
  rw [Nat.mul_one, Nat.one_mul] at h1
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hX
  rw [show (6 ^ H) ^ K = 2 * a + (X + w) by omega, cuenta_add, cuenta_add] at h1
  have h3 : cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X
      ≤ cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) (2 + X) := by
    rw [Nat.add_comm, cuenta_add]; omega
  rw [cuenta_add] at h3
  have h4 := cuenta_le (fun n => ¬ TiendeInf (fun k => git a b k n)) 2
  have h5 := cuenta_mono (fun x => ¬ TiendeInf (fun k => git a b k (2 + x)))
    (fun x => ¬ Esc (2 * a + 3 * b - 1) (((2 * a + x : Nat) : Int) + 1)) X
    (fun x hx he => hx (tiende_de_esc a b (2 + x) (by
      have e : ((2 + x : Nat) : Int) + 2 * a - 1 = ((2 * a + x : Nat) : Int) + 1 := by omega
      rw [e]; exact he)))
  omega

end GAB7

namespace GAB8
open GAB4 GAB5 GAB6 GAB7

theorem pow_div (x d : Nat) : (2 : Int) ^ x ∣ 2 ^ (x + d) := ⟨2 ^ d, Int.pow_add 2 x d⟩

/-! ## 1. La ronda -/

/-- **Lema de la ronda.** Con retorno en H, r > 0 y j ≥ H, si 2^H no divide a r,
    un mismo número k de pasos lleva r + 2^j 3^(i+1) t a r' + 2^(j+1) 3^i t para
    todo t. -/
theorem ronda (S : Int) (H : Nat) (hR : RetornoEn S H) (hS : 3 ≤ S)
    (r : Int) (hr : 0 < r) (i j : Nat) (hj : H ≤ j) (hnd : ¬ (2 : Int) ^ H ∣ r) :
    ∃ k r', 0 < r' ∧
      ∀ t : Int, fit S k (r + 2 ^ j * 3 ^ (i + 1) * t) = r' + 2 ^ (j + 1) * 3 ^ i * t := by
  obtain ⟨u, hu, ho⟩ := v2_int r (by omega)
  generalize v2 r.natAbs = v at hu
  have hv : v < H := by
    apply Nat.not_le.mp
    intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hnd (by rw [hu]; exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _))
  obtain ⟨k, hk⟩ := copia S H hR.2.2 v hv
  obtain ⟨d, rfl⟩ : ∃ d, j = v + (d + 1) := ⟨j - v - 1, by omega⟩
  have hc0 := c_nonneg S (by omega) v
  refine ⟨1 + (k + v), (2 * (c S v + r) + S) / 3, by omega, fun t => ?_⟩
  -- toda la familia es 2^v por un impar
  have e1 : r + 2 ^ (v + (d + 1)) * 3 ^ (i + 1) * t
      = 2 ^ v * (u + 2 ^ (d + 1) * (3 ^ (i + 1) * t)) := by
    rw [Int.mul_add, ← hu, Int.pow_add]; ac_rfl
  have hodd : (u + 2 ^ (d + 1) * (3 ^ (i + 1) * t)) % 2 = 1 := by
    have := pow2_par d (3 ^ (i + 1) * t)
    omega
  rw [fit_add, fit_add, e1, bajada, hk _ hodd, ← e1]
  -- el valor alcanzado es impar
  have hw : (c S v + r) % 2 = 1 := by
    cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar S H hR.2.2 (v + 1) (by omega) hv
      have := pow2_par v u
      omega
  show f S (c S v + (r + 2 ^ (v + (d + 1)) * 3 ^ (i + 1) * t)) = _
  rw [← Int.add_assoc]
  exact fam_impar S (c S v + r) t i (v + d) hw

/-- Tras i rondas, la familia entera ha escapado o ha llegado a i = 0. -/
theorem rondas (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (i : Nat) :
    ∀ (r : Int) (j : Nat), 0 < r → H ≤ j →
      (∀ t : Nat, Esc S (r + 2 ^ j * 3 ^ i * (t : Int))) ∨
      (∃ k r' j', 0 < r' ∧ ∀ t : Int, fit S k (r + 2 ^ j * 3 ^ i * t) = r' + 2 ^ j' * t) := by
  induction i with
  | zero =>
    intro r j hr _
    exact Or.inr ⟨0, r, j, hr, fun t => by
      show r + 2 ^ j * 3 ^ 0 * t = _
      rw [Int.pow_zero, Int.mul_one]⟩
  | succ i ih =>
    intro r j hr hj
    by_cases hd : (2 : Int) ^ H ∣ r
    · left
      intro t
      apply esc_multiplo2 S H hR hQ
      · have : (0 : Int) ≤ 2 ^ j * 3 ^ (i + 1) * (t : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
            (Int.le_of_lt (Int.pow_pos (by decide)))) (by omega)
        omega
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
        refine Int.dvd_add hd ?_
        rw [Int.mul_assoc]
        exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _)
    · obtain ⟨k, r', hr', hf⟩ := ronda S H hR (S_ge_3 S H hR hQ) r hr i j hj hd
      rcases ih r' (j + 1) hr' (by omega) with h1 | ⟨k2, r2, j2, hr2, hf2⟩
      · left
        intro t
        apply esc_atras S _ k
        rw [hf]
        exact h1 t
      · right
        exact ⟨k2 + k, r2, j2, hr2, fun t => by rw [fit_add, hf, hf2]⟩

/-- **Paso de criba con 3^H.** Con j ≥ H, en toda familia hay un resto u < 3^H
    tal que todos los t ≡ u (mod 3^H) escapan. -/
theorem clase_que_escapa_3 (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (r : Int) (hr : 0 < r) (i j : Nat) (hj : H ≤ j) :
    ∃ u : Nat, u < 3 ^ H ∧
      ∀ t : Nat, Esc S (r + 2 ^ j * 3 ^ i * ((u + 3 ^ H * t : Nat) : Int)) := by
  rcases rondas S H hR hQ i r j hr hj with h1 | ⟨k, r', j', h0, hf⟩
  · exact ⟨0, Nat.pow_pos (by decide), fun t => h1 _⟩
  · obtain ⟨u, hu, hd⟩ := resto_nulo 3 (2 ^ j') (resto3 j') r' H
    refine ⟨u, hu, fun t => ?_⟩
    apply esc_atras S _ k
    rw [hf]
    apply esc_multiplo S H hR hQ
    · have : (0 : Int) ≤ 2 ^ j' * ((u + 3 ^ H * t : Nat) : Int) :=
        Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (by omega)
      omega
    · have e : r' + 2 ^ j' * ((u + 3 ^ H * t : Nat) : Int)
          = (r' + 2 ^ j' * u) + 3 ^ H * (2 ^ j' * t) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.mul_add, ← Int.add_assoc]
        congr 1
        show (2 : Int) ^ j' * (3 ^ H * t) = _
        ac_rfl
      rw [e]
      exact Int.dvd_add hd (Int.dvd_mul_right _ _)

/-! ## 2. La criba con 3^H -/

/-- Entre 3^(HK) términos seguidos de r + 2^H 3^i t, a lo sumo (3^H - 1)^K no escapan. -/
theorem criba_3 (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (K : Nat) :
    ∀ (r : Int) (i : Nat), 0 < r →
      cuenta (fun t => ¬ Esc S (r + 2 ^ H * 3 ^ i * (t : Int))) ((3 ^ H) ^ K)
        ≤ (3 ^ H - 1) ^ K := by
  induction K with
  | zero => intro r i _; exact cuenta_le _ _
  | succ K ih =>
    intro r i hr
    have hD : 0 < 3 ^ H := Nat.pow_pos (by decide)
    obtain ⟨u, hu, hesc⟩ := clase_que_escapa_3 S H hR hQ r hr i H (Nat.le_refl _)
    rw [Nat.pow_succ, Nat.mul_comm ((3 ^ H) ^ K), cuenta_restos]
    have h1 := (suma_con_cero
      (fun v => cuenta (fun t => ¬ Esc S (r + 2 ^ H * 3 ^ i * ((v + 3 ^ H * t : Nat) : Int)))
        ((3 ^ H) ^ K)) ((3 ^ H - 1) ^ K) (3 ^ H) (fun v _ => ?_)).2 ⟨u, hu, ?_⟩
    · have e : 3 ^ H * (3 ^ H - 1) ^ K = (3 ^ H - 1) ^ (K + 1) + (3 ^ H - 1) ^ K := by
        obtain ⟨d, hd⟩ : ∃ d, 3 ^ H = d + 1 := ⟨3 ^ H - 1, by omega⟩
        rw [hd, Nat.add_sub_cancel, Nat.succ_mul, Nat.pow_succ, Nat.mul_comm d]
      rw [e] at h1
      exact Nat.le_of_add_le_add_right h1
    · have h2 := ih (r + 2 ^ H * 3 ^ i * (v : Int)) (i + H) (by
        have : (0 : Int) ≤ 2 ^ H * 3 ^ i * (v : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
            (Int.le_of_lt (Int.pow_pos (by decide)))) (by omega)
        omega)
      have e : ∀ t : Nat, r + 2 ^ H * 3 ^ i * ((v + 3 ^ H * t : Nat) : Int)
          = r + 2 ^ H * 3 ^ i * (v : Int) + 2 ^ H * 3 ^ (i + H) * (t : Int) := by
        intro t
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.mul_add, Int.pow_add,
          ← Int.add_assoc]
        congr 1
        show (2 : Int) ^ H * 3 ^ i * (3 ^ H * t) = _
        ac_rfl
      refine Nat.le_trans (cuenta_mono _ _ _ (fun t ht => ?_)) h2
      rw [e t] at ht
      exact ht
    · exact cuenta_nula (fun t => ¬ Esc S (r + 2 ^ H * 3 ^ i * ((u + 3 ^ H * t : Nat) : Int))) _
        (fun t hn => hn (hesc t))

/-- En cualquier ventana de 2^H·3^(HK) valores seguidos de y > 0, a lo sumo
    2^H·(3^H - 1)^K no escapan. -/
theorem ventana_y (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (K : Nat)
    (r : Int) (hr : 0 < r) :
    cuenta (fun x => ¬ Esc S (r + (x : Int))) (2 ^ H * (3 ^ H) ^ K)
      ≤ 2 ^ H * (3 ^ H - 1) ^ K := by
  rw [cuenta_restos]
  refine (suma_con_cero _ ((3 ^ H - 1) ^ K) (2 ^ H) (fun v _ => ?_)).1
  refine Nat.le_trans (cuenta_mono _ _ _ (fun t ht => ?_))
    (criba_3 S H hR hQ K (r + (v : Int)) 0 (by omega))
  have e : r + ((v + 2 ^ H * t : Nat) : Int) = r + (v : Int) + 2 ^ H * 3 ^ 0 * (t : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.pow_zero, Int.mul_one,
      ← Int.add_assoc]
    rfl
  rw [e] at ht
  exact ht

/-! ## 3. Teoremas finales sobre g_ab -/

/-- **Teorema N8, por ventanas.** Con retorno en H y Q > 0, en cualquier ventana
    N, N+1, … (N ≥ 2) de 2^H·3^(HK) semillas seguidas, a lo sumo 2^H·(3^H - 1)^K
    no tienden a infinito. La cota no depende de N. -/
theorem excepciones_ventana (a b H K N : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hN : 2 ≤ N) :
    cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) (2 ^ H * (3 ^ H) ^ K)
      ≤ 2 ^ H * (3 ^ H - 1) ^ K := by
  refine Nat.le_trans (cuenta_mono _ _ _ (fun x hx he => ?_))
    (ventana_y _ H hR hQ K ((N : Int) + 2 * a - 1) (by omega))
  apply hx
  apply tiende_de_esc
  have e : ((N + x : Nat) : Int) + 2 * a - 1 = (N : Int) + 2 * a - 1 + (x : Int) := by omega
  rw [e]
  exact he

/-- **Teorema N8 (cota fuerte).** Si X ≤ 2^H·3^(HK), a lo sumo 2^H·(3^H - 1)^K + 2
    semillas n < X no tienden a infinito. -/
theorem excepciones_fuerte (a b H K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hX : X ≤ 2 ^ H * (3 ^ H) ^ K) :
    cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X ≤ 2 ^ H * (3 ^ H - 1) ^ K + 2 := by
  have h1 := excepciones_ventana a b H K 2 hR hQ (Nat.le_refl _)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hX
  rw [hw, cuenta_add] at h1
  have h3 : cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) X
      ≤ cuenta (fun n => ¬ TiendeInf (fun k => git a b k n)) (2 + X) := by
    rw [Nat.add_comm, cuenta_add]; omega
  rw [cuenta_add] at h3
  have h4 := cuenta_le (fun n => ¬ TiendeInf (fun k => git a b k n)) 2
  omega

/-- La misma cota para las semillas que acaban en un ciclo. -/
theorem ciclos_cota_fuerte (a b H K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hX : X ≤ 2 ^ H * (3 ^ H) ^ K) :
    cuenta (fun n => AcabaEnCiclo (g a b) n) X ≤ 2 ^ H * (3 ^ H - 1) ^ K + 2 := by
  refine Nat.le_trans (cuenta_mono _ _ _ (fun n hc ht => ?_))
    (excepciones_fuerte a b H K X hR hQ hX)
  refine no_tiende_de_ciclo _ n hc (fun B => ?_)
  obtain ⟨K, hK⟩ := ht B
  exact ⟨K, fun k hk => by rw [← git_orb]; exact hK k hk⟩

end GAB8

namespace GAB9
open GAB4 GAB5 GAB6 GAB7 GAB8

/-! ## 1. Densidad de Banach -/

/-- P tiene densidad superior de Banach cero: para todo m hay un L0 tal que todo
    intervalo [N, N + L) con L ≥ L0, empiece donde empiece, cumple
    m · #{n en [N, N + L) : P n} ≤ L. -/
def BanachCero (P : Nat → Prop) : Prop :=
  ∀ m, ∃ L0, ∀ L, L0 ≤ L → ∀ N, m * cuenta (fun x => P (N + x)) L ≤ L

/-- P tiene densidad inferior de Banach uno: su complementario, superior cero. -/
def BanachUno (P : Nat → Prop) : Prop := BanachCero (fun n => ¬ P n)

/-- Es más fuerte que la densidad natural cero (caso N = 0). -/
theorem densidad_de_banach (P : Nat → Prop) (hP : BanachCero P) : DensidadCero P := by
  intro m
  obtain ⟨L0, h1⟩ := hP m
  refine ⟨L0, fun X hX => ?_⟩
  have h2 := h1 X hX 0
  simp only [Nat.zero_add] at h2
  exact h2

theorem cuenta_total (P : Nat → Prop) (n : Nat) (hP : ∀ k, k < n → P k) : cuenta P n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := ih (fun k hk => hP k (by omega))
    unfold cuenta at h1 ⊢
    show suma _ n + _ = n + 1
    rw [h1]
    simp only [hP n (by omega), if_true]

/-! ## 2. Intervalos cualesquiera -/

/-- q ventanas seguidas, desde N ≥ 2. -/
theorem ventanas (a b H K q : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    ∀ N, 2 ≤ N → cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x)))
      (2 ^ H * (3 ^ H) ^ K * q) ≤ q * (2 ^ H * (3 ^ H - 1) ^ K) := by
  induction q with
  | zero =>
    intro N _
    rw [Nat.mul_zero, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ q ih =>
    intro N hN
    rw [Nat.mul_succ, cuenta_add, Nat.succ_mul]
    apply Nat.add_le_add (ih N hN)
    refine Nat.le_trans (cuenta_mono _ _ _ (fun x hx => ?_))
      (excepciones_ventana a b H K (N + 2 ^ H * (3 ^ H) ^ K * q) hR hQ (by omega))
    rw [Nat.add_assoc]
    exact hx

/-- **Cota en cualquier intervalo** [N, N + L), incluidos N = 0 y N = 1:
    a lo sumo (L / W + 1)·2^H·(3^H - 1)^K + 2 excepciones, con W = 2^H·3^(HK). -/
theorem excepciones_intervalo (a b H K N L : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) L
      ≤ (L / (2 ^ H * (3 ^ H) ^ K) + 1) * (2 ^ H * (3 ^ H - 1) ^ K) + 2 := by
  have hW : 0 < 2 ^ H * (3 ^ H) ^ K :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have h1 := ventanas a b H K (L / (2 ^ H * (3 ^ H) ^ K) + 1) hR hQ (N + 2) (by omega)
  generalize 2 ^ H * (3 ^ H) ^ K = W at *
  have h3 : L ≤ W * (L / W + 1) := by
    have := Nat.div_add_mod L W
    have := Nat.mod_lt L hW
    rw [Nat.mul_succ]; omega
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h3
  rw [hw, cuenta_add] at h1
  have h4 : cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) L
      ≤ cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) (2 + L) := by
    rw [Nat.add_comm, cuenta_add]; omega
  rw [cuenta_add] at h4
  have h5 := cuenta_le (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) 2
  have h6 : cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + (2 + x)))) L
      ≤ cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + 2 + x))) L :=
    cuenta_mono _ _ _ (fun x hx => by rw [Nat.add_assoc]; exact hx)
  omega

/-- **Teorema N9.** Con retorno y Q > 0, las semillas que no tienden a infinito
    tienen densidad superior de Banach cero. -/
theorem escape_banach_uno (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    BanachUno (fun n => TiendeInf (fun k => git a b k n)) := by
  intro m
  obtain ⟨d, hd⟩ : ∃ d, 3 ^ H = d + 1 :=
    ⟨3 ^ H - 1, by have : 0 < 3 ^ H := Nat.pow_pos (by decide)
                   omega⟩
  have hd0 : 0 < d := by
    have h1 : 3 ^ 1 ≤ 3 ^ H := Nat.pow_le_pow_right (by decide) hR.1
    omega
  have hK : (1 + 4 * m) * d ^ (d * (4 * m)) ≤ (d + 1) ^ (d * (4 * m)) := by
    have h1 := bernoulli d (d * (4 * m))
    have e : (d + d * (4 * m)) * d ^ (d * (4 * m)) = d * ((1 + 4 * m) * d ^ (d * (4 * m))) := by
      have e2 : d + d * (4 * m) = d * (1 + 4 * m) := by rw [Nat.mul_add, Nat.mul_one]
      rw [e2, Nat.mul_assoc]
    rw [e] at h1
    exact Nat.le_of_mul_le_mul_left h1 hd0
  generalize d * (4 * m) = K at hK
  have hW : 0 < 2 ^ H * (d + 1) ^ K :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
  refine ⟨2 ^ H * (d + 1) ^ K + 4 * m, fun L hL N => ?_⟩
  have h2 := excepciones_intervalo a b H K N L hR hQ
  rw [hd, Nat.add_sub_cancel] at h2
  have h7 : 4 * m * (2 ^ H * d ^ K) ≤ 2 ^ H * (d + 1) ^ K := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hK)
  generalize 2 ^ H * (d + 1) ^ K = W at *
  generalize 2 ^ H * d ^ K = z at *
  have h5 : 1 ≤ L / W := (Nat.le_div_iff_mul_le hW).mpr (by omega)
  have h6 : (L / W + 1) * z ≤ (2 * (L / W)) * z := Nat.mul_le_mul_right _ (by omega)
  have h8 : 2 * (m * ((2 * (L / W)) * z)) ≤ L := by
    calc 2 * (m * ((2 * (L / W)) * z)) = (L / W) * (4 * m * z) := by
          rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
      _ ≤ (L / W) * W := Nat.mul_le_mul_left _ h7
      _ ≤ L := Nat.div_mul_le_self L W
  show m * cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) L ≤ L
  have h9 := Nat.mul_le_mul_left m (Nat.le_trans h2 (Nat.add_le_add_right h6 2))
  rw [Nat.mul_add] at h9
  omega

/-- **Ley cero-uno de Banach.** Para (a, b) ≠ (0, 0): o hay retorno con Q > 0 y las
    semillas que tienden a infinito tienen densidad inferior de Banach uno, o no lo
    hay y toda órbita acaba en un ciclo. -/
theorem ley_cero_uno_banach (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    ((∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        BanachUno (fun n => TiendeInf (fun k => git a b k n))) ∨
    ((¬ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        ∀ n, AcabaEnCiclo (g a b) n) := by
  by_cases hr : ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H
  · obtain ⟨H, hR, hQ⟩ := hr
    exact Or.inl ⟨⟨H, hR, hQ⟩, escape_banach_uno a b H hR hQ⟩
  · exact Or.inr ⟨hr, todo_ciclos a b h0 hr⟩

/-- **Sin huecos largos.** Con retorno en H y Q > 0, entre 6^H semillas seguidas
    cualesquiera (n ≥ 2) hay al menos una que tiende a infinito. -/
theorem sin_huecos (a b H N : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hN : 2 ≤ N) :
    ∃ x, x < 6 ^ H ∧ TiendeInf (fun k => git a b k (N + x)) := by
  apply Classical.byContradiction
  intro hno
  have h1 := excepciones_ventana a b H 1 N hR hQ hN
  rw [Nat.pow_one, Nat.pow_one, ← Nat.mul_pow] at h1
  have h2 := cuenta_total (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) (6 ^ H)
    (fun x hx ht => hno ⟨x, hx, ht⟩)
  have h3 : 2 ^ H * (3 ^ H - 1) < 2 ^ H * 3 ^ H := by
    have h4 : 0 < 3 ^ H := Nat.pow_pos (by decide)
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
  rw [← Nat.mul_pow] at h3
  have h5 : cuenta (fun x => ¬ TiendeInf (fun k => git a b k (N + x))) (6 ^ H)
      ≤ 2 ^ H * (3 ^ H - 1) := h1
  have h6 : 2 ^ H * (3 ^ H - 1) < 6 ^ H := h3
  omega

end GAB9

namespace GAB10
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9

/-! ## 1. Duración explícita del bloque -/

/-- T_i: pasos que tarda el prefijo en llegar a c_i.
    T_0 = 0,  T_i = T_{i-1} + 1 + λ_i + T_{λ_i}. -/
def T (S : Int) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    if _h : v2 (h S (c S i)).natAbs < i + 1
    then T S (v2 (h S (c S i)).natAbs) + (v2 (h S (c S i)).natAbs + (1 + T S i))
    else 0
termination_by i => i

/-- P: duración del bloque de retorno, T_{H-1} + 1 pasos más H pasos pares. -/
def P (S : Int) (H : Nat) : Nat := H + (1 + T S (H - 1))

theorem paso_rec_T (S : Int) (i : Nat) (hnr : ¬ (2 : Int) ^ (i + 1) ∣ p S (i + 1)) :
    ∃ l u, l < i + 1 ∧ p S (i + 1) = 2 ^ l * u ∧ u % 2 = 1 ∧
      c S (i + 1) = p S (i + 1) + c S l ∧ T S (i + 1) = T S l + (l + (1 + T S i)) := by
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
  refine ⟨_, u, hl, hu, ho, ?_, ?_⟩
  · rw [hp] at hl ⊢
    rw [c, dif_pos hl]
  · rw [hp] at hl ⊢
    rw [T, dif_pos hl]

/-- La copia tarda exactamente T_i pasos. -/
theorem copia_T (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (hi : i < H) :
    ∀ m : Int, m % 2 = 1 → fit S (T S i) (3 ^ i * m) = c S i + 2 ^ i * m := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      intro m _
      have e0 : c S 0 = 0 := by rw [c]
      have e1 : T S 0 = 0 := by rw [T]
      rw [e0, e1]; simp [fit]
    | succ i =>
      have h1 := ih i (by omega) (by omega)
      obtain ⟨l, u, hl, hp, ho, hc, hT⟩ := paso_rec_T S i (hnr _ (by omega) hi)
      have h2 := ih l hl (by omega)
      intro m hm
      have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
      obtain ⟨d, hd⟩ : ∃ d, i + 1 = l + (d + 1) := ⟨i - l, by omega⟩
      have e2 : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ l * (u + 2 ^ (d + 1) * m) := by
        rw [hp, hd, Int.pow_add, Int.mul_add]; ac_rfl
      have hodd : (u + 2 ^ (d + 1) * m) % 2 = 1 := by
        have := pow2_par d m
        omega
      rw [hT, fit_add, fit_add, fit_add, e1, h1 (3 * m) (by omega)]
      change fit S (T S l) (fit S l (f S (c S i + 2 ^ i * (3 * m)))) = _
      rw [subida S i m (impar_en S H hnr i (by omega) m hm), e2, bajada,
        h2 _ hodd, ← e2, hc]
      omega

/-- **Bloque de retorno con duración explícita P.** -/
theorem bloque_P (S : Int) (H : Nat) (hR : RetornoEn S H) (m : Int) (hm : m % 2 = 1) :
    fit S (P S H) (3 ^ H * m) = 3 ^ H * (m + Q S H) := by
  obtain ⟨h1, hd, hnr⟩ := hR
  cases H with
  | zero => omega
  | succ i =>
    have hk := copia_T S (i + 1) hnr i (by omega)
    have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
    have e2 : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ (i + 1) * (m + Q S (i + 1)) := by
      rw [Int.mul_add]
      unfold Q
      rw [Int.mul_ediv_cancel' hd, Int.add_comm]
    show fit S ((i + 1) + (1 + T S i)) _ = _
    rw [fit_add S (i + 1) (1 + T S i), fit_add S 1 (T S i), e1, hk (3 * m) (by omega)]
    change fit S (i + 1) (f S (c S i + 2 ^ i * (3 * m))) = _
    rw [subida S i m (impar_en S (i + 1) hnr i (by omega) m hm), e2, bajada]

/-! ## 2. Toda órbita divergente alcanza un múltiplo positivo de 3^H -/

theorem f_pos (S y : Int) (hS : 1 ≤ S) (hy : 0 < y) : 0 < f S y := by
  unfold f; split <;> omega

theorem fit_pos (S : Int) (hS : 1 ≤ S) (y : Int) (hy : 0 < y) (k : Nat) : 0 < fit S k y := by
  induction k with
  | zero => exact hy
  | succ k ih => exact f_pos S _ hS ih

/-- La órbita de y pasa por un múltiplo de 3^H. -/
def Alcanza (S : Int) (H : Nat) (y : Int) : Prop := ∃ k, (3 : Int) ^ H ∣ fit S k y

theorem alcanza_atras (S : Int) (H : Nat) (y : Int) (k : Nat)
    (ha : Alcanza S H (fit S k y)) : Alcanza S H y := by
  obtain ⟨j, hj⟩ := ha
  exact ⟨j + k, by rw [fit_add]; exact hj⟩

/-- Un tramo acelerado: si no se alcanza 3^H, se llega a F(y) ≤ (2(y + C) + S)/3. -/
theorem tramo (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (C : Int)
    (hC : ∀ i, i < H → c S i ≤ C) (y : Int) (hy : 0 < y) (hna : ¬ Alcanza S H y) :
    ∃ k y', 1 ≤ k ∧ fit S k y = y' ∧ 0 < y' ∧ y' ≤ (2 * (y + C) + S) / 3 := by
  have hnd : ¬ (2 : Int) ^ H ∣ y := by
    rintro ⟨m, rfl⟩
    exact hna ⟨H, by rw [bajada]; exact Int.dvd_mul_right _ _⟩
  obtain ⟨u, hu, ho⟩ := v2_int y (by omega)
  generalize v2 y.natAbs = v at hu
  have hv : v < H := by
    apply Nat.not_le.mp
    intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hnd (by rw [hu]; exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _))
  have hc0 := c_nonneg S (by omega) v
  have hcC := hC v hv
  have hw : (c S v + y) % 2 = 1 := by
    cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar S H hR.2.2 (v + 1) (by omega) hv
      have := pow2_par v u
      omega
  refine ⟨1 + (T S v + v), (2 * (c S v + y) + S) / 3, by omega, ?_, by omega, by omega⟩
  have e : fit S (T S v + v) y = c S v + y := by
    rw [fit_add]
    have h1 : fit S v y = 3 ^ v * u := by
      have := bajada S v u
      rw [← hu] at this
      exact this
    rw [h1, copia_T S H hR.2.2 v hv u ho, ← hu]
  rw [fit_add, e]
  show f S (c S v + y) = _
  unfold f
  rw [if_neg (by omega)]

/-- Si nunca alcanza 3^H, vuelve una y otra vez a y ≤ 2C + S. -/
theorem vuelve (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (C : Int)
    (hC : ∀ i, i < H → c S i ≤ C) (y : Int) (hy : 0 < y)
    (hna : ¬ Alcanza S H y) (K : Nat) :
    ∃ k, K ≤ k ∧ fit S k y ≤ 2 * C + S := by
  have baja1 : ∀ N : Nat, ∀ z : Int, z.toNat ≤ N → 0 < z → ¬ Alcanza S H z →
      ∃ k, fit S k z ≤ 2 * C + S := by
    intro N
    induction N with
    | zero => intro z h1 h2; omega
    | succ N ih =>
      intro z h1 h2 h3
      by_cases hb : z ≤ 2 * C + S
      · exact ⟨0, hb⟩
      · obtain ⟨k, z', _, e, hp, hle⟩ := tramo S hS H hR C hC z h2 h3
        obtain ⟨j, hj⟩ := ih z' (by omega) hp
          (fun ha => h3 (alcanza_atras S H z k (by rw [e]; exact ha)))
        exact ⟨j + k, by rw [fit_add, e]; exact hj⟩
  have h1 := fit_pos S (by omega) y hy K
  obtain ⟨j, hj⟩ := baja1 _ (fit S K y) (Nat.le_refl _) h1
    (fun ha => hna (alcanza_atras S H y K ha))
  exact ⟨j + K, by omega, by rw [fit_add]; exact hj⟩

theorem git_add (a b j k n : Nat) : git a b (j + k) n = git a b j (git a b k n) := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add]
    show g a b (git a b (j + k) n) = g a b (git a b j (git a b k n))
    rw [ih]

/-- **Alcance.** Con retorno en H y Q > 0, una órbita tiende a infinito si y solo si
    pasa por algún n' con n' + 2a - 1 = 3^H·m, m > 0. -/
theorem diverge_iff_alcanza (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    TiendeInf (fun k => git a b k n) ↔
      ∃ k0, ∃ m : Int, 0 < m ∧ (git a b k0 n : Int) + 2 * a - 1 = 3 ^ H * m := by
  have hS := S_ge_3 _ H hR hQ
  constructor
  · intro ht
    obtain ⟨K, hK⟩ := ht 1
    have hn' : 1 < git a b K n := hK K (Nat.le_refl _)
    have hy : 0 < (git a b K n : Int) + 2 * a - 1 := by omega
    obtain ⟨C, _, hC⟩ := max_c (2 * a + 3 * b - 1) H
    have ha : Alcanza (2 * a + 3 * b - 1) H ((git a b K n : Int) + 2 * a - 1) := by
      apply Classical.byContradiction
      intro hna
      obtain ⟨K2, hK2⟩ := ht (2 * C + (2 * a + 3 * b - 1) + 1).toNat
      obtain ⟨k, hk, hle⟩ := vuelve _ hS H hR C hC _ hy hna K2
      have h1 : (2 * C + (2 * a + 3 * b - 1) + 1).toNat < git a b (k + K) n :=
        hK2 (k + K) (by omega)
      rw [puente_iter, ← git_add] at hle
      omega
    obtain ⟨k, m, hm⟩ := ha
    have hp := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy k
    rw [hm] at hp
    refine ⟨k + K, m, pos_factor _ m (Int.pow_pos (by decide)) hp, ?_⟩
    rw [git_add, ← puente_iter]
    exact hm
  · rintro ⟨k0, m, hm, e⟩
    have h1 := escape a b H (git a b k0 n) m hR hQ e hm
    intro B
    obtain ⟨K, hK⟩ := h1 B
    refine ⟨K + k0, fun k hk => ?_⟩
    have h2 : B < git a b (k - k0) (git a b k0 n) := hK (k - k0) (by omega)
    rw [← git_add, show k - k0 + k0 = k by omega] at h2
    exact h2

/-- **Finitud de ciclos con retorno.** Hay una cota M, que solo depende de (a, b),
    tal que toda órbita que acaba en un ciclo pasa por valores ≤ M en tiempos tan
    grandes como se quiera. Así cada ciclo contiene un número ≤ M. -/
theorem ciclos_finitos_retorno (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    ∃ M, ∀ n, AcabaEnCiclo (g a b) n → ∀ K, ∃ k, K ≤ k ∧ git a b k n ≤ M := by
  have hS := S_ge_3 _ H hR hQ
  obtain ⟨C, _, hC⟩ := max_c (2 * a + 3 * b - 1) H
  refine ⟨(2 * C + (2 * a + 3 * b - 1) + 1).toNat, fun n hc K => ?_⟩
  by_cases h1 : git a b K n ≤ 1
  · exact ⟨K, Nat.le_refl _, by omega⟩
  · have hy : 0 < (git a b K n : Int) + 2 * a - 1 := by omega
    have hna : ¬ Alcanza (2 * a + 3 * b - 1) H ((git a b K n : Int) + 2 * a - 1) := by
      rintro ⟨k, m, hm⟩
      have hp := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy k
      rw [hm] at hp
      have h2 := (diverge_iff_alcanza a b H n hR hQ).mpr
        ⟨k + K, m, pos_factor _ m (Int.pow_pos (by decide)) hp, by
          rw [git_add, ← puente_iter]; exact hm⟩
      refine no_tiende_de_ciclo _ n hc (fun B => ?_)
      obtain ⟨K3, hK3⟩ := h2 B
      exact ⟨K3, fun k hk => by rw [← git_orb]; exact hK3 k hk⟩
    obtain ⟨k, _, hle⟩ := vuelve _ hS H hR C hC _ hy hna 0
    rw [puente_iter, ← git_add] at hle
    exact ⟨k + K, by omega, by omega⟩

/-! ## 3. Cotas de un paso -/

/-- En r pasos el valor no baja de (2/3)^r y. -/
theorem baja_max (S : Int) (hS : 2 ≤ S) (y : Int) (hy : 0 < y) (r : Nat) :
    2 ^ r * y ≤ 3 ^ r * fit S r y := by
  induction r with
  | zero => show 2 ^ 0 * y ≤ 3 ^ 0 * y; rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl _
  | succ r ih =>
    have hz := fit_pos S (by omega) y hy r
    have h1 : 2 * fit S r y ≤ 3 * f S (fit S r y) := by unfold f; split <;> omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1
      (show (0 : Int) ≤ 3 ^ r from Int.le_of_lt (Int.pow_pos (by decide)))
    have e1 : (2 : Int) ^ (r + 1) * y = 2 * (2 ^ r * y) := by rw [Int.pow_succ]; ac_rfl
    have e2 : (3 : Int) ^ (r + 1) * fit S (r + 1) y = 3 ^ r * (3 * f S (fit S r y)) := by
      show (3 : Int) ^ (r + 1) * f S (fit S r y) = _
      rw [Int.pow_succ]; ac_rfl
    have e3 : (3 : Int) ^ r * (2 * fit S r y) = 2 * (3 ^ r * fit S r y) := by ac_rfl
    rw [e1, e2]
    omega

/-- En r pasos, y + S como mucho se multiplica por 2^r. -/
theorem sube_max (S : Int) (hS : 0 ≤ S) (y : Int) (hy : 0 ≤ y) (r : Nat) :
    0 ≤ fit S r y ∧ fit S r y + S ≤ 2 ^ r * (y + S) := by
  induction r with
  | zero => exact ⟨hy, by show y + S ≤ 2 ^ 0 * (y + S); rw [Int.pow_zero]; omega⟩
  | succ r ih =>
    obtain ⟨h0, h1⟩ := ih
    have e1 : (2 : Int) ^ (r + 1) * (y + S) = 2 * (2 ^ r * (y + S)) := by
      rw [Int.pow_succ]; ac_rfl
    have h2 : 0 ≤ f S (fit S r y) ∧ f S (fit S r y) + S ≤ 2 * (fit S r y + S) := by
      unfold f; split <;> omega
    exact ⟨h2.1, by rw [e1]; show f S (fit S r y) + S ≤ _; omega⟩

/-! ## 4. Q par: crecimiento lineal -/

theorem escalera_P (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : Q S H % 2 = 0) (k : Nat) :
    ∀ m : Int, m % 2 = 1 →
      fit S (k * P S H) (3 ^ H * m) = 3 ^ H * m + k * (3 ^ H * Q S H) := by
  induction k with
  | zero => intro m _; simp [fit]
  | succ k ih =>
    intro m hm
    rw [Nat.succ_mul, fit_add, bloque_P S H hR m hm, ih _ (by omega)]
    rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]
    omega

/-- Desde 3^H·m se llega a 3^H·m' con m' impar. -/
theorem a_impar_H (S : Int) (H : Nat) (m : Int) (hm : 0 < m) :
    ∃ v m', 0 < m' ∧ m' % 2 = 1 ∧ fit S v (3 ^ H * m) = 3 ^ H * m' := by
  obtain ⟨u, hu, ho⟩ := v2_int m (by omega)
  generalize v2 m.natAbs = v at hu
  have h2 : (0 : Int) < 2 ^ v := Int.pow_pos (by decide)
  have hup : 0 < u := pos_factor _ u h2 (by omega)
  refine ⟨v, 3 ^ v * u, Int.mul_pos (Int.pow_pos (by decide)) hup, ?_, ?_⟩
  · rw [Int.mul_emod, pow3_mod2, ho]; decide
  · have e : (3 : Int) ^ H * m = 2 ^ v * (3 ^ H * u) := by rw [hu]; ac_rfl
    rw [e, bajada]; ac_rfl

/-- **Teorema N10-L (lineal exacto).** Con Q par y positivo, toda órbita divergente
    cumple, desde algún instante k0, g^(k0 + kP)(n) = g^k0(n) + k·3^H·Q para todo k. -/
theorem lineal_exacto (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hpar : Q (2 * a + 3 * b - 1) H % 2 = 0) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k0, ∀ k : Nat, (git a b (k * P (2 * a + 3 * b - 1) H + k0) n : Int)
      = git a b k0 n + k * (3 ^ H * Q (2 * a + 3 * b - 1) H) := by
  obtain ⟨k1, m, hm, e⟩ := (diverge_iff_alcanza a b H n hR hQ).mp ht
  obtain ⟨v, m', _, ho, hv⟩ := a_impar_H (2 * a + 3 * b - 1) H m hm
  refine ⟨v + k1, fun k => ?_⟩
  rw [← e, puente_iter, ← git_add] at hv
  have h1 := escalera_P _ H hR hpar k m' ho
  rw [← hv, puente_iter, ← git_add] at h1
  omega

/-- **Orden lineal por los dos lados**, en todos los instantes t. -/
theorem lineal_dos_lados (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hpar : Q (2 * a + 3 * b - 1) H % 2 = 0) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ A B, ∀ t, t ≤ A * git a b t n + B ∧ git a b t n ≤ A * t + B := by
  have hS := S_ge_3 _ H hR hQ
  obtain ⟨k1, m, hm, e⟩ := (diverge_iff_alcanza a b H n hR hQ).mp ht
  obtain ⟨v, m', hm', ho, hv⟩ := a_impar_H (2 * a + 3 * b - 1) H m hm
  rw [← e, puente_iter, ← git_add] at hv
  generalize v + k1 = k0 at hv
  obtain ⟨M, hM⟩ := max_inicial (fun t => git a b t n) k0
  have hP : 0 < P (2 * a + 3 * b - 1) H := by unfold P; omega
  have h3H : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  have hD : 0 < (3 : Int) ^ H * Q (2 * a + 3 * b - 1) H := Int.mul_pos h3H hQ
  have hy0 : 0 < (3 : Int) ^ H * m' := Int.mul_pos h3H hm'
  -- valor en t = r + kP + k0
  have hval : ∀ k r : Nat, r < P (2 * a + 3 * b - 1) H →
      (k : Int) ≤ 3 ^ P (2 * a + 3 * b - 1) H * ((git a b (r + (k * P (2 * a + 3 * b - 1) H + k0)) n : Int) + 2 * a) ∧
      (git a b (r + (k * P (2 * a + 3 * b - 1) H + k0)) n : Int) ≤
        2 ^ P (2 * a + 3 * b - 1) H * (3 ^ H * m' + k * (3 ^ H * Q (2 * a + 3 * b - 1) H)
          + (2 * a + 3 * b - 1)) := by
    intro k r hr
    have h1 := escalera_P _ H hR hpar k m' ho
    have hkD : (k : Int) * 1 ≤ k * (3 ^ H * Q (2 * a + 3 * b - 1) H) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hz : 0 < 3 ^ H * m' + (k : Int) * (3 ^ H * Q (2 * a + 3 * b - 1) H) := by omega
    have e2 : fit (2 * a + 3 * b - 1) r (3 ^ H * m' + (k : Int) * (3 ^ H * Q (2 * a + 3 * b - 1) H))
        = (git a b (r + (k * P (2 * a + 3 * b - 1) H + k0)) n : Int) + 2 * a - 1 := by
      rw [← h1, ← hv, puente_iter, ← git_add, puente_iter, ← git_add]
    have b1 := baja_max (2 * a + 3 * b - 1) (by omega) _ hz r
    have b2 := (sube_max (2 * a + 3 * b - 1) (by omega) _ (Int.le_of_lt hz) r).2
    rw [e2] at b1 b2
    generalize (git a b (r + (k * P (2 * a + 3 * b - 1) H + k0)) n : Int) = w at *
    have hw : 0 < w + 2 * a - 1 := by rw [← e2]; exact fit_pos (2 * a + 3 * b - 1) (by omega) _ hz r
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hr)
    have h2r : (1 : Int) ≤ 2 ^ r := Int.pow_pos (by decide)
    have h2d : (1 : Int) ≤ 2 ^ d := Int.pow_pos (by decide)
    have h3r : (0 : Int) < 3 ^ r := Int.pow_pos (by decide)
    have h3d : (1 : Int) ≤ 3 ^ d := Int.pow_pos (by decide)
    constructor
    · have c1 := Int.mul_le_mul_of_nonneg_right h2r (Int.le_of_lt hz)
      have c2 : (3 : Int) ^ r * (w + 2 * a - 1) ≤ 3 ^ P (2 * a + 3 * b - 1) H * (w + 2 * a) := by
        rw [hd, Int.pow_add, Int.mul_assoc]
        apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt h3r)
        have := Int.mul_le_mul_of_nonneg_right h3d (show 0 ≤ w + 2 * a by omega)
        omega
      omega
    · have hzS : 0 ≤ 3 ^ H * m' + (k : Int) * (3 ^ H * Q (2 * a + 3 * b - 1) H)
          + (2 * a + 3 * b - 1) := by omega
      have c3 := Int.mul_nonneg (Int.le_of_lt (show (0 : Int) < 2 ^ r by omega)) hzS
      have c4 := Int.mul_le_mul_of_nonneg_right h2d c3
      have e5 : (2 : Int) ^ d * (2 ^ r * (3 ^ H * m' + (k : Int) * (3 ^ H * Q (2 * a + 3 * b - 1) H)
          + (2 * a + 3 * b - 1))) = 2 ^ P (2 * a + 3 * b - 1) H
          * (3 ^ H * m' + (k : Int) * (3 ^ H * Q (2 * a + 3 * b - 1) H) + (2 * a + 3 * b - 1)) := by
        rw [hd, Int.pow_add]; ac_rfl
      rw [e5] at c4
      omega
  -- constantes naturales
  generalize P (2 * a + 3 * b - 1) H = p0 at *
  obtain ⟨D, hDn⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hD)
  obtain ⟨Y, hYn⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hy0)
  rw [hDn, hYn] at hval
  refine ⟨p0 * 3 ^ p0 + 2 ^ p0 * D,
    k0 + p0 + p0 * 3 ^ p0 * (2 * a) + M + 2 ^ p0 * (Y + 2 * a + 3 * b), fun t => ?_⟩
  by_cases htk : t < k0
  · have h1 : git a b t n ≤ M := hM t htk
    omega
  · have hdiv := Nat.div_add_mod (t - k0) p0
    have hmod := Nat.mod_lt (t - k0) hP
    generalize (t - k0) / p0 = k at hdiv
    generalize (t - k0) % p0 = r at hdiv hmod
    have et : t = r + (k * p0 + k0) := by rw [Nat.mul_comm k]; omega
    obtain ⟨l1, l2⟩ := hval k r hmod
    rw [← et] at l1 l2
    generalize git a b t n = w at *
    have n1 : k ≤ 3 ^ p0 * (w + 2 * a) := by
      have : ((3 ^ p0 * (w + 2 * a) : Nat) : Int) = 3 ^ p0 * ((w : Int) + 2 * a) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      omega
    have n2 : w ≤ 2 ^ p0 * (Y + k * D + (2 * a + 3 * b)) := by
      have e6 : ((2 ^ p0 * (Y + k * D + (2 * a + 3 * b)) : Nat) : Int)
          = 2 ^ p0 * ((Y : Int) + k * D + (2 * a + 3 * b)) := by
        rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_add, Int.natCast_add, Int.natCast_mul]
        rfl
      have h7 := Int.mul_le_mul_of_nonneg_left
        (show (Y : Int) + k * D + (2 * a + 3 * b - 1) ≤ Y + k * D + (2 * a + 3 * b) by omega)
        (Int.le_of_lt (show (0 : Int) < 2 ^ p0 from Int.pow_pos (by decide)))
      omega
    constructor
    · have n3 := Nat.mul_le_mul_left p0 n1
      have e7 : p0 * (3 ^ p0 * (w + 2 * a)) = p0 * 3 ^ p0 * w + p0 * 3 ^ p0 * (2 * a) := by
        rw [← Nat.mul_assoc, Nat.mul_add]
      rw [e7] at n3
      rw [Nat.add_mul]
      rw [Nat.mul_comm] at n3
      omega
    · have n4 : k ≤ t := by
        have := Nat.mul_le_mul_left k hP
        omega
      have n5 := Nat.mul_le_mul_left (2 ^ p0 * D) n4
      have e8 : 2 ^ p0 * (Y + k * D + (2 * a + 3 * b))
          = 2 ^ p0 * D * k + 2 ^ p0 * (Y + 2 * a + 3 * b) := by
        rw [show Y + k * D + (2 * a + 3 * b) = D * k + (Y + 2 * a + 3 * b) by
          rw [Nat.mul_comm k]; omega, Nat.mul_add, Nat.mul_assoc]
      rw [e8] at n2
      rw [Nat.add_mul]
      omega

/-! ## 5. Q impar: crecimiento exponencial -/

/-- Con Q impar y positivo, en 1 o en P + 1 pasos se pasa de 3^H·m a 3^H·m', 2m' ≥ 3m. -/
theorem salto (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (himp : Q S H % 2 = 1) (m : Int) :
    ∃ q m', 1 ≤ q ∧ q ≤ P S H + 1 ∧ 3 * m ≤ 2 * m' ∧ fit S q (3 ^ H * m) = 3 ^ H * m' := by
  have par : ∀ w : Int, w % 2 = 0 → f S (3 ^ H * w) = 3 ^ H * (3 * (w / 2)) := by
    intro w hw
    have e1 : (3 : Int) ^ H * w = 2 * (3 ^ H * (w / 2)) := by
      rw [show (2 : Int) * (3 ^ H * (w / 2)) = 3 ^ H * (2 * (w / 2)) by ac_rfl]
      congr 1
      omega
    have e2 : (3 : Int) ^ H * (3 * (w / 2)) = 3 * (3 ^ H * (w / 2)) := by ac_rfl
    rw [e1, e2]
    unfold f
    rw [if_pos (by omega)]
    omega
  by_cases he : m % 2 = 0
  · exact ⟨1, 3 * (m / 2), by omega, by omega, by omega, par m he⟩
  · refine ⟨1 + P S H, 3 * ((m + Q S H) / 2), by omega, by omega, by omega, ?_⟩
    rw [fit_add, bloque_P S H hR m (by omega)]
    exact par _ (by omega)

/-- Cota exponencial en la coordenada y, para todo t:
    3^P·2^k·f^t(3^H m) ≥ 2^P·3^k·3^H m, con k = ⌊t/(P+1)⌋. -/
theorem exp_y (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (himp : Q S H % 2 = 1) (t : Nat) : ∀ m : Int, 0 < m →
    2 ^ P S H * (3 ^ (t / (P S H + 1)) * (3 ^ H * m))
      ≤ 3 ^ P S H * (2 ^ (t / (P S H + 1)) * fit S t (3 ^ H * m)) := by
  have hS := S_ge_3 S H hR hQ
  have h3H : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro m hm
    have hy : 0 < (3 : Int) ^ H * m := Int.mul_pos h3H hm
    by_cases hlt : t < P S H + 1
    · rw [Nat.div_eq_of_lt hlt, Int.pow_zero, Int.pow_zero, Int.one_mul, Int.one_mul]
      have h1 := baja_max S (by omega) _ hy t
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hlt)
      rw [hd, Int.pow_add, Int.pow_add]
      have hz := fit_pos S (by omega) _ hy t
      have h2d : (0 : Int) < 2 ^ d := Int.pow_pos (by decide)
      have h23 : (2 : Int) ^ d ≤ 3 ^ d := by
        have := Int.ofNat_le.mpr (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) d)
        rw [Int.natCast_pow, Int.natCast_pow] at this
        exact this
      have a1 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt h2d)
      have a2 := Int.mul_le_mul_of_nonneg_right h23
        (Int.le_of_lt (Int.mul_pos (show (0 : Int) < 3 ^ t from Int.pow_pos (by decide)) hz))
      have e1 : (2 : Int) ^ t * 2 ^ d * (3 ^ H * m) = 2 ^ d * (2 ^ t * (3 ^ H * m)) := by ac_rfl
      have e2 : (3 : Int) ^ t * 3 ^ d * fit S t (3 ^ H * m)
          = 3 ^ d * (3 ^ t * fit S t (3 ^ H * m)) := by ac_rfl
      rw [e1, e2]
      omega
    · obtain ⟨q, m', hq1, hq2, hmm, hf⟩ := salto S H hR hQ himp m
      have hrec := ih (t - q) (by omega) m' (by omega)
      have ef : fit S (t - q) (3 ^ H * m') = fit S t (3 ^ H * m) := by
        rw [← hf, ← fit_add, show t - q + q = t by omega]
      rw [ef] at hrec
      have hk1 : t / (P S H + 1) ≤ (t - q) / (P S H + 1) + 1 := by
        rw [← Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.div_le_div_right (by omega)
      have hk2 : (t - q) / (P S H + 1) ≤ t / (P S H + 1) := Nat.div_le_div_right (by omega)
      generalize (t - q) / (P S H + 1) = k' at hrec hk1 hk2
      generalize t / (P S H + 1) = k at hk1 hk2 ⊢
      generalize fit S t (3 ^ H * m) = w at hrec ⊢
      have hA : (0 : Int) ≤ 2 ^ P S H * (3 ^ k' * 3 ^ H) :=
        Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide)))
          (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (Int.le_of_lt h3H))
      have r1 : (2 : Int) ^ P S H * (3 ^ k' * (3 ^ H * m')) = 2 ^ P S H * (3 ^ k' * 3 ^ H) * m' := by
        ac_rfl
      rw [r1] at hrec
      by_cases hk : k = k'
      · subst hk
        have r2 : (2 : Int) ^ P S H * (3 ^ k * (3 ^ H * m)) = 2 ^ P S H * (3 ^ k * 3 ^ H) * m := by
          ac_rfl
        rw [r2]
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hA) hrec
      · have hkk : k = k' + 1 := by omega
        subst hkk
        have r3 : (2 : Int) ^ P S H * (3 ^ (k' + 1) * (3 ^ H * m))
            = 2 ^ P S H * (3 ^ k' * 3 ^ H) * (3 * m) := by rw [Int.pow_succ]; ac_rfl
        have r4 : (3 : Int) ^ P S H * (2 ^ (k' + 1) * w) = 2 * (3 ^ P S H * (2 ^ k' * w)) := by
          rw [Int.pow_succ]; ac_rfl
        have r5 : (2 : Int) ^ P S H * (3 ^ k' * 3 ^ H) * (2 * m')
            = 2 * (2 ^ P S H * (3 ^ k' * 3 ^ H) * m') := by ac_rfl
        have h9 := Int.mul_le_mul_of_nonneg_left hmm hA
        rw [r5] at h9
        rw [r3, r4]
        omega

/-- **Teorema N10-E (exponencial).** Con Q impar y positivo, toda órbita divergente
    cumple, desde algún instante k0 y para todo t, con k = ⌊t/(P+1)⌋,
        2^P·3^k·3^H ≤ 3^P·2^k·(g^(k0+t)(n) + 2a). -/
theorem exponencial (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k0, ∀ t : Nat,
      2 ^ P (2 * a + 3 * b - 1) H * (3 ^ (t / (P (2 * a + 3 * b - 1) H + 1)) * 3 ^ H)
        ≤ 3 ^ P (2 * a + 3 * b - 1) H
          * (2 ^ (t / (P (2 * a + 3 * b - 1) H + 1)) * (git a b (t + k0) n + 2 * a)) := by
  obtain ⟨k0, m, hm, e⟩ := (diverge_iff_alcanza a b H n hR hQ).mp ht
  refine ⟨k0, fun t => ?_⟩
  have h1 := exp_y _ H hR hQ himp t m hm
  rw [← e, puente_iter, ← git_add, e] at h1
  generalize P (2 * a + 3 * b - 1) H = p0 at *
  generalize t / (p0 + 1) = k at *
  generalize git a b (t + k0) n = w at *
  have h2p : (0 : Int) ≤ 2 ^ p0 := Int.le_of_lt (Int.pow_pos (by decide))
  have h3p : (0 : Int) ≤ 3 ^ p0 := Int.le_of_lt (Int.pow_pos (by decide))
  have h3k : (0 : Int) ≤ 3 ^ k := Int.le_of_lt (Int.pow_pos (by decide))
  have h2k : (0 : Int) ≤ 2 ^ k := Int.le_of_lt (Int.pow_pos (by decide))
  have h3H : (0 : Int) ≤ 3 ^ H := Int.le_of_lt (Int.pow_pos (by decide))
  have a1 : (3 : Int) ^ H * 1 ≤ 3 ^ H * m := Int.mul_le_mul_of_nonneg_left (by omega) h3H
  rw [Int.mul_one] at a1
  have a2 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left a1 h3k) h2p
  have a3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left
    (show (w : Int) + 2 * a - 1 ≤ w + 2 * a by omega) h2k) h3p
  have a4 := Int.le_trans a2 (Int.le_trans h1 a3)
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow,
    Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow]
  exact a4

/-- **Cota superior general.** Para todo a, b, n, t:
    g^t(n) + 2a + 2b ≤ (3/2)^t·(n + 2a + 2b). -/
theorem cota_superior (a b n t : Nat) :
    2 ^ t * (git a b t n + 2 * a + 2 * b) ≤ 3 ^ t * (n + 2 * a + 2 * b) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h1 : 2 * (g a b (git a b t n) + 2 * a + 2 * b) ≤ 3 * (git a b t n + 2 * a + 2 * b) := by
      unfold g; split <;> omega
    have h2 := Nat.mul_le_mul_left (2 ^ t) h1
    have e1 : 2 ^ (t + 1) * (git a b (t + 1) n + 2 * a + 2 * b)
        = 2 ^ t * (2 * (g a b (git a b t n) + 2 * a + 2 * b)) := by
      show 2 ^ (t + 1) * (g a b (git a b t n) + 2 * a + 2 * b) = _
      rw [Nat.pow_succ, Nat.mul_assoc]
    have e2 : 2 ^ t * (3 * (git a b t n + 2 * a + 2 * b))
        = 3 * (2 ^ t * (git a b t n + 2 * a + 2 * b)) := by ac_rfl
    have e3 : 3 ^ (t + 1) * (n + 2 * a + 2 * b) = 3 * (3 ^ t * (n + 2 * a + 2 * b)) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [e1, e3]
    omega

end GAB10

namespace GAB11
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9 GAB10

/-! ## 1. Definiciones -/

/-- C = máximo de c_0, …, c_{H-1}. -/
def Cmax (S : Int) : Nat → Int
  | 0 => 0
  | H + 1 => max (Cmax S H) (c S H)

/-- R = S + 3C. -/
def R (S : Int) (H : Nat) : Int := S + 3 * Cmax S H

/-- W: los impares; y si S es par (s impar), solo los w ≡ s - 2 (mod 4). -/
def EnW (S w : Int) : Prop := w % 2 = 1 ∧ (S % 2 = 0 → w % 4 = (S - 1) % 4)

/-- La órbita de y por f llega a z. -/
def Llega (S y z : Int) : Prop := ∃ k, fit S k y = z

/-- n0 está en un ciclo de g_ab. -/
def Ciclico (a b n0 : Nat) : Prop := ∃ d, 0 < d ∧ git a b d n0 = n0

/-- La cuenca de n0 (las semillas cuya órbita pasa por n0) es infinita. -/
def CuencaInfinita (a b n0 : Nat) : Prop := ∀ B, ∃ n, B < n ∧ ∃ k, git a b k n = n0

theorem c_le_Cmax (S : Int) (H i : Nat) (hi : i < H) : c S i ≤ Cmax S H := by
  induction H with
  | zero => omega
  | succ H ih =>
    show c S i ≤ max (Cmax S H) (c S H)
    by_cases e : i = H
    · subst e; omega
    · have := ih (by omega); omega

theorem Cmax_nonneg (S : Int) (H : Nat) : 0 ≤ Cmax S H := by
  induction H with
  | zero => exact Int.le_refl _
  | succ H ih => show 0 ≤ max (Cmax S H) (c S H); omega

theorem llega_trans (S x y z : Int) (h1 : Llega S x y) (h2 : Llega S y z) : Llega S x z := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + k, by rw [fit_add, hk, hj]⟩

/-! ## 2. Órbitas que llegan a un ciclo -/

theorem fit_vueltas (S z : Int) (d : Nat) (hd : fit S d z = z) (q : Nat) :
    fit S (q * d) z = z := by
  induction q with
  | zero => rw [Nat.zero_mul]; rfl
  | succ q ih => rw [Nat.succ_mul, fit_add, hd, ih]

/-- Si y llega a z cíclico, cualquier punto posterior de su órbita también. -/
theorem sigue_llegando (S y z : Int) (d : Nat) (hd0 : 0 < d) (hd : fit S d z = z)
    (hy : Llega S y z) (j : Nat) : Llega S (fit S j y) z := by
  obtain ⟨k, hk⟩ := hy
  have hle : j ≤ j * d + k := by
    have := Nat.mul_le_mul_left j hd0
    omega
  refine ⟨j * d + k - j, ?_⟩
  rw [← fit_add, show j * d + k - j + j = j * d + k by omega, fit_add, hk]
  exact fit_vueltas S z d hd j

/-- Una órbita que llega a un ciclo no pasa por múltiplos positivos de 3^H. -/
theorem no_alcanza (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (y z : Int)
    (hy0 : 0 < y) (d : Nat) (hd0 : 0 < d) (hd : fit S d z = z) (hy : Llega S y z) :
    ¬ Alcanza S H y := by
  have hS := S_ge_3 S H hR hQ
  rintro ⟨j, hj⟩
  have hp := fit_pos S (by omega) y hy0 j
  have he := esc_multiplo S H hR hQ _ hp hj
  obtain ⟨k, hk⟩ := sigue_llegando S y z d hd0 hd hy j
  generalize fit S j y = x at he hk
  -- la órbita de x está acotada
  obtain ⟨M, hM⟩ := max_inicial (fun t => (fit S t x).toNat) (k + d)
  have hb : ∀ t, (fit S t x).toNat ≤ M := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t < k + d
      · exact hM t ht
      · have e : fit S t x = fit S (t - d) x := by
          have e1 : fit S t x = fit S (t - k - d) (fit S d (fit S k x)) := by
            rw [← fit_add, ← fit_add, show t - k - d + d + k = t by omega]
          have e2 : fit S (t - d) x = fit S (t - k - d) (fit S k x) := by
            rw [← fit_add, show t - k - d + k = t - d by omega]
          rw [e1, e2, hk, hd]
        rw [e]
        exact ih (t - d) (by omega)
  obtain ⟨t, ht⟩ := he M
  have := hb t
  omega

/-! ## 3. La aplicación acelerada en W -/

/-- De x > 0 se llega al impar x + c_v, con v = ν₂(x) < H. -/
theorem a_impar_v (S : Int) (H : Nat) (hR : RetornoEn S H) (x : Int)
    (hx : 0 < x) (hna : ¬ Alcanza S H x) :
    ∃ k v u, v < H ∧ x = 2 ^ v * u ∧ u % 2 = 1 ∧ fit S k x = x + c S v ∧
      (x + c S v) % 2 = 1 := by
  have hnd : ¬ (2 : Int) ^ H ∣ x := by
    rintro ⟨m, rfl⟩
    exact hna ⟨H, by rw [bajada]; exact Int.dvd_mul_right _ _⟩
  obtain ⟨u, hu, ho⟩ := v2_int x (by omega)
  generalize v2 x.natAbs = v at hu
  have hv : v < H := by
    apply Nat.not_le.mp
    intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hnd (by rw [hu]; exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _))
  refine ⟨T S v + v, v, u, hv, hu, ho, ?_, ?_⟩
  · have h1 : fit S v x = 3 ^ v * u := by
      have := bajada S v u
      rw [← hu] at this
      exact this
    rw [fit_add, h1, copia_T S H hR.2.2 v hv u ho, ← hu, Int.add_comm]
  · cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar S H hR.2.2 (v + 1) (by omega) hv
      have := pow2_par v u
      omega

theorem c_uno (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 2 ≤ H) :
    c S 1 = S / 3 ∧ (S / 3) % 2 = 1 := by
  obtain ⟨l, u, hl, hp, ho, hc⟩ := paso_rec S 0 (hR.2.2 1 (by omega) (by omega))
  have e0 : c S 0 = 0 := by rw [c]
  have hp1 : p S (0 + 1) = S / 3 := by
    show (2 * c S 0 + S) / 3 = S / 3
    rw [e0]; congr 1; omega
  have : l = 0 := by omega
  subst this
  rw [e0] at hc
  rw [Int.pow_zero, Int.one_mul, hp1] at hp
  rw [hp1] at hc
  have hc2 : c S 1 = S / 3 + 0 := hc
  exact ⟨by omega, by omega⟩

/-- Regla módulo 4: si S es par, h(w) + c_v cae en la clase s - 2. -/
theorem clase4 (S w x k u : Int) (v : Nat) (hS2 : S % 2 = 0) (hA : (S / 3) % 2 = 1)
    (hw : w % 2 = 1) (hx : x = (2 * w + S) / 3) (hu : x = 2 ^ v * u) (ho : u % 2 = 1)
    (h0 : v = 0 → k = 0) (h1 : v = 1 → k = S / 3) (h2 : 2 ≤ v → k % 4 = (S - 1) % 4) :
    (x + k) % 4 = (S - 1) % 4 := by
  match v, hu, h0, h1, h2 with
  | 0, hu, h0, _, _ =>
    have := h0 rfl
    rw [Int.pow_zero, Int.one_mul] at hu
    omega
  | 1, hu, _, h1, _ =>
    have := h1 rfl
    rw [Int.pow_one] at hu
    omega
  | v + 2, hu, _, _, h2 =>
    have h3 := h2 (by omega)
    have e : (2 : Int) ^ (v + 2) * u = 4 * (2 ^ v * u) := by
      rw [Int.pow_succ, Int.pow_succ, show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    rw [e] at hu
    omega

theorem c_clase4 (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 2 ≤ H) (hS2 : S % 2 = 0)
    (i : Nat) (h2i : 2 ≤ i) (hi : i < H) : c S i % 4 = (S - 1) % 4 := by
  obtain ⟨hc1, hA⟩ := c_uno S H hR hH
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨l, u, hl, hp, ho, hc⟩ := paso_rec S j (hR.2.2 (j + 1) (by omega) hi)
    have hodd := c_impar S H hR.2.2 j (by omega) (by omega)
    rw [hc]
    refine clase4 S (c S j) (p S (j + 1)) (c S l) u l hS2 hA hodd rfl hp ho ?_ ?_ ?_
    · intro e; subst e; rw [c]
    · intro e; subst e; exact hc1
    · intro h2; exact ih l hl h2 (by omega)

/-- Con H ≥ 3 y s impar, s ≡ 5 o 7 (mod 8). -/
theorem S_mod8 (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 3 ≤ H) (hS2 : S % 2 = 0) :
    S % 8 = 4 ∨ S % 8 = 6 := by
  have h1 := c_clase4 S H hR (by omega) hS2 (H - 1) (by omega) (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hH
  have h2 : (8 : Int) ∣ p S H := by
    refine Int.dvd_trans ?_ hR.2.1
    rw [hd]
    exact pow_div 3 d
  have h3 : p S H = (2 * c S (H - 1) + S) / 3 := rfl
  rw [h3] at h2
  obtain ⟨x, hx⟩ := h2
  generalize c S (H - 1) = k at h1 hx
  have h5 : S % 8 = 0 ∨ S % 8 = 2 ∨ S % 8 = 4 ∨ S % 8 = 6 := by omega
  obtain ⟨m, hm⟩ : ∃ m, k = S - 1 + 4 * m := ⟨(k - (S - 1)) / 4, by omega⟩
  subst hm
  rcases h5 with e | e | e | e <;> omega

/-- **Flecha de G.** De un impar w > 0 que llega a un ciclo se pasa a otro w' en W,
    con (2w + S - 2)/3 ≤ w' ≤ (2w + R)/3. -/
theorem flecha (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : 2 ≤ H) (w : Int)
    (hw : 0 < w) (ho : w % 2 = 1) (hna : ¬ Alcanza S H w) :
    ∃ k w', fit S k w = w' ∧ EnW S w' ∧ 2 * w + S - 2 ≤ 3 * w' ∧ 3 * w' ≤ 2 * w + R S H := by
  have e1 : fit S 1 w = (2 * w + S) / 3 := by
    show f S w = _
    unfold f
    rw [if_neg (by omega)]
  have hnx : ¬ Alcanza S H ((2 * w + S) / 3) :=
    fun ha => hna (alcanza_atras S H w 1 (by rw [e1]; exact ha))
  obtain ⟨k, v, u, hv, hu, huo, hf, hodd⟩ :=
    a_impar_v S H hR ((2 * w + S) / 3) (by omega) hnx
  have hc0 := c_nonneg S (by omega) v
  have hcC := c_le_Cmax S H v hv
  obtain ⟨hc1, hA⟩ := c_uno S H hR hH
  refine ⟨k + 1, (2 * w + S) / 3 + c S v, by rw [fit_add, e1, hf], ⟨hodd, fun hS2 => ?_⟩,
    by omega, by unfold R; omega⟩
  refine clase4 S w _ (c S v) u v hS2 hA ho rfl hu huo ?_ ?_ ?_
  · intro e; subst e; rw [c]
  · intro e; subst e; exact hc1
  · intro h2; exact c_clase4 S H hR hH hS2 v h2 hv

/-! ## 4. Preimágenes crecientes por encima de R -/

/-- **Inversa.** Todo w en W con w > R tiene otro w' en W, mayor, que llega a w. -/
theorem inversa (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : 3 ≤ H) (w : Int)
    (hw : EnW S w) (hwR : R S H < w) : ∃ w', w < w' ∧ EnW S w' ∧ Llega S w' w := by
  obtain ⟨ho, h4⟩ := hw
  obtain ⟨hc1, hA⟩ := c_uno S H hR (by omega)
  have hC1 := c_le_Cmax S H 1 (by omega)
  unfold R at hwR
  by_cases hS2 : S % 2 = 0
  · -- s impar
    have h8 := S_mod8 S H hR hH hS2
    have h4 := h4 hS2
    obtain ⟨t, rfl⟩ : ∃ t, w = S - 1 + 4 * t := ⟨(w - (S - 1)) / 4, by omega⟩
    by_cases ht : t % 2 = 0
    · refine ⟨S - 1 + 6 * t, by omega, ⟨by omega, fun _ => by omega⟩, 1, ?_⟩
      change f S (S - 1 + 6 * t) = S - 1 + 4 * t
      unfold f
      rw [if_neg (by omega)]
      omega
    · obtain ⟨B, hB, hB1⟩ : ∃ B, (S = 4 * B ∨ S = 4 * B + 2) ∧ B % 2 = 1 :=
        ⟨S / 4, by omega, by omega⟩
      obtain ⟨A, hA3, hA1⟩ : ∃ A, S = 3 * A + 1 ∧ A % 2 = 1 := ⟨S / 3, by omega, by omega⟩
      have hAC : A ≤ Cmax S H := by omega
      refine ⟨S - 1 + 6 * t - 2 * B, by omega, ⟨by omega, fun _ => by omega⟩, 3, ?_⟩
      change f S (f S (f S (S - 1 + 6 * t - 2 * B))) = S - 1 + 4 * t
      have a1 : f S (S - 1 + 6 * t - 2 * B) = S - 1 + 4 * t - A := by
        unfold f; rw [if_neg (by omega)]; omega
      obtain ⟨x, hx⟩ : ∃ x, S - 1 + 4 * t - A = 2 * x := ⟨(S - 1 + 4 * t - A) / 2, by omega⟩
      have a2 : f S (2 * x) = 3 * x := by
        unfold f; rw [if_pos (by omega)]; omega
      have a3 : f S (3 * x) = S - 1 + 4 * t := by
        unfold f; rw [if_neg (by omega)]; omega
      rw [a1, hx, a2, a3]
  · -- s par
    have hS1 : S % 2 = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t, w = S + 2 * t := ⟨(w - S) / 2, by omega⟩
    refine ⟨S + 2 * ((3 * t + 1) / 2), by omega,
      ⟨by omega, fun e => absurd e hS2⟩, 1, ?_⟩
    change f S (S + 2 * ((3 * t + 1) / 2)) = S + 2 * t
    unfold f
    rw [if_neg (by omega)]
    omega

theorem inversas (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : 3 ≤ H) (w : Int)
    (hw : EnW S w) (hwR : R S H < w) (N : Nat) :
    ∃ w', w + N ≤ w' ∧ EnW S w' ∧ Llega S w' w := by
  induction N with
  | zero => exact ⟨w, by omega, hw, 0, rfl⟩
  | succ N ih =>
    obtain ⟨w1, h1, h2, h3⟩ := ih
    obtain ⟨w2, h4, h5, h6⟩ := inversa S hS H hR hH w1 h2 (by omega)
    exact ⟨w2, by omega, h5, llega_trans S _ _ _ h6 h3⟩

/-! ## 5. Bajada hasta el intervalo (R, 3R/2] -/

theorem baja_a_testigo (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (hH : 2 ≤ H)
    (z : Int) (d : Nat) (hd0 : 0 < d) (hd : fit S d z = z) (N : Nat) :
    ∀ w : Int, w.toNat ≤ N → EnW S w → R S H < w → Llega S w z →
      ∃ w', EnW S w' ∧ R S H < w' ∧ 2 * w' ≤ 3 * R S H ∧ Llega S w' z := by
  have hS := S_ge_3 S H hR hQ
  have hR0 : S ≤ R S H := by unfold R; have := Cmax_nonneg S H; omega
  induction N with
  | zero => intro w h1 _ h3 _; omega
  | succ N ih =>
    intro w h1 h2 h3 h4
    by_cases hle : 2 * w ≤ 3 * R S H
    · exact ⟨w, h2, h3, hle, h4⟩
    · have hna := no_alcanza S H hR hQ w z (by omega) d hd0 hd h4
      obtain ⟨k, w', e, hW, l1, l2⟩ := flecha S hS H hR hH w (by omega) h2.1 hna
      have hll := sigue_llegando S w z d hd0 hd h4 k
      rw [e] at hll
      exact ih w' (by omega) hW (by omega) hll

/-- De cualquier semilla y > 2R que llega a z se obtiene un testigo. -/
theorem testigo_de_grande (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (hH : 2 ≤ H) (z : Int) (d : Nat) (hd0 : 0 < d) (hd : fit S d z = z) (y : Int)
    (hy : 2 * R S H < y) (hll : Llega S y z) :
    ∃ w', EnW S w' ∧ R S H < w' ∧ 2 * w' ≤ 3 * R S H ∧ Llega S w' z := by
  have hS := S_ge_3 S H hR hQ
  have hR0 : S ≤ R S H := by unfold R; have := Cmax_nonneg S H; omega
  have hna := no_alcanza S H hR hQ y z (by omega) d hd0 hd hll
  obtain ⟨k, v, _, _, _, _, hf, hodd⟩ := a_impar_v S H hR y (by omega) hna
  have hc0 := c_nonneg S (by omega) v
  have h1 := sigue_llegando S y z d hd0 hd hll k
  rw [hf] at h1
  have hna1 := no_alcanza S H hR hQ _ z (by omega) d hd0 hd h1
  obtain ⟨k2, w, e, hW, l1, _⟩ := flecha S hS H hR hH _ (by omega) hodd hna1
  have h2 := sigue_llegando S _ z d hd0 hd h1 k2
  rw [e] at h2
  exact baja_a_testigo S H hR hQ hH z d hd0 hd _ w (Nat.le_refl _) hW (by omega) h2

/-! ## 6. El criterio en g_ab -/

theorem llega_git (a b n n0 : Nat) :
    Llega (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ((n0 : Int) + 2 * a - 1) ↔
      ∃ k, git a b k n = n0 := by
  constructor
  · rintro ⟨k, hk⟩
    rw [puente_iter] at hk
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [puente_iter, hk]⟩

/-- **Si no hay testigo, la cuenca está acotada**: toda semilla cumple y ≤ 2R. -/
theorem cuenca_acotada (a b H n0 : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 2 ≤ H)
    (hc : Ciclico a b n0)
    (hno : ¬ ∃ n : Nat, (∃ k, git a b k n = n0) ∧
      EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ∧
      R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 ∧
      2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H) :
    ∀ n k, git a b k n = n0 → (n : Int) + 2 * a - 1 ≤ 2 * R (2 * a + 3 * b - 1) H := by
  intro n k hk
  apply Int.not_lt.mp
  intro hlt
  obtain ⟨d, hd0, hd⟩ := hc
  obtain ⟨w, hW, h1, h2, h3⟩ := testigo_de_grande (2 * a + 3 * b - 1) H hR hQ hH
    ((n0 : Int) + 2 * a - 1) d hd0 (by rw [puente_iter, hd]) _ hlt
    ((llega_git a b n n0).mpr ⟨k, hk⟩)
  have hR0 : (2 * a + 3 * b - 1 : Int) ≤ R (2 * a + 3 * b - 1) H := by
    unfold R; have := Cmax_nonneg (2 * a + 3 * b - 1) H; omega
  have e : (((w - 2 * a + 1).toNat : Nat) : Int) + 2 * a - 1 = w := by omega
  refine hno ⟨(w - 2 * a + 1).toNat, ?_, ?_, ?_, ?_⟩
  · rw [← llega_git, e]; exact h3
  · rw [e]; exact hW
  · rw [e]; exact h1
  · rw [e]; exact h2

/-- **Teorema N11 (criterio del testigo).** Con retorno en H ≥ 3 y Q > 0, la cuenca
    de un ciclo es infinita si y solo si contiene una semilla n cuyo w = n + 2a - 1
    está en W y cumple R < w ≤ 3R/2. -/
theorem criterio_testigo (a b H n0 : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H)
    (hc : Ciclico a b n0) :
    CuencaInfinita a b n0 ↔
      ∃ n : Nat, (∃ k, git a b k n = n0) ∧
        EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ∧
        R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 ∧
        2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H := by
  have hS := S_ge_3 _ H hR hQ
  constructor
  · intro hinf
    apply Classical.byContradiction
    intro hno
    obtain ⟨n, hn, k, hk⟩ := hinf (2 * R (2 * a + 3 * b - 1) H + 1).toNat
    have := cuenca_acotada a b H n0 hR hQ (by omega) hc hno n k hk
    omega
  · rintro ⟨n, hk, hW, h1, _⟩ B
    obtain ⟨w, hw, _, hl⟩ := inversas _ hS H hR hH _ hW h1 (B + 1)
    have hl2 := llega_trans _ _ _ _ hl ((llega_git a b n n0).mpr hk)
    have e : (((w - 2 * a + 1).toNat : Nat) : Int) + 2 * a - 1 = w := by omega
    refine ⟨(w - 2 * a + 1).toNat, by omega, ?_⟩
    rw [← llega_git, e]
    exact hl2

end GAB11

namespace GAB12
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9 GAB10 GAB11

/-! ## 1. Preparación -/

/-- Una semilla que acaba en un ciclo no pasa por múltiplos de 3^H. -/
theorem no_alcanza_de_ciclo (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hy : 0 < (n : Int) + 2 * a - 1) (hc : AcabaEnCiclo (g a b) n) :
    ¬ Alcanza (2 * a + 3 * b - 1) H ((n : Int) + 2 * a - 1) := by
  have hS := S_ge_3 _ H hR hQ
  rintro ⟨k, m, hm⟩
  have hp := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy k
  rw [hm] at hp
  have h2 := (diverge_iff_alcanza a b H n hR hQ).mpr
    ⟨k, m, pos_factor _ m (Int.pow_pos (by decide)) hp, by rw [← puente_iter]; exact hm⟩
  refine no_tiende_de_ciclo _ n hc (fun B => ?_)
  obtain ⟨K, hK⟩ := h2 B
  exact ⟨K, fun k hk => by rw [← git_orb]; exact hK k hk⟩

theorem no_alcanza_sigue (S : Int) (H : Nat) (y : Int) (k : Nat) (hna : ¬ Alcanza S H y) :
    ¬ Alcanza S H (fit S k y) := fun ha => hna (alcanza_atras S H y k ha)

theorem no_div (S : Int) (H : Nat) (y : Int) (hna : ¬ Alcanza S H y) : ¬ (2 : Int) ^ H ∣ y := by
  rintro ⟨m, rfl⟩
  exact hna ⟨H, by rw [bajada]; exact Int.dvd_mul_right _ _⟩

theorem f_impar (S y : Int) (ho : y % 2 = 1) : fit S 1 y = (2 * y + S) / 3 := by
  show f S y = _
  unfold f
  rw [if_neg (by omega)]

/-! ## 2. H = 1, y H = 2 con s par: toda excepción cumple y ≤ S -/

/-- Si por encima de S los impares solo dan impares, no hay excepciones impares y > S. -/
theorem solo_impares (S : Int) (H : Nat)
    (hodd : ∀ y : Int, 0 < y → y % 2 = 1 → ¬ Alcanza S H y → ((2 * y + S) / 3) % 2 = 1)
    (hS : 3 ≤ S) (N : Nat) :
    ∀ y : Int, y.toNat ≤ N → S < y → y % 2 = 1 → ¬ Alcanza S H y → False := by
  induction N with
  | zero => intro y h1 h2; omega
  | succ N ih =>
    intro y h1 h2 ho hna
    have h3 := hodd y (by omega) ho hna
    have h4 := no_alcanza_sigue S H y 1 hna
    rw [f_impar S y ho] at h4
    exact ih _ (by omega) (by omega) h3 h4

theorem cota_H1 (S : Int) (hR : RetornoEn S 1) (hQ : 0 < Q S 1) (y : Int)
    (hna : ¬ Alcanza S 1 y) : y ≤ S := by
  have hS := S_ge_3 S 1 hR hQ
  have key : ∀ y : Int, ¬ Alcanza S 1 y → y % 2 = 1 := by
    intro y hna
    have := no_div S 1 y hna
    rw [Int.pow_one] at this
    omega
  apply Int.not_lt.mp
  intro hlt
  refine solo_impares S 1 (fun z _ ho hz => ?_) hS _ y (Nat.le_refl _) hlt (key y hna) hna
  have h4 := no_alcanza_sigue S 1 z 1 hz
  rw [f_impar S z ho] at h4
  exact key _ h4

theorem cota_H2_par (S : Int) (hR : RetornoEn S 2) (hQ : 0 < Q S 2) (hS1 : S % 2 = 1) (y : Int)
    (hna : ¬ Alcanza S 2 y) : y ≤ S := by
  have hS := S_ge_3 S 2 hR hQ
  obtain ⟨hc1, hA⟩ := c_uno S 2 hR (Nat.le_refl _)
  have hS4 : S % 4 = 3 := by
    obtain ⟨m, hm⟩ := hR.2.1
    have h3 : p S 2 = (2 * c S 1 + S) / 3 := rfl
    rw [h3, hc1] at hm
    have e : (2 : Int) ^ 2 = 4 := by decide
    rw [e] at hm
    omega
  have key : ∀ y : Int, ¬ Alcanza S 2 y → y % 4 ≠ 0 := by
    intro y hna h0
    apply no_div S 2 y hna
    have e : (2 : Int) ^ 2 = 4 := by decide
    rw [e]
    omega
  have himp : ∀ y : Int, y % 2 = 1 → ¬ Alcanza S 2 y → y ≤ S := by
    intro y ho hna
    apply Int.not_lt.mp
    intro hlt
    refine solo_impares S 2 (fun z _ ho hz => ?_) hS _ y (Nat.le_refl _) hlt ho hna
    have h4 := no_alcanza_sigue S 2 z 1 hz
    rw [f_impar S z ho] at h4
    have h5 := key _ h4
    omega
  by_cases ho : y % 2 = 1
  · exact himp y ho hna
  · by_cases hy : y ≤ 0
    · omega
    · have h5 := key y hna
      have h4 := no_alcanza_sigue S 2 y 1 hna
      have e : fit S 1 y = 3 * (y / 2) := by
        show f S y = _
        unfold f
        rw [if_pos (by omega)]
        omega
      rw [e] at h4
      have := himp _ (by omega) h4
      omega

/-! ## 3. s impar, H = 2 o H = 3 -/

/-- La aplicación acelerada como función: G(w) = h(w) + c_v, v = ν₂(h(w)). -/
def G (S w : Int) : Int := (2 * w + S) / 3 + c S (v2 ((2 * w + S) / 3).natAbs)

/-- La misma, sobre los naturales. -/
def GN (S : Int) (n : Nat) : Nat := (G S n).toNat

/-- En W, escribiendo w = S - 1 + 4t, con H = 2 o 3 y s impar solo hay dos tipos de
    flecha: 3t' = 2t o 3t' = 2t + B, con B = ⌊s/4⌋. -/
theorem flecha_t (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : H = 2 ∨ H = 3)
    (hS2 : S % 2 = 0) (t : Int) (hw : 0 < S - 1 + 4 * t)
    (hna : ¬ Alcanza S H (S - 1 + 4 * t)) :
    ∃ t', G S (S - 1 + 4 * t) = S - 1 + 4 * t' ∧ 0 < S - 1 + 4 * t' ∧
      ¬ Alcanza S H (S - 1 + 4 * t') ∧ (3 * t' = 2 * t ∨ 3 * t' = 2 * t + (S + 1) / 4) := by
  obtain ⟨hc1, hA⟩ := c_uno S H hR (by omega)
  have h1 := no_alcanza_sigue S H _ 1 hna
  rw [f_impar S _ (by omega)] at h1
  unfold G
  generalize hx : (2 * (S - 1 + 4 * t) + S) / 3 = x at h1 ⊢
  have hx0 : 0 < x := by omega
  have hnd := no_div S H x h1
  have h4 : x % 4 ≠ 0 := by
    intro h0
    rcases hH with e | e
    · subst e
      apply hnd
      rw [show (2 : Int) ^ 2 = 4 by decide]; omega
    · subst e
      have h8 := S_mod8 S 3 hR (Nat.le_refl _) hS2
      apply hnd
      rw [show (2 : Int) ^ 3 = 8 by decide]
      obtain ⟨z, rfl⟩ : ∃ z, x = 4 * z := ⟨x / 4, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, S = 8 * q + 4 ∨ S = 8 * q + 6 := ⟨S / 8, by omega⟩
      rcases hq with e | e <;> omega
  obtain ⟨u, hu, ho⟩ := v2_int x (by omega)
  generalize v2 x.natAbs = v at hu
  match v, hu with
  | 0, hu =>
    rw [Int.pow_zero, Int.one_mul] at hu
    have e0 : c S 0 = 0 := by rw [c]
    rw [e0]
    refine ⟨(x - (S - 1)) / 4, by omega, by omega, ?_, by omega⟩
    rw [show S - 1 + 4 * ((x - (S - 1)) / 4) = x by omega]
    exact h1
  | 1, hu =>
    rw [Int.pow_one] at hu
    rw [hc1]
    obtain ⟨A, hA3, hA1⟩ : ∃ A, S = 3 * A + 1 ∧ A % 2 = 1 := ⟨S / 3, by omega, by omega⟩
    have eA : S / 3 = A := by omega
    rw [eA]
    obtain ⟨t', ht'⟩ : ∃ t', x + A = S - 1 + 4 * t' := ⟨(x + A - (S - 1)) / 4, by omega⟩
    refine ⟨t', ht', by omega, ?_, by omega⟩
    -- x es par y no múltiplo de 4: x ↦ 3x/2 ↦ x + A
    have h2 := no_alcanza_sigue S H x 2 h1
    have e : fit S 2 x = x + A := by
      show f S (f S x) = _
      have a1 : f S x = 3 * u := by unfold f; rw [if_pos (by omega)]; omega
      rw [a1]
      unfold f
      rw [if_neg (by omega)]
      omega
    rw [e, ht'] at h2
    exact h2
  | v + 2, hu =>
    have e : (2 : Int) ^ (v + 2) * u = 4 * (2 ^ v * u) := by
      rw [Int.pow_succ, Int.pow_succ, show (4 : Int) = 2 * 2 from rfl]; ac_rfl
    rw [e] at hu
    omega

theorem div_tres (m : Nat) : ∀ t : Int, (2 : Int) ^ m ∣ 3 * t → (2 : Int) ^ m ∣ t := by
  induction m with
  | zero => intro t _; exact ⟨t, by rw [Int.pow_zero, Int.one_mul]⟩
  | succ m ih =>
    rintro t ⟨z, hz⟩
    have e : (2 : Int) ^ (m + 1) * z = 2 * (2 ^ m * z) := by rw [Int.pow_succ]; ac_rfl
    rw [e] at hz
    obtain ⟨r, hr⟩ : ∃ r, t = 2 * r := ⟨t / 2, by omega⟩
    obtain ⟨w, hw⟩ := ih r ⟨z, by omega⟩
    refine ⟨w, ?_⟩
    rw [hr, hw, Int.pow_succ]; ac_rfl

/-- La sucesión t_k de las flechas de G, con sus propiedades. -/
theorem sucesion (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : H = 2 ∨ H = 3)
    (hS2 : S % 2 = 0) (n0 : Nat) (t0 : Int) (hn0 : (n0 : Int) = S - 1 + 4 * t0)
    (hw : 0 < S - 1 + 4 * t0) (hna : ¬ Alcanza S H (S - 1 + 4 * t0)) :
    ∃ t : Nat → Int, t 0 = t0 ∧ (∀ k, (orb (GN S) n0 k : Int) = S - 1 + 4 * t k) ∧
      (∀ k, 3 * t (k + 1) = 2 * t k ∨ 3 * t (k + 1) = 2 * t k + (S + 1) / 4) := by
  have inv : ∀ k, ∃ t, (orb (GN S) n0 k : Int) = S - 1 + 4 * t ∧ 0 < S - 1 + 4 * t ∧
      ¬ Alcanza S H (S - 1 + 4 * t) := by
    intro k
    induction k with
    | zero => exact ⟨t0, hn0, hw, hna⟩
    | succ k ih =>
      obtain ⟨t, h1, h2, h3⟩ := ih
      obtain ⟨t', e, h4, h5, _⟩ := flecha_t S hS H hR hH hS2 t h2 h3
      refine ⟨t', ?_, h4, h5⟩
      show ((G S (orb (GN S) n0 k)).toNat : Int) = _
      rw [h1, e]; omega
  refine ⟨fun k => ((orb (GN S) n0 k : Int) - (S - 1)) / 4, ?_, ?_, ?_⟩
  · show ((n0 : Int) - (S - 1)) / 4 = t0
    omega
  · intro k
    obtain ⟨t, h1, _⟩ := inv k
    show _ = S - 1 + 4 * (((orb (GN S) n0 k : Int) - (S - 1)) / 4)
    omega
  · intro k
    obtain ⟨t, h1, h2, h3⟩ := inv k
    obtain ⟨t', e, h4, _, h6⟩ := flecha_t S hS H hR hH hS2 t h2 h3
    have e1 : (orb (GN S) n0 (k + 1) : Int) = S - 1 + 4 * t' := by
      show ((G S (orb (GN S) n0 k)).toNat : Int) = _
      rw [h1, e]; omega
    simp only [h1, e1]
    rw [show (S - 1 + 4 * t' - (S - 1)) / 4 = t' by omega,
      show (S - 1 + 4 * t - (S - 1)) / 4 = t by omega]
    exact h6

/-- **El paso clave.** Con B = 2^e·b, b impar, tras e flechas de G ya se está en el
    ciclo, y ahí t ≤ B. -/
theorem t_e_le (S : Int) (hS : 3 ≤ S)
    (hS2 : S % 2 = 0) (e : Nat) (b : Int) (hB : (S + 1) / 4 = 2 ^ e * b) (hb : b % 2 = 1)
    (n0 : Nat) (t : Nat → Int)
    (horb : ∀ k, (orb (GN S) n0 k : Int) = S - 1 + 4 * t k)
    (hrec : ∀ k, 3 * t (k + 1) = 2 * t k ∨ 3 * t (k + 1) = 2 * t k + (S + 1) / 4) :
    t e ≤ (S + 1) / 4 := by
  -- la sucesión está acotada
  have hbd : ∀ k, t k ≤ max (t 0) ((S + 1) / 4) := by
    intro k
    induction k with
    | zero => omega
    | succ k ih => have := hrec k; omega
  -- luego acaba siendo periódica
  have hc : AcabaEnCiclo (GN S) n0 := by
    rcases dicotomia (GN S) n0 with h | h
    · exact h
    · exfalso
      obtain ⟨K, hK⟩ := h (S - 1 + 4 * max (t 0) ((S + 1) / 4)).toNat
      have h1 := hK K (Nat.le_refl _)
      have h2 := horb K
      have h3 := hbd K
      omega
  obtain ⟨i0, D, hD, hper⟩ := hc
  have hpt : ∀ k, i0 ≤ k → t (k + D) = t k := by
    intro k hk
    have h1 := hper k hk
    have h2 := horb k
    have h3 := horb (k + D)
    omega
  -- divisibilidad por 2^e a partir de e
  have hdiv1 : ∀ k, k ≤ e → (2 : Int) ^ k ∣ t k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨t 0, by rw [Int.pow_zero, Int.one_mul]⟩
    | succ k ih =>
      intro hk
      obtain ⟨z, hz⟩ := ih (by omega)
      apply div_tres
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      have h1 : (2 : Int) ^ (k + 1) ∣ 2 * t k := ⟨z, by rw [hz, Int.pow_succ]; ac_rfl⟩
      have h2 : (2 : Int) ^ (k + 1) ∣ (S + 1) / 4 := by
        rw [hB, hd]
        exact Int.dvd_trans (pow_div (k + 1) d) (Int.dvd_mul_right _ _)
      rcases hrec k with h | h
      · rw [h]; exact h1
      · rw [h]; exact Int.dvd_add h1 h2
  have hdiv : ∀ j, (2 : Int) ^ e ∣ t (e + j) := by
    intro j
    induction j with
    | zero => exact hdiv1 e (Nat.le_refl _)
    | succ j ih =>
      apply div_tres
      have h1 : (2 : Int) ^ e ∣ 2 * t (e + j) := Int.dvd_trans ih (Int.dvd_mul_left _ _)
      have h2 : (2 : Int) ^ e ∣ (S + 1) / 4 := by rw [hB]; exact Int.dvd_mul_right _ _
      rcases hrec (e + j) with h | h
      · rw [show e + (j + 1) = e + j + 1 from rfl, h]; exact h1
      · rw [show e + (j + 1) = e + j + 1 from rfl, h]; exact Int.dvd_add h1 h2
  have h2e : (0 : Int) < 2 ^ e := Int.pow_pos (by decide)
  -- unicidad hacia atrás
  have hback : ∀ i j, t (e + i + 1) = t (e + j + 1) → t (e + i) = t (e + j) := by
    intro i j heq
    obtain ⟨x, hx⟩ := hdiv i
    obtain ⟨y, hy⟩ := hdiv j
    have key : ∀ q : Int, 2 ^ e * (2 * x - 2 * y) = 2 ^ e * q → 2 * x - 2 * y = q :=
      fun q hq => Int.eq_of_mul_eq_mul_left (by omega) hq
    have ex : (2 : Int) ^ e * (2 * x - 2 * y) = 2 * t (e + i) - 2 * t (e + j) := by
      rw [Int.mul_sub, hx, hy]
      congr 1 <;> ac_rfl
    have h1 := hrec (e + i)
    have h2 := hrec (e + j)
    rw [heq] at h1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · omega
    · have := key b (by rw [ex, ← hB]; omega)
      omega
    · have := key (-b) (by rw [ex, Int.mul_neg, ← hB]; omega)
      omega
    · omega
  -- la periodicidad vale desde e
  have hper0 : ∀ n k, i0 ≤ e + k + n → t (e + (k + D)) = t (e + k) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have := hpt (e + k) (by omega)
      rw [← Nat.add_assoc]; exact this
    | succ n ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      apply hback
      rw [show e + (k + D) + 1 = e + (k + 1 + D) by omega]
      exact h1
  have hfin := hper0 i0 0 (by omega)
  -- si t_e > B, los siguientes son menores que t_e
  apply Int.not_lt.mp
  intro hlt
  have hmenor : ∀ j, t (e + (j + 1)) < t e := by
    intro j
    induction j with
    | zero => have := hrec e; show t (e + 1) < t e; omega
    | succ j ih =>
      have := hrec (e + (j + 1))
      show t (e + (j + 1) + 1) < t e
      omega
  have h1 := hmenor (D - 1)
  rw [show D - 1 + 1 = 0 + D by omega, hfin] at h1
  exact absurd h1 (Int.lt_irrefl _)

/-- **Cota con s impar y H = 2 o 3**: 2^(e+1)·y ≤ 3^(e+1)·(2S - 1), con ⌊s/4⌋ = 2^e·b,
    b impar. -/
theorem cota_s_impar (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (hH : H = 2 ∨ H = 3) (hS2 : S % 2 = 0) (e : Nat) (b : Int)
    (hB : (S + 1) / 4 = 2 ^ e * b) (hb : b % 2 = 1) (y : Int) (hy : 0 < y)
    (hna : ¬ Alcanza S H y) : 2 ^ (e + 1) * y ≤ 3 ^ (e + 1) * (2 * S - 1) := by
  have hS := S_ge_3 S H hR hQ
  obtain ⟨k, v, _, _, _, _, hf, hodd⟩ := a_impar_v S H hR y hy hna
  have hc0 := c_nonneg S (by omega) v
  have h1 := no_alcanza_sigue S H y k hna
  rw [hf] at h1
  obtain ⟨k2, w, e2, hW, l1, _⟩ := flecha S hS H hR (by omega) _ (by omega) hodd h1
  have h2 := no_alcanza_sigue S H _ k2 h1
  rw [e2] at h2
  have hw4 := hW.2 hS2
  obtain ⟨t0, rfl⟩ : ∃ t, w = S - 1 + 4 * t := ⟨(w - (S - 1)) / 4, by omega⟩
  obtain ⟨t, ht0, horb, hrec⟩ := sucesion S hS H hR hH hS2 (S - 1 + 4 * t0).toNat t0
    (by omega) (by omega) h2
  have hte := t_e_le S hS hS2 e b hB hb _ t horb hrec
  -- cada flecha hacia atrás multiplica como mucho por 3/2
  have hatras : ∀ j, 2 ^ j * (S - 1 + 4 * t 0) ≤ 3 ^ j * (S - 1 + 4 * t j) := by
    intro j
    induction j with
    | zero => rw [Int.pow_zero, Int.pow_zero]; exact Int.le_refl _
    | succ j ih =>
      have h3 : 2 * (S - 1 + 4 * t j) ≤ 3 * (S - 1 + 4 * t (j + 1)) := by
        have := hrec j; omega
      have h4 := Int.mul_le_mul_of_nonneg_left h3
        (show (0 : Int) ≤ 3 ^ j from Int.le_of_lt (Int.pow_pos (by decide)))
      have a1 : (2 : Int) ^ (j + 1) * (S - 1 + 4 * t 0) = 2 * (2 ^ j * (S - 1 + 4 * t 0)) := by
        rw [Int.pow_succ]; ac_rfl
      have a2 : (3 : Int) ^ (j + 1) * (S - 1 + 4 * t (j + 1))
          = 3 ^ j * (3 * (S - 1 + 4 * t (j + 1))) := by rw [Int.pow_succ]; ac_rfl
      have a3 : (3 : Int) ^ j * (2 * (S - 1 + 4 * t j)) = 2 * (3 ^ j * (S - 1 + 4 * t j)) := by
        ac_rfl
      rw [a1, a2]
      omega
  have h5 := hatras e
  rw [ht0] at h5
  have h3e : (0 : Int) ≤ 3 ^ e := Int.le_of_lt (Int.pow_pos (by decide))
  have h2e : (0 : Int) ≤ 2 ^ e := Int.le_of_lt (Int.pow_pos (by decide))
  have h6 := Int.mul_le_mul_of_nonneg_left (show S - 1 + 4 * t e ≤ 2 * S - 1 by omega) h3e
  have h7 := Int.mul_le_mul_of_nonneg_left (show 2 * y ≤ 3 * (S - 1 + 4 * t0) by omega) h2e
  have a1 : (2 : Int) ^ (e + 1) * y = 2 ^ e * (2 * y) := by rw [Int.pow_succ]; ac_rfl
  have a2 : (3 : Int) ^ (e + 1) * (2 * S - 1) = 3 * (3 ^ e * (2 * S - 1)) := by
    rw [Int.pow_succ]; ac_rfl
  have a3 : (2 : Int) ^ e * (3 * (S - 1 + 4 * t0)) = 3 * (2 ^ e * (S - 1 + 4 * t0)) := by ac_rfl
  rw [a1, a2]
  omega

/-! ## 4. Teoremas finales sobre g_ab -/

/-- **Teorema N12 (excepciones finitas).** Con retorno en H y Q > 0, si H = 1, H = 2, o
    H = 3 con s impar, solo un número finito de semillas acaba en un ciclo. -/
theorem excepciones_finitas (a b H : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hH : H = 1 ∨ H = 2 ∨ (H = 3 ∧ (2 * a + 3 * b) % 2 = 1)) :
    ∃ M, ∀ n, AcabaEnCiclo (g a b) n → n ≤ M := by
  have hS := S_ge_3 _ H hR hQ
  have hred : ∀ M : Int, 0 ≤ M →
      (∀ y : Int, 0 < y → ¬ Alcanza (2 * a + 3 * b - 1) H y → y ≤ M) →
      ∃ M, ∀ n, AcabaEnCiclo (g a b) n → n ≤ M := by
    intro M hM hcota
    refine ⟨M.toNat + 1, fun n hc => ?_⟩
    by_cases hy : 0 < (n : Int) + 2 * a - 1
    · have := hcota _ hy (no_alcanza_de_ciclo a b H n hR hQ hy hc)
      omega
    · omega
  by_cases hpar : (2 * (a : Int) + 3 * b - 1) % 2 = 0
  · rcases hH with e | e
    · subst e
      exact hred _ (by omega) (fun y _ hna => cota_H1 _ hR hQ y hna)
    · have hH' : H = 2 ∨ H = 3 := by omega
      have hA := (c_uno _ H hR (by omega)).2
      obtain ⟨q, hq, ho⟩ := v2_int ((2 * a + 3 * b - 1 + 1 : Int) / 4) (by omega)
      generalize v2 ((2 * a + 3 * b - 1 + 1 : Int) / 4).natAbs = e at hq
      have h3e : (0 : Int) ≤ 3 ^ (e + 1) := Int.le_of_lt (Int.pow_pos (by decide))
      refine hred (3 ^ (e + 1) * (2 * (2 * a + 3 * b - 1) - 1))
        (Int.mul_nonneg h3e (by omega)) (fun y hy hna => ?_)
      have h1 := cota_s_impar _ H hR hQ hH' hpar e q hq ho y hy hna
      have h2 := Int.mul_le_mul_of_nonneg_right
        (show (1 : Int) ≤ 2 ^ (e + 1) from Int.pow_pos (by decide)) (Int.le_of_lt hy)
      omega
  · rcases hH with e | e | e
    · subst e
      exact hred _ (by omega) (fun y _ hna => cota_H1 _ hR hQ y hna)
    · subst e
      exact hred _ (by omega) (fun y _ hna => cota_H2_par _ hR hQ (by omega) y hna)
    · omega

/-- **Todas las cuencas son finitas** en esos casos. -/
theorem cuencas_finitas (a b H n0 : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hH : H = 1 ∨ H = 2 ∨ (H = 3 ∧ (2 * a + 3 * b) % 2 = 1)) (hc : Ciclico a b n0) :
    ¬ CuencaInfinita a b n0 := by
  intro hinf
  obtain ⟨M, hM⟩ := excepciones_finitas a b H hR hQ hH
  obtain ⟨n, hn, k, hk⟩ := hinf M
  obtain ⟨d, hd0, hd⟩ := hc
  have := hM n (ciclo_de_repite (g a b) n k (d + k) (by omega) (by
    rw [← git_orb, ← git_orb, GAB10.git_add, hk, hd]))
  omega

/-- Cota explícita n + 2a - 1 ≤ s - 1 para H = 1, y para H = 2 con s par. -/
theorem cota_explicita (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hH : H = 1 ∨ (H = 2 ∧ (2 * a + 3 * b) % 2 = 0)) (hc : AcabaEnCiclo (g a b) n) :
    (n : Int) + 2 * a - 1 ≤ 2 * a + 3 * b - 1 := by
  have hS := S_ge_3 _ H hR hQ
  by_cases hy : 0 < (n : Int) + 2 * a - 1
  · have hna := no_alcanza_de_ciclo a b H n hR hQ hy hc
    rcases hH with e | ⟨e, h2⟩
    · subst e; exact cota_H1 _ hR hQ _ hna
    · subst e; exact cota_H2_par _ hR hQ (by omega) _ hna
  · omega

/-- Cota explícita con s impar y H = 2 o 3. -/
theorem cota_explicita_impar (a b H n e q : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hH : H = 2 ∨ H = 3) (hs : (2 * a + 3 * b) % 2 = 1)
    (hB : (2 * a + 3 * b) / 4 = 2 ^ e * q) (hq : q % 2 = 1) (hc : AcabaEnCiclo (g a b) n) :
    2 ^ (e + 1) * ((n : Int) + 2 * a - 1) ≤ 3 ^ (e + 1) * (2 * (2 * a + 3 * b - 1) - 1) := by
  have hS := S_ge_3 _ H hR hQ
  by_cases hy : 0 < (n : Int) + 2 * a - 1
  · refine cota_s_impar _ H hR hQ hH (by omega) e q ?_ (by omega) _ hy
      (no_alcanza_de_ciclo a b H n hR hQ hy hc)
    have h1 := congrArg (Nat.cast : Nat → Int) hB
    rw [Int.natCast_mul, Int.natCast_pow] at h1
    have h2 : (2 * a + 3 * b - 1 + 1 : Int) / 4 = (((2 * a + 3 * b) / 4 : Nat) : Int) := by omega
    rw [h2]; exact h1
  · have h2 : (0 : Int) < 2 ^ (e + 1) := Int.pow_pos (by decide)
    have h3 : (0 : Int) < 3 ^ (e + 1) := Int.pow_pos (by decide)
    have h4 := Int.mul_le_mul_of_nonneg_left (show (n : Int) + 2 * a - 1 ≤ 0 by omega) (Int.le_of_lt h2)
    have h5 := Int.mul_nonneg (Int.le_of_lt h3)
      (show (0 : Int) ≤ 2 * (2 * a + 3 * b - 1) - 1 by omega)
    omega

end GAB12

namespace GAB13
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9 GAB10 GAB11

/-! ## 1. Un esquema común: tres subidas impares y retorno en H = 4 -/

/-- Si p_{i+1} es impar, c_{i+1} = p_{i+1} y T_{i+1} = T_i + 1. -/
theorem c_de_impar (S : Int) (i : Nat) (ho : p S (i + 1) % 2 = 1) :
    c S (i + 1) = p S (i + 1) ∧ T S (i + 1) = T S i + 1 := by
  have hnd : ¬ (2 : Int) ^ (i + 1) ∣ p S (i + 1) := by
    rintro ⟨z, hz⟩
    have := pow2_par i z
    omega
  obtain ⟨l, u, _, hp, _, hc, hT⟩ := paso_rec_T S i hnd
  cases l with
  | zero =>
    have e0 : c S 0 = 0 := by rw [c]
    have e1 : T S 0 = 0 := by rw [T]
    rw [e0] at hc
    rw [e1] at hT
    exact ⟨by omega, by omega⟩
  | succ l =>
    have := pow2_par l u
    omega

/-- Datos del esquema: x_i = h^i(0), con x_1, x_2, x_3 impares y x_4 = 16q, q > 0;
    2x_2 + S = 4m + 1 con m impar, y 9m > R = S + 3C. -/
structure Esquema (S x1 x2 x3 q m : Int) : Prop where
  h1 : S / 3 = x1
  h2 : (2 * x1 + S) / 3 = x2
  h3 : (2 * x2 + S) / 3 = x3
  h4 : (2 * x3 + S) / 3 = 16 * q
  o1 : x1 % 2 = 1
  o2 : x2 % 2 = 1
  o3 : x3 % 2 = 1
  hq : 0 < q
  hm : 2 * x2 + S = 4 * m + 1
  om : m % 2 = 1
  hS : S % 2 = 1
  hS3 : 3 ≤ S
  x12 : x1 ≤ x3
  x23 : x2 ≤ x3
  hR : S + 3 * x3 < 9 * m

theorem esquema_retorno (S x1 x2 x3 q m : Int) (e : Esquema S x1 x2 x3 q m) :
    RetornoEn S 4 ∧ Q S 4 = q ∧ P S 4 = 8 ∧ R S 4 < 9 * m := by
  obtain ⟨h1, h2, h3, h4, o1, o2, o3, hq, hm, om, hS, hS3, x12, x23, hR⟩ := e
  have e0 : c S 0 = 0 := by rw [c]
  have t0 : T S 0 = 0 := by rw [T]
  have p1 : p S 1 = x1 := by
    show (2 * c S 0 + S) / 3 = x1
    rw [e0]; omega
  obtain ⟨c1, t1⟩ := c_de_impar S 0 (by rw [p1]; exact o1)
  have c1 : c S 1 = x1 := c1.trans p1
  have p2 : p S 2 = x2 := by show (2 * c S 1 + S) / 3 = x2; rw [c1]; exact h2
  obtain ⟨c2, t2⟩ := c_de_impar S 1 (by rw [p2]; exact o2)
  have c2 : c S 2 = x2 := c2.trans p2
  have p3 : p S 3 = x3 := by show (2 * c S 2 + S) / 3 = x3; rw [c2]; exact h3
  obtain ⟨c3, t3⟩ := c_de_impar S 2 (by rw [p3]; exact o3)
  have c3 : c S 3 = x3 := c3.trans p3
  have p4 : p S 4 = 16 * q := by show (2 * c S 3 + S) / 3 = 16 * q; rw [c3]; exact h4
  have e16 : (2 : Int) ^ 4 = 16 := by decide
  refine ⟨⟨by decide, by rw [p4, e16]; exact Int.dvd_mul_right _ _, fun i hi1 hi2 => ?_⟩,
    ?_, ?_, ?_⟩
  · have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with e | e | e <;> subst e
    · rw [p1, show (2 : Int) ^ 1 = 2 by decide]; omega
    · rw [p2, show (2 : Int) ^ 2 = 4 by decide]; omega
    · rw [p3, show (2 : Int) ^ 3 = 8 by decide]; omega
  · unfold Q; rw [p4, e16]; omega
  · have t1' : T S 1 = T S 0 + 1 := t1
    have t2' : T S 2 = T S 1 + 1 := t2
    have t3' : T S 3 = T S 2 + 1 := t3
    show 4 + (1 + T S 3) = 8
    omega
  · show S + 3 * max (max (max (max 0 (c S 0)) (c S 1)) (c S 2)) (c S 3) < 9 * m
    rw [e0, c1, c2, c3]
    omega

/-- El ciclo 4m → 6m → 9m → 6m + x_1 → 4m + x_2 → 4m. -/
theorem esquema_ciclo (S x1 x2 x3 q m : Int) (e : Esquema S x1 x2 x3 q m) :
    fit S 2 (4 * m) = 9 * m ∧ fit S 3 (9 * m) = 4 * m := by
  obtain ⟨h1, h2, h3, h4, o1, o2, o3, hq, hm, om, hS, hS3, x12, x23, hR⟩ := e
  constructor
  · show f S (f S (4 * m)) = 9 * m
    have a1 : f S (4 * m) = 6 * m := by unfold f; rw [if_pos (by omega)]; omega
    rw [a1]
    unfold f; rw [if_pos (by omega)]; omega
  · show f S (f S (f S (9 * m))) = 4 * m
    have a1 : f S (9 * m) = 6 * m + x1 := by unfold f; rw [if_neg (by omega)]; omega
    have a2 : f S (6 * m + x1) = 4 * m + x2 := by unfold f; rw [if_neg (by omega)]; omega
    rw [a1, a2]
    unfold f; rw [if_neg (by omega)]; omega

/-- Cuenca infinita en g_ab, para toda pareja (a, b) con ese s. -/
theorem esquema_cuenca (a b n0 : Nat) (x1 x2 x3 q m : Int)
    (e : Esquema (2 * a + 3 * b - 1) x1 x2 x3 q m) (hn0 : (n0 : Int) + 2 * a - 1 = 4 * m) :
    Ciclico a b n0 ∧ CuencaInfinita a b n0 := by
  obtain ⟨hR, _, _, h9⟩ := esquema_retorno _ _ _ _ _ _ e
  obtain ⟨c1, c2⟩ := esquema_ciclo _ _ _ _ _ _ e
  have hS := e.hS
  have hS3 := e.hS3
  have om := e.om
  constructor
  · refine ⟨3 + 2, by omega, ?_⟩
    have h1 : fit (2 * a + 3 * b - 1) (3 + 2) ((n0 : Int) + 2 * a - 1) = 4 * m := by
      rw [hn0, fit_add, c1, c2]
    rw [puente_iter] at h1
    omega
  · intro B
    obtain ⟨w, hw, _, hl⟩ := inversas (2 * a + 3 * b - 1) hS3 4 hR (by decide) (9 * m)
      ⟨by omega, fun h => by omega⟩ h9 (B + 2 * a + 1)
    have hl2 := llega_trans _ _ _ _ hl ⟨3, c2⟩
    have hR0 := Cmax_nonneg (2 * a + 3 * b - 1) 4
    unfold R at h9
    have ew : (((w - 2 * a + 1).toNat : Nat) : Int) + 2 * a - 1 = w := by omega
    refine ⟨(w - 2 * a + 1).toNat, by omega, ?_⟩
    rw [← llega_git, ew, hn0]
    exact hl2

/-! ## 2. Las dos progresiones -/

theorem esquema_660 (S k : Int) (hk : 0 ≤ k) (hS : S = 659 + 2592 * k) :
    Esquema S (219 + 864 * k) (365 + 1440 * k) (463 + 1824 * k) (33 + 130 * k)
      (347 + 1368 * k) := by
  subst hS
  constructor <;> omega

theorem esquema_720 (S k : Int) (hk : 0 ≤ k) (hS : S = 719 + 2592 * k) :
    Esquema S (239 + 864 * k) (399 + 1440 * k) (505 + 1824 * k) (36 + 130 * k)
      (379 + 1368 * k) := by
  subst hS
  constructor <;> omega

/-- **Teorema N13-A.** Para todo k y TODA pareja (a, b) con 2a + 3b = 660 + 2592k:
    retorno en H = 4 con Q = 33 + 130k (impar), P = 8, y n0 = 1389 + 5472k - 2a está
    en un ciclo de cuenca infinita. -/
theorem familia_660 (k a b : Nat) (hs : 2 * a + 3 * b = 660 + 2592 * k) :
    RetornoEn (2 * a + 3 * b - 1) 4 ∧ Q (2 * a + 3 * b - 1) 4 = 33 + 130 * k ∧
    P (2 * a + 3 * b - 1) 4 = 8 ∧
    Ciclico a b (1389 + 5472 * k - 2 * a) ∧ CuencaInfinita a b (1389 + 5472 * k - 2 * a) := by
  have e := esquema_660 (2 * a + 3 * b - 1) k (by omega) (by omega)
  obtain ⟨h1, h2, h3, _⟩ := esquema_retorno _ _ _ _ _ _ e
  exact ⟨h1, h2, h3, esquema_cuenca a b _ _ _ _ _ _ e (by omega)⟩

/-- **Teorema N13-B.** Lo mismo con 2a + 3b = 720 + 2592k: Q = 36 + 130k (par) y
    n0 = 1517 + 5472k - 2a. -/
theorem familia_720 (k a b : Nat) (hs : 2 * a + 3 * b = 720 + 2592 * k) :
    RetornoEn (2 * a + 3 * b - 1) 4 ∧ Q (2 * a + 3 * b - 1) 4 = 36 + 130 * k ∧
    P (2 * a + 3 * b - 1) 4 = 8 ∧
    Ciclico a b (1517 + 5472 * k - 2 * a) ∧ CuencaInfinita a b (1517 + 5472 * k - 2 * a) := by
  have e := esquema_720 (2 * a + 3 * b - 1) k (by omega) (by omega)
  obtain ⟨h1, h2, h3, _⟩ := esquema_retorno _ _ _ _ _ _ e
  exact ⟨h1, h2, h3, esquema_cuenca a b _ _ _ _ _ _ e (by omega)⟩

/-- Régimen de la primera progresión: escape de densidad de Banach uno, y toda órbita
    divergente crece al menos como (3/2)^(t/9). -/
theorem regimen_660 (k a b : Nat) (hs : 2 * a + 3 * b = 660 + 2592 * k) :
    BanachUno (fun n => TiendeInf (fun j => git a b j n)) ∧
    ∀ n, TiendeInf (fun j => git a b j n) →
      ∃ k0, ∀ t : Nat, 2 ^ 8 * (3 ^ (t / 9) * 3 ^ 4)
        ≤ 3 ^ 8 * (2 ^ (t / 9) * (git a b (t + k0) n + 2 * a)) := by
  obtain ⟨hR, hQ, hP, _⟩ := familia_660 k a b hs
  refine ⟨escape_banach_uno a b 4 hR (by omega), fun n ht => ?_⟩
  have h1 := exponencial a b 4 n hR (by omega) (by omega) ht
  rw [hP] at h1
  exact h1

/-- Régimen de la segunda: escape de densidad de Banach uno, y toda órbita divergente
    acaba subiendo exactamente 81·(36 + 130k) cada 8 pasos. -/
theorem regimen_720 (k a b : Nat) (hs : 2 * a + 3 * b = 720 + 2592 * k) :
    BanachUno (fun n => TiendeInf (fun j => git a b j n)) ∧
    ∀ n, TiendeInf (fun j => git a b j n) →
      ∃ k0, ∀ j : Nat, git a b (j * 8 + k0) n = git a b k0 n + j * (81 * (36 + 130 * k)) := by
  obtain ⟨hR, hQ, hP, _⟩ := familia_720 k a b hs
  refine ⟨escape_banach_uno a b 4 hR (by omega), fun n ht => ?_⟩
  obtain ⟨k0, h1⟩ := lineal_exacto a b 4 n hR (by omega) (by omega) ht
  refine ⟨k0, fun j => ?_⟩
  have h2 := h1 j
  rw [hP, hQ, show (3 : Int) ^ 4 = 81 by decide] at h2
  apply Int.ofNat.inj
  show ((git a b (j * 8 + k0) n : Nat) : Int) = ((git a b k0 n + j * (81 * (36 + 130 * k)) : Nat) : Int)
  rw [h2, Int.natCast_add, Int.natCast_mul]
  rfl

/-- **Infinitos parámetros** con cuenca infinita, en los dos regímenes. -/
theorem infinitos_parametros (N r : Nat) (hr : r < 2) :
    ∃ a b H n0 : Nat, N < 2 * a + 3 * b ∧ RetornoEn (2 * a + 3 * b - 1) H ∧
      0 < Q (2 * a + 3 * b - 1) H ∧ Q (2 * a + 3 * b - 1) H % 2 = r ∧
      Ciclico a b n0 ∧ CuencaInfinita a b n0 := by
  have h01 : r = 0 ∨ r = 1 := by omega
  rcases h01 with e | e <;> subst e
  · have h := familia_720 N (360 + 1296 * N) 0 (by omega)
    exact ⟨360 + 1296 * N, 0, 4, _, by omega, h.1, by rw [h.2.1]; omega,
      by rw [h.2.1]; omega, h.2.2.2⟩
  · have h := familia_660 N (330 + 1296 * N) 0 (by omega)
    exact ⟨330 + 1296 * N, 0, 4, _, by omega, h.1, by rw [h.2.1]; omega,
      by rw [h.2.1]; omega, h.2.2.2⟩

end GAB13

namespace GAB14
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9 GAB10 GAB11 GAB12

/-! ## 1. El algoritmo -/

/-- Calcula (H, C, P) del retorno con Q > 0, o `none` si no lo hay. `lc` y `lt`
    guardan c_{i-1}, …, c_0 y T_{i-1}, …, T_0; `cm` es el máximo de los c. -/
def retorno (S : Int) : Nat → Nat → List Int → List Nat → Int → Option (Nat × Int × Nat)
  | 0, _, _, _, _ => none
  | k + 1, i, lc, lt, cm =>
    let q := h S (lc.getD 0 0)
    if q % 2 ^ i = 0 then
      (if 0 < q then some (i, cm, i + (1 + lt.getD 0 0)) else none)
    else if 5 ^ i * S < 5 * 6 ^ i then none
    else
      let v := v2 q.natAbs
      let c' := q + lc.getD (i - 1 - v) 0
      let t' := lt.getD (i - 1 - v) 0 + (v + (1 + lt.getD 0 0))
      retorno S k (i + 1) (c' :: lc) (t' :: lt) (max cm c')

/-- Sigue la órbita de x. Da `true` si llega a z. Da `false` si pasa por un múltiplo
    de m3 = 3^H (escapa) o si repite un valor sin haber visto z (cae en otro ciclo).
    `s` es el valor guardado, `lam` los pasos desde entonces (método de Brent). -/
def rastrea (S z m3 : Int) : Nat → Int → Nat → Nat → Int → Bool
  | 0, _, _, _, _ => false
  | k + 1, s, pw, lam, x =>
    if x = z then true
    else if x % m3 = 0 then false
    else if 0 < lam ∧ x = s then false
    else if lam = pw then rastrea S z m3 k x (2 * pw) 1 (f S x)
    else rastrea S z m3 k s pw (lam + 1) (f S x)

/-- Pasos suficientes para decidir desde x. -/
def pasos (S R : Int) (P : Nat) (x : Int) : Nat := (2 ^ P * (2 * R + x + S)).toNat + 1

/-- ¿La órbita de x llega a z? -/
def llegaB (S z : Int) (H : Nat) (R : Int) (P : Nat) (x : Int) : Bool :=
  rastrea S z (3 ^ H) (pasos S R P x) x 1 0 x

/-- ¿Hay testigo w en W con R < w ≤ 3R/2 que llegue a z? -/
def hayTestigo (S z : Int) (H : Nat) (R : Int) (P : Nat) : Bool :=
  (List.range (3 * R / 2 - R).toNat).any fun i =>
    let w := R + 1 + (i : Int)
    decide (w % 2 = 1 ∧ (S % 2 = 0 → w % 4 = (S - 1) % 4)) && llegaB S z H R P w

/-- **Clasificador de cuencas.** `some true`: cuenca infinita. `some false`: finita.
    `none`: no hay retorno con Q > 0, o n0 no está en un ciclo. -/
def cuenca (a b n0 : Nat) : Option Bool :=
  let S : Int := 2 * a + 3 * b - 1
  let z : Int := n0 + 2 * a - 1
  match retorno S (4 * S.toNat) 1 [0] [0] 0 with
  | none => none
  | some (H, C, P) =>
    let R := S + 3 * C
    if llegaB S z H R P (f S z) = true then
      (if 3 ≤ H then some (hayTestigo S z H R P) else some false)
    else none

/-! ## 2. Corrección de `retorno` -/

theorem retorno_ok (S : Int) (k : Nat) : ∀ (i : Nat) (lc : List Int) (lt : List Nat) (cm : Int),
    1 ≤ i →
    (∀ j, j < i → lc.getD (i - 1 - j) 0 = c S j) →
    (∀ j, j < i → lt.getD (i - 1 - j) 0 = T S j) →
    cm = Cmax S i →
    (∀ j, 1 ≤ j → j < i → ¬ (2 : Int) ^ j ∣ p S j) →
    (∀ H, RetornoEn S H → 0 < Q S H → H < i + k) →
    ∀ r, retorno S k i lc lt cm = some r ↔
      ∃ H, RetornoEn S H ∧ 0 < Q S H ∧ r = (H, Cmax S H, P S H) := by
  induction k with
  | zero =>
    intro i lc lt cm _ _ _ _ hnr hb r
    constructor
    · intro hf; exact absurd hf (by simp [retorno])
    · rintro ⟨H, hR, hQ, _⟩
      exact absurd hR.2.1 (hnr H hR.1 (hb H hR hQ))
  | succ k ih =>
    intro i lc lt cm hi hlc hlt hcm hnr hb r
    have hq : h S (lc.getD 0 0) = p S i := by
      have := hlc (i - 1) (by omega)
      rw [show i - 1 - (i - 1) = 0 by omega] at this
      rw [this]; rfl
    have hT0 : lt.getD 0 0 = T S (i - 1) := by
      have := hlt (i - 1) (by omega)
      rw [show i - 1 - (i - 1) = 0 by omega] at this
      exact this
    unfold retorno
    simp only [hq, hT0]
    have h2 : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
    by_cases hd : p S i % 2 ^ i = 0
    · rw [if_pos hd]
      have hdv : (2 : Int) ^ i ∣ p S i := Int.dvd_of_emod_eq_zero hd
      have hR : RetornoEn S i := ⟨hi, hdv, hnr⟩
      have e : 2 ^ i * Q S i = p S i := Int.mul_ediv_cancel' hdv
      have huniq : ∀ H, RetornoEn S H → H = i := by
        intro H hRH
        rcases Nat.lt_trichotomy H i with hlt | heq | hgt
        · exact absurd hRH.2.1 (hnr H hRH.1 hlt)
        · exact heq
        · exact absurd hdv (hRH.2.2 i hi hgt)
      by_cases hp : 0 < p S i
      · rw [if_pos hp]
        constructor
        · intro hr
          have hr := Option.some.inj hr
          exact ⟨i, hR, pos_factor _ _ h2 (by omega), by rw [← hr, hcm]; rfl⟩
        · rintro ⟨H, hRH, _, hr⟩
          have := huniq H hRH
          subst this
          rw [hr, hcm]; rfl
      · rw [if_neg hp]
        constructor
        · intro hf; exact absurd hf (by simp)
        · rintro ⟨H, hRH, hQH, _⟩
          have := huniq H hRH
          subst this
          have := Int.mul_pos h2 hQH
          omega
    · rw [if_neg hd]
      have hnd : ¬ (2 : Int) ^ i ∣ p S i := fun hdv => hd (Int.emod_eq_zero_of_dvd hdv)
      by_cases hs : 5 ^ i * S < 5 * 6 ^ i
      · rw [if_pos hs]
        constructor
        · intro hf; exact absurd hf (by simp)
        · rintro ⟨H, hR, hQ, _⟩
          have hge : i ≤ H := by
            apply Nat.not_lt.mp
            intro hlt
            exact hnr H hR.1 hlt hR.2.1
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
          have a1 := cota_sigue S i d hs
          have a2 := cota_altura S _ hR hQ
          omega
      · rw [if_neg hs]
        obtain ⟨x, rfl⟩ : ∃ x, i = x + 1 := ⟨i - 1, by omega⟩
        have h0 : p S (x + 1) ≠ 0 := fun e => hnd (by rw [e]; exact Int.dvd_zero _)
        obtain ⟨u, hu, _⟩ := v2_int _ h0
        have hlv : v2 (p S (x + 1)).natAbs < x + 1 := by
          apply Nat.not_le.mp
          intro hle
          obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
          apply hnd
          refine ⟨2 ^ d * u, ?_⟩
          rw [← Int.mul_assoc, ← Int.pow_add, ← hd']
          exact hu
        have hp : p S (x + 1) = h S (c S x) := rfl
        have hc : c S (x + 1) = p S (x + 1) + c S (v2 (p S (x + 1)).natAbs) := by
          rw [hp] at hlv ⊢
          rw [c, dif_pos hlv]
        have hT : T S (x + 1) = T S (v2 (p S (x + 1)).natAbs)
            + (v2 (p S (x + 1)).natAbs + (1 + T S x)) := by
          rw [hp] at hlv ⊢
          rw [T, dif_pos hlv]
        have ec : p S (x + 1) + lc.getD (x + 1 - 1 - v2 (p S (x + 1)).natAbs) 0 = c S (x + 1) := by
          rw [hlc _ hlv, hc]
        have et : lt.getD (x + 1 - 1 - v2 (p S (x + 1)).natAbs) 0
            + (v2 (p S (x + 1)).natAbs + (1 + T S (x + 1 - 1))) = T S (x + 1) := by
          rw [hlt _ hlv, hT]; rfl
        rw [ec, et]
        apply ih (x + 1 + 1) _ _ _ (by omega)
        · intro j hj
          by_cases e : j = x + 1
          · subst e
            rw [show x + 1 + 1 - 1 - (x + 1) = 0 by omega]; rfl
          · rw [show x + 1 + 1 - 1 - j = (x + 1 - 1 - j) + 1 by omega]
            exact hlc j (by omega)
        · intro j hj
          by_cases e : j = x + 1
          · subst e
            rw [show x + 1 + 1 - 1 - (x + 1) = 0 by omega]; rfl
          · rw [show x + 1 + 1 - 1 - j = (x + 1 - 1 - j) + 1 by omega]
            exact hlt j (by omega)
        · rw [hcm]; rfl
        · intro j h1 hj
          by_cases e : j = x + 1
          · rw [e]; exact hnd
          · exact hnr j h1 (by omega)
        · intro H hR hQ
          have := hb H hR hQ
          omega

theorem retorno_correcto (S : Int) (r : Nat × Int × Nat) :
    retorno S (4 * S.toNat) 1 [0] [0] 0 = some r ↔
      ∃ H, RetornoEn S H ∧ 0 < Q S H ∧ r = (H, Cmax S H, P S H) := by
  have e0 : c S 0 = 0 := by rw [c]
  have t0 : T S 0 = 0 := by rw [T]
  apply retorno_ok S _ 1 [0] [0] 0 (Nat.le_refl _)
  · intro j hj
    have : j = 0 := by omega
    subst this; rw [e0]; rfl
  · intro j hj
    have : j = 0 := by omega
    subst this; rw [t0]; rfl
  · show (0 : Int) = max 0 (c S 0)
    rw [e0]; rfl
  · intro j h1 h2; omega
  · intro H hR hQ
    have := altura_lt S H hR hQ
    omega

/-! ## 3. Terminación: los valores están acotados y no hay repeticiones -/

/-- Principio del palomar. -/
theorem palomar (M : Nat) : ∀ (u : Nat → Nat) (k : Nat), (∀ i, i ≤ k → u i ≤ M) →
    (∀ i j, i < j → j ≤ k → u i ≠ u j) → k ≤ M := by
  induction M with
  | zero =>
    intro u k h1 h2
    apply Nat.not_lt.mp
    intro hk
    have a := h1 0 (by omega)
    have b := h1 1 (by omega)
    exact h2 0 1 (by omega) (by omega) (by omega)
  | succ M ih =>
    intro u k h1 h2
    by_cases hx : ∃ i0, i0 ≤ k ∧ u i0 = M + 1
    · obtain ⟨i0, hi0, e0⟩ := hx
      by_cases hk0 : k = 0
      · omega
      · have := ih (fun i => if i < i0 then u i else u (i + 1)) (k - 1)
          (fun i hi => by
            show (if i < i0 then u i else u (i + 1)) ≤ M
            split
            · have a := h1 i (by omega)
              have b := h2 i i0 (by omega) hi0
              omega
            · have a := h1 (i + 1) (by omega)
              have b := h2 i0 (i + 1) (by omega) (by omega)
              omega)
          (fun i j hij hj => by
            show (if i < i0 then u i else u (i + 1)) ≠ (if j < i0 then u j else u (j + 1))
            split <;> split
            · exact h2 i j hij (by omega)
            · exact h2 i (j + 1) (by omega) (by omega)
            · omega
            · exact h2 (i + 1) (j + 1) (by omega) (by omega))
        omega
    · have := ih u k (fun i hi => by
        have a := h1 i hi
        have b : u i ≠ M + 1 := fun e => hx ⟨i, hi, e⟩
        omega) h2
      omega

/-- Si la órbita de x llega a z y sus valores son ≤ M, llega en M pasos o menos. -/
theorem llega_pronto (S x z : Int) (M : Nat) (hM : ∀ t, 0 < fit S t x ∧ fit S t x ≤ M)
    (hl : Llega S x z) : ∃ k, k ≤ M ∧ fit S k x = z := by
  obtain ⟨k, hk⟩ := hl
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hr : ∃ i j, i < j ∧ j ≤ k ∧ fit S i x = fit S j x
    · obtain ⟨i, j, hij, hj, e⟩ := hr
      refine ih (k - j + i) (by omega) ?_
      rw [fit_add, e, ← fit_add, show k - j + j = k by omega]
      exact hk
    · refine ⟨k, palomar M (fun t => (fit S t x).toNat) k (fun i _ => ?_) (fun i j hij hj e => ?_), hk⟩
      · have := hM i; show (fit S i x).toNat ≤ M; omega
      · apply hr
        have a := hM i
        have b := hM j
        have e : (fit S i x).toNat = (fit S j x).toNat := e
        exact ⟨i, j, hij, hj, by omega⟩

theorem T_crece (S : Int) (H : Nat) (hR : RetornoEn S H) (d : Nat) :
    ∀ v, v + d < H → T S v + d ≤ T S (v + d) := by
  induction d with
  | zero => intro v _; exact Nat.le_refl _
  | succ d ih =>
    intro v hv
    have h1 := ih v (by omega)
    obtain ⟨l, u, _, _, _, _, hT⟩ := paso_rec_T S (v + d) (hR.2.2 (v + d + 1) (by omega) (by omega))
    show T S v + (d + 1) ≤ T S (v + d + 1)
    omega

/-- `tramo` de N10 con duración a lo sumo P. -/
theorem tramo_P (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (y : Int) (hy : 0 < y)
    (hna : ¬ Alcanza S H y) :
    ∃ k y', 1 ≤ k ∧ k ≤ P S H ∧ fit S k y = y' ∧ 0 < y' ∧
      y' ≤ (2 * (y + Cmax S H) + S) / 3 := by
  have hnd := no_div S H y hna
  obtain ⟨u, hu, ho⟩ := v2_int y (by omega)
  generalize v2 y.natAbs = v at hu
  have hv : v < H := by
    apply Nat.not_le.mp
    intro hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hnd (by rw [hu]; exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _))
  have hc0 := c_nonneg S (by omega) v
  have hcC := c_le_Cmax S H v hv
  have hw : (c S v + y) % 2 = 1 := by
    cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar S H hR.2.2 (v + 1) (by omega) hv
      have := pow2_par v u
      omega
  have hTP : T S v + v + 1 ≤ P S H := by
    have h1 := T_crece S H hR (H - 1 - v) v (by omega)
    rw [show v + (H - 1 - v) = H - 1 by omega] at h1
    unfold P
    omega
  refine ⟨1 + (T S v + v), (2 * (c S v + y) + S) / 3, by omega, by omega, ?_, by omega, by omega⟩
  have e : fit S (T S v + v) y = c S v + y := by
    have h1 : fit S v y = 3 ^ v * u := by
      have := bajada S v u
      rw [← hu] at this
      exact this
    rw [fit_add, h1, copia_T S H hR.2.2 v hv u ho, ← hu]
  rw [fit_add, e]
  exact f_impar S _ hw

/-- Todos los valores de una órbita que no escapa son ≤ 2^P·(B + S), si y ≤ B y
    B ≥ S + 2C. -/
theorem cota_orbita (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (B : Int)
    (hB : S + 2 * Cmax S H ≤ B) (t : Nat) : ∀ y : Int, 0 < y → y ≤ B → ¬ Alcanza S H y →
    fit S t y ≤ 2 ^ P S H * (B + S) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro y hy hyB hna
    obtain ⟨k, y', hk1, hkP, e, hp, hle⟩ := tramo_P S hS H hR y hy hna
    by_cases ht : t < k
    · have h1 := (sube_max S (by omega) y (by omega) t).2
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t ≤ P S H by omega)
      have h2t : (0 : Int) ≤ 2 ^ t := Int.le_of_lt (Int.pow_pos (by decide))
      have h2 := Int.mul_le_mul_of_nonneg_left (show y + S ≤ B + S by omega) h2t
      have h3 := Int.mul_le_mul_of_nonneg_right
        (show (1 : Int) ≤ 2 ^ d from Int.pow_pos (by decide))
        (Int.mul_nonneg h2t (show 0 ≤ B + S by omega))
      have e1 : (2 : Int) ^ d * (2 ^ t * (B + S)) = 2 ^ P S H * (B + S) := by
        rw [hd, Int.pow_add]; ac_rfl
      rw [e1] at h3
      omega
    · have h1 := ih (t - k) (by omega) y' hp (by omega)
        (by rw [← e]; exact no_alcanza_sigue S H y k hna)
      rw [← e, ← fit_add, show t - k + k = t by omega] at h1
      exact h1

/-! ## 4. Corrección de `rastrea` -/

theorem rastrea_sano (S z m3 : Int) (k : Nat) : ∀ s pw lam x,
    rastrea S z m3 k s pw lam x = true → Llega S x z := by
  induction k with
  | zero => intro s pw lam x hf; exact absurd hf (by simp [rastrea])
  | succ k ih =>
    intro s pw lam x hf
    unfold rastrea at hf
    have sig : Llega S (f S x) z → Llega S x z := fun hl => llega_trans S _ _ _ ⟨1, rfl⟩ hl
    by_cases h1 : x = z
    · exact ⟨0, h1⟩
    · rw [if_neg h1] at hf
      by_cases h2 : x % m3 = 0
      · rw [if_pos h2] at hf; exact absurd hf (by simp)
      · rw [if_neg h2] at hf
        by_cases h3 : 0 < lam ∧ x = s
        · rw [if_pos h3] at hf; exact absurd hf (by simp)
        · rw [if_neg h3] at hf
          by_cases h4 : lam = pw
          · rw [if_pos h4] at hf; exact sig (ih _ _ _ _ hf)
          · rw [if_neg h4] at hf; exact sig (ih _ _ _ _ hf)

theorem rastrea_completo (S z : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (d : Nat) (hd0 : 0 < d) (hd : fit S d z = z) (k : Nat) : ∀ s pw lam x, 0 < x →
    fit S lam s = x → (∀ i, i < lam → fit S i s ≠ z) →
    (∃ j, j < k ∧ fit S j x = z) → rastrea S z (3 ^ H) k s pw lam x = true := by
  have hS := S_ge_3 S H hR hQ
  induction k with
  | zero => rintro s pw lam x _ _ _ ⟨j, hj, _⟩; omega
  | succ k ih =>
    rintro s pw lam x hx hinv hnz ⟨j, hj, hjz⟩
    unfold rastrea
    by_cases h1 : x = z
    · rw [if_pos h1]
    · rw [if_neg h1]
      have h2 : ¬ x % 3 ^ H = 0 := by
        intro h0
        exact no_alcanza S H hR hQ x z hx d hd0 hd ⟨j, hjz⟩ ⟨0, Int.dvd_of_emod_eq_zero h0⟩
      rw [if_neg h2]
      have h3 : ¬ (0 < lam ∧ x = s) := by
        rintro ⟨hl, hxs⟩
        -- s es periódico de periodo lam y z no está en esa vuelta
        have hper : fit S lam s = s := by rw [hinv, hxs]
        have e : fit S j s = fit S (j % lam) s := by
          have hdm : j = j % lam + j / lam * lam := by
            have := Nat.div_add_mod j lam
            rw [Nat.mul_comm] at this
            omega
          have h5 := fit_add S (j % lam) (j / lam * lam) s
          rw [← hdm, fit_vueltas S s lam hper] at h5
          exact h5
        rw [hxs, e] at hjz
        exact hnz _ (Nat.mod_lt _ hl) hjz
      rw [if_neg h3]
      have hj0 : j ≠ 0 := by
        intro e; subst e; exact h1 hjz
      have hnext : ∃ i, i < k ∧ fit S i (f S x) = z := by
        refine ⟨j - 1, by omega, ?_⟩
        show fit S (j - 1) (fit S 1 x) = z
        rw [← fit_add, show j - 1 + 1 = j by omega]
        exact hjz
      have hfx := f_pos S x (by omega) hx
      by_cases h4 : lam = pw
      · rw [if_pos h4]
        refine ih _ _ _ _ hfx rfl (fun i hi => ?_) hnext
        have : i = 0 := by omega
        subst this
        exact h1
      · rw [if_neg h4]
        refine ih _ _ _ _ hfx ?_ (fun i hi => ?_) hnext
        · show f S (fit S lam s) = f S x; rw [hinv]
        · by_cases hil : i = lam
          · subst hil; rw [hinv]; exact h1
          · exact hnz i (by omega)

/-- **`llegaB` decide si x llega al ciclo de z**, para todo x > 0. -/
theorem llegaB_ok (S z : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (hz : ∃ d, 0 < d ∧ fit S d z = z) (x : Int) (hx : 0 < x) :
    llegaB S z H (R S H) (P S H) x = true ↔ Llega S x z := by
  have hS := S_ge_3 S H hR hQ
  constructor
  · exact rastrea_sano S z _ _ _ _ _ _
  · intro hl
    obtain ⟨d, hd0, hd⟩ := hz
    have hna := no_alcanza S H hR hQ x z hx d hd0 hd hl
    have hC := Cmax_nonneg S H
    have hR0 : R S H = S + 3 * Cmax S H := rfl
    have hbd := fun t => cota_orbita S hS H hR (2 * R S H + x) (by omega) t x hx (by omega) hna
    have hp := fun t => fit_pos S (by omega) x hx t
    have h0 := hbd 0
    have h1 := hp 0
    obtain ⟨j, hj, hjz⟩ := llega_pronto S x z (2 ^ P S H * (2 * R S H + x + S)).toNat
      (fun t => ⟨hp t, by have := hbd t; omega⟩) hl
    exact rastrea_completo S z H hR hQ d hd0 hd _ _ _ _ _ hx rfl (fun i hi => by omega)
      ⟨j, by unfold pasos; omega, hjz⟩

theorem hayTestigo_ok (S z : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (hz : ∃ d, 0 < d ∧ fit S d z = z) :
    hayTestigo S z H (R S H) (P S H) = true ↔
      ∃ w, EnW S w ∧ R S H < w ∧ 2 * w ≤ 3 * R S H ∧ Llega S w z := by
  have hS := S_ge_3 S H hR hQ
  have hC := Cmax_nonneg S H
  have hR0 : R S H = S + 3 * Cmax S H := rfl
  unfold hayTestigo
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hb⟩
    rw [List.mem_range] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact ⟨R S H + 1 + i, hb.1, by omega, by omega,
      (llegaB_ok S z H hR hQ hz _ (by omega)).mp hb.2⟩
  · rintro ⟨w, hW, h1, h2, hl⟩
    refine ⟨(w - R S H - 1).toNat, List.mem_range.mpr (by omega), ?_⟩
    have e : R S H + 1 + (((w - R S H - 1).toNat : Nat) : Int) = w := by omega
    simp only [e, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hW, (llegaB_ok S z H hR hQ hz w (by omega)).mpr hl⟩

/-! ## 5. Corrección del clasificador -/

/-- La prueba de "n0 está en un ciclo". -/
theorem ciclico_ok (a b H n0 : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    llegaB (2 * a + 3 * b - 1) (n0 + 2 * a - 1) H (R (2 * a + 3 * b - 1) H)
      (P (2 * a + 3 * b - 1) H) (f (2 * a + 3 * b - 1) (n0 + 2 * a - 1)) = true ↔
    Ciclico a b n0 := by
  have hS := S_ge_3 _ H hR hQ
  have conv : ∀ d, fit (2 * a + 3 * b - 1) d ((n0 : Int) + 2 * a - 1) = (n0 : Int) + 2 * a - 1 ↔
      git a b d n0 = n0 := by
    intro d; rw [puente_iter]; omega
  constructor
  · intro hb
    obtain ⟨k, hk⟩ := rastrea_sano _ _ _ _ _ _ _ _ hb
    refine ⟨k + 1, by omega, (conv _).mp ?_⟩
    rw [fit_add]; exact hk
  · rintro ⟨d, hd0, hd⟩
    have hz := (conv d).mpr hd
    have hl : Llega (2 * a + 3 * b - 1) (f (2 * a + 3 * b - 1) ((n0 : Int) + 2 * a - 1))
        ((n0 : Int) + 2 * a - 1) := by
      refine ⟨d - 1, ?_⟩
      show fit _ (d - 1) (fit _ 1 _) = _
      rw [← fit_add, show d - 1 + 1 = d by omega]
      exact hz
    by_cases hy : 0 < (n0 : Int) + 2 * a - 1
    · exact (llegaB_ok _ _ H hR hQ ⟨d, hd0, hz⟩ _ (f_pos _ _ (by omega) hy)).mpr hl
    · by_cases h0 : (n0 : Int) + 2 * a - 1 = 0
      · rw [h0]
        have e : f (2 * a + 3 * b - 1) 0 = 0 := by unfold f; simp
        rw [e]
        unfold llegaB pasos rastrea
        simp
      · -- y = -1: tras un paso es positivo y no puede volver
        exfalso
        have hf : 0 < f (2 * a + 3 * b - 1) ((n0 : Int) + 2 * a - 1) := by
          unfold f; rw [if_neg (by omega)]; omega
        obtain ⟨k, hk⟩ := hl
        have := fit_pos (2 * a + 3 * b - 1) (by omega) _ hf k
        omega

theorem testigo_git (a b H n0 : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H) (hc : Ciclico a b n0) :
    (∃ w, EnW (2 * a + 3 * b - 1) w ∧ R (2 * a + 3 * b - 1) H < w ∧
      2 * w ≤ 3 * R (2 * a + 3 * b - 1) H ∧
      Llega (2 * a + 3 * b - 1) w ((n0 : Int) + 2 * a - 1)) ↔ CuencaInfinita a b n0 := by
  have hS := S_ge_3 _ H hR hQ
  rw [criterio_testigo a b H n0 hR hQ hH hc]
  have hC := Cmax_nonneg (2 * a + 3 * b - 1) H
  have hR0 : R (2 * a + 3 * b - 1) H = 2 * a + 3 * b - 1 + 3 * Cmax (2 * a + 3 * b - 1) H := rfl
  constructor
  · rintro ⟨w, h1, h2, h3, h4⟩
    have e : (((w - 2 * a + 1).toNat : Nat) : Int) + 2 * a - 1 = w := by omega
    refine ⟨(w - 2 * a + 1).toNat, ?_, ?_, ?_, ?_⟩
    · rw [← llega_git, e]; exact h4
    · rw [e]; exact h1
    · rw [e]; exact h2
    · rw [e]; exact h3
  · rintro ⟨n, h1, h2, h3, h4⟩
    exact ⟨(n : Int) + 2 * a - 1, h2, h3, h4, (llega_git a b n n0).mpr h1⟩

/-- Valor del clasificador, caso a caso. -/
theorem cuenca_valor (a b n0 : Nat) (v : Bool) : cuenca a b n0 = some v ↔
    ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H ∧ Ciclico a b n0 ∧
      (v = true ↔ CuencaInfinita a b n0) := by
  have hret := retorno_correcto (2 * a + 3 * b - 1)
  unfold cuenca
  cases hr : retorno (2 * a + 3 * b - 1) (4 * (2 * a + 3 * b - 1 : Int).toNat) 1 [0] [0] 0 with
  | none =>
    simp only [hr]
    constructor
    · intro hf; exact absurd hf (by simp)
    · rintro ⟨H, hR, hQ, _⟩
      rw [(hret _).mpr ⟨H, hR, hQ, rfl⟩] at hr
      exact absurd hr (by simp)
  | some r =>
    obtain ⟨H, hR, hQ, e⟩ := (hret r).mp hr
    subst e
    simp only [hr]
    have hcic := ciclico_ok a b H n0 hR hQ
    have huniq : ∀ H', RetornoEn (2 * a + 3 * b - 1) H' → H' = H := by
      intro H' hR'
      rcases Nat.lt_trichotomy H' H with h1 | h1 | h1
      · exact absurd hR'.2.1 (hR.2.2 H' hR'.1 h1)
      · exact h1
      · exact absurd hR.2.1 (hR'.2.2 H hR.1 h1)
    change (if llegaB (2 * a + 3 * b - 1) (n0 + 2 * a - 1) H (R (2 * a + 3 * b - 1) H)
      (P (2 * a + 3 * b - 1) H) (f (2 * a + 3 * b - 1) (n0 + 2 * a - 1)) = true then
      (if 3 ≤ H then some (hayTestigo (2 * a + 3 * b - 1) (n0 + 2 * a - 1) H
        (R (2 * a + 3 * b - 1) H) (P (2 * a + 3 * b - 1) H)) else some false) else none)
      = some v ↔ _
    by_cases hc : Ciclico a b n0
    · rw [if_pos (hcic.mpr hc)]
      have hz : ∃ d, 0 < d ∧ fit (2 * a + 3 * b - 1) d ((n0 : Int) + 2 * a - 1)
          = (n0 : Int) + 2 * a - 1 := by
        obtain ⟨d, hd0, hd⟩ := hc
        exact ⟨d, hd0, by rw [puente_iter, hd]⟩
      -- el booleano calculado es correcto
      have key : ∀ x : Bool, (x = true ↔ CuencaInfinita a b n0) →
          (some x = some v ↔ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧
            0 < Q (2 * a + 3 * b - 1) H ∧ Ciclico a b n0 ∧
            (v = true ↔ CuencaInfinita a b n0)) := by
        intro x hx
        constructor
        · intro e
          have e := Option.some.inj e
          subst e
          exact ⟨H, hR, hQ, hc, hx⟩
        · rintro ⟨_, _, _, _, hv⟩
          have : x = v := by
            cases x <;> cases v
            · rfl
            · exact absurd (hx.mpr (hv.mp rfl)) (by simp)
            · exact absurd (hv.mpr (hx.mp rfl)) (by simp)
            · rfl
          rw [this]
      by_cases hH : 3 ≤ H
      · rw [if_pos hH]
        exact key _ ((hayTestigo_ok _ _ H hR hQ hz).trans (testigo_git a b H n0 hR hQ hH hc))
      · rw [if_neg hH]
        apply key
        have hfin := cuencas_finitas a b H n0 hR hQ (by have := hR.1; omega) hc
        exact ⟨fun e => absurd e (by simp), fun h => absurd h hfin⟩
    · rw [if_neg (fun h => hc (hcic.mp h))]
      constructor
      · intro hf; exact absurd hf (by simp)
      · rintro ⟨_, _, _, h, _⟩; exact absurd h hc

/-- **Teorema N14.** `cuenca a b n0` siempre termina y:
    · da `some true` si y solo si hay retorno con Q > 0, n0 está en un ciclo y su
      cuenca es infinita;
    · da `some false` si y solo si lo mismo con cuenca finita;
    · da `none` si y solo si no hay retorno con Q > 0 o n0 no está en un ciclo. -/
theorem cuenca_correcta (a b n0 : Nat) :
    (cuenca a b n0 = some true ↔
      (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        Ciclico a b n0 ∧ CuencaInfinita a b n0) ∧
    (cuenca a b n0 = some false ↔
      (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        Ciclico a b n0 ∧ ¬ CuencaInfinita a b n0) ∧
    (cuenca a b n0 = none ↔
      ¬ ((∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        Ciclico a b n0)) := by
  have ht : cuenca a b n0 = some true ↔
      (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        Ciclico a b n0 ∧ CuencaInfinita a b n0 := by
    rw [cuenca_valor]
    constructor
    · rintro ⟨H, h1, h2, h3, h4⟩; exact ⟨⟨H, h1, h2⟩, h3, h4.mp rfl⟩
    · rintro ⟨⟨H, h1, h2⟩, h3, h4⟩; exact ⟨H, h1, h2, h3, fun _ => h4, fun _ => rfl⟩
  have hf : cuenca a b n0 = some false ↔
      (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H) ∧
        Ciclico a b n0 ∧ ¬ CuencaInfinita a b n0 := by
    rw [cuenca_valor]
    constructor
    · rintro ⟨H, h1, h2, h3, h4⟩
      exact ⟨⟨H, h1, h2⟩, h3, fun h => absurd (h4.mpr h) (by simp)⟩
    · rintro ⟨⟨H, h1, h2⟩, h3, h4⟩
      exact ⟨H, h1, h2, h3, fun e => absurd e (by simp), fun h => absurd h h4⟩
  refine ⟨ht, hf, ?_⟩
  constructor
  · rintro hn ⟨h1, h2⟩
    by_cases hi : CuencaInfinita a b n0
    · rw [ht.mpr ⟨h1, h2, hi⟩] at hn; exact absurd hn (by simp)
    · rw [hf.mpr ⟨h1, h2, hi⟩] at hn; exact absurd hn (by simp)
  · intro hno
    cases hv : cuenca a b n0 with
    | none => rfl
    | some v =>
      exfalso
      cases v
      · exact hno ⟨(hf.mp hv).1, (hf.mp hv).2.1⟩
      · exact hno ⟨(ht.mp hv).1, (ht.mp hv).2.1⟩

end GAB14

namespace GAB15
open GAB4 GAB5 GAB6 GAB7 GAB8 GAB9 GAB10 GAB11 GAB12 GAB14

/-! ## 1. Sin testigo, y ≤ 3R/2 -/

/-- **Cota fuerte sin testigo** (R2, página 4): toda la cuenca cumple 2y ≤ 3R. -/
theorem cuenca_acotada_fuerte (a b H n0 : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 2 ≤ H)
    (hc : Ciclico a b n0)
    (hno : ¬ ∃ n : Nat, (∃ k, git a b k n = n0) ∧
      EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ∧
      R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 ∧
      2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H) :
    ∀ n k, git a b k n = n0 → 2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H := by
  intro n k hk
  have hS := S_ge_3 _ H hR hQ
  have hC := Cmax_nonneg (2 * a + 3 * b - 1) H
  have hR0 : R (2 * a + 3 * b - 1) H = 2 * a + 3 * b - 1 + 3 * Cmax (2 * a + 3 * b - 1) H := rfl
  by_cases hy : 0 < (n : Int) + 2 * a - 1
  · obtain ⟨d, hd0, hd⟩ := hc
    have hz : fit (2 * a + 3 * b - 1) d ((n0 : Int) + 2 * a - 1) = (n0 : Int) + 2 * a - 1 := by
      rw [puente_iter, hd]
    have hl := (llega_git a b n n0).mpr ⟨k, hk⟩
    have hna := no_alcanza _ H hR hQ _ _ hy d hd0 hz hl
    obtain ⟨k1, v, _, _, _, _, hf, hodd⟩ := a_impar_v _ H hR _ hy hna
    have hc0 := c_nonneg (2 * a + 3 * b - 1) (by omega) v
    have hl1 := sigue_llegando _ _ _ d hd0 hz hl k1
    rw [hf] at hl1
    have hna1 := no_alcanza _ H hR hQ _ _ (by omega) d hd0 hz hl1
    obtain ⟨k2, w, e, hW, l1, _⟩ := flecha _ hS H hR hH _ (by omega) hodd hna1
    have hl2 := sigue_llegando _ _ _ d hd0 hz hl1 k2
    rw [e] at hl2
    by_cases hw : w ≤ R (2 * a + 3 * b - 1) H
    · omega
    · exfalso
      obtain ⟨w', h1, h2, h3, h4⟩ :=
        baja_a_testigo _ H hR hQ hH _ d hd0 hz _ w (Nat.le_refl _) hW (by omega) hl2
      have e : (((w' - 2 * a + 1).toNat : Nat) : Int) + 2 * a - 1 = w' := by omega
      refine hno ⟨(w' - 2 * a + 1).toNat, ?_, ?_, ?_, ?_⟩
      · rw [← llega_git, e]; exact h4
      · rw [e]; exact h1
      · rw [e]; exact h2
      · rw [e]; exact h3
  · omega

/-- Forma directa: una cuenca finita con H ≥ 3 cumple 2y ≤ 3R. -/
theorem cuenca_finita_cota (a b H n0 : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H)
    (hc : Ciclico a b n0) (hfin : ¬ CuencaInfinita a b n0) :
    ∀ n k, git a b k n = n0 → 2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H :=
  cuenca_acotada_fuerte a b H n0 hR hQ (by omega) hc
    (fun h => hfin ((criterio_testigo a b H n0 hR hQ hH hc).mpr h))

/-- Consecuencia de N12 señalada por Dodo: n ≤ 3b. -/
theorem cota_3b (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (hH : H = 1 ∨ (H = 2 ∧ (2 * a + 3 * b) % 2 = 0)) (hc : AcabaEnCiclo (g a b) n) :
    n ≤ 3 * b := by
  have := cota_explicita a b H n hR hQ hH hc
  omega

/-! ## 2. Cuántas semillas tiene, como mínimo, una cuenca infinita -/

/-- `inversa` de N11 con el control de tamaño: w < w' ≤ (3w + 2)/2. -/
theorem inversa_cota (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (hH : 3 ≤ H)
    (w : Int) (hw : EnW S w) (hwR : R S H < w) :
    ∃ w', w < w' ∧ 2 * w' ≤ 3 * w + 2 ∧ EnW S w' ∧ Llega S w' w := by
  obtain ⟨ho, h4⟩ := hw
  obtain ⟨hc1, hA⟩ := c_uno S H hR (by omega)
  have hC1 := c_le_Cmax S H 1 (by omega)
  unfold R at hwR
  by_cases hS2 : S % 2 = 0
  · have h8 := S_mod8 S H hR hH hS2
    have h4 := h4 hS2
    obtain ⟨t, rfl⟩ : ∃ t, w = S - 1 + 4 * t := ⟨(w - (S - 1)) / 4, by omega⟩
    by_cases ht : t % 2 = 0
    · refine ⟨S - 1 + 6 * t, by omega, by omega, ⟨by omega, fun _ => by omega⟩, 1, ?_⟩
      change f S (S - 1 + 6 * t) = S - 1 + 4 * t
      unfold f
      rw [if_neg (by omega)]
      omega
    · obtain ⟨B, hB, hB1⟩ : ∃ B, (S = 4 * B ∨ S = 4 * B + 2) ∧ B % 2 = 1 :=
        ⟨S / 4, by omega, by omega⟩
      obtain ⟨A, hA3, hA1⟩ : ∃ A, S = 3 * A + 1 ∧ A % 2 = 1 := ⟨S / 3, by omega, by omega⟩
      have hAC : A ≤ Cmax S H := by omega
      refine ⟨S - 1 + 6 * t - 2 * B, by omega, by omega, ⟨by omega, fun _ => by omega⟩, 3, ?_⟩
      change f S (f S (f S (S - 1 + 6 * t - 2 * B))) = S - 1 + 4 * t
      have a1 : f S (S - 1 + 6 * t - 2 * B) = S - 1 + 4 * t - A := by
        unfold f; rw [if_neg (by omega)]; omega
      obtain ⟨x, hx⟩ : ∃ x, S - 1 + 4 * t - A = 2 * x := ⟨(S - 1 + 4 * t - A) / 2, by omega⟩
      have a2 : f S (2 * x) = 3 * x := by
        unfold f; rw [if_pos (by omega)]; omega
      have a3 : f S (3 * x) = S - 1 + 4 * t := by
        unfold f; rw [if_neg (by omega)]; omega
      rw [a1, hx, a2, a3]
  · have hS1 : S % 2 = 1 := by omega
    obtain ⟨t, rfl⟩ : ∃ t, w = S + 2 * t := ⟨(w - S) / 2, by omega⟩
    refine ⟨S + 2 * ((3 * t + 1) / 2), by omega, by omega,
      ⟨by omega, fun e => absurd e hS2⟩, 1, ?_⟩
    change f S (S + 2 * ((3 * t + 1) / 2)) = S + 2 * t
    unfold f
    rw [if_neg (by omega)]
    omega

theorem cuenta_uno (Pr : Nat → Prop) (h0 : Pr 0) (n : Nat) (hn : 0 < n) : 1 ≤ cuenta Pr n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [cuenta_add, cuenta_total Pr 1 (fun k hk => by
    have : k = 0 := by omega
    subst this; exact h0)]
  omega

/-- Desde w en W, w > R, hay al menos K + 1 semillas de la cuenca en [n(w), X), si
    (3/2)^K·(w + 2) ≤ Y + 2, donde Y = X + 2a - 2 es el mayor y admitido. -/
theorem cadena (a b H n0 X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hS : (3 : Int) ≤ 2 * a + 3 * b - 1) (hH : 3 ≤ H)
    (K : Nat) : ∀ n : Nat, (∃ k, git a b k n = n0) →
      EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) →
      R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 →
      3 ^ K * ((n : Int) + 2 * a - 1 + 2) ≤ 2 ^ K * ((X : Int) + 2 * a - 2 + 2) →
      n < X ∧ K + 1 ≤ cuenta (fun x => ∃ k, git a b k (n + x) = n0) (X - n) := by
  induction K with
  | zero =>
    intro n hk _ _ hb
    rw [Int.pow_zero, Int.pow_zero, Int.one_mul, Int.one_mul] at hb
    refine ⟨by omega, cuenta_uno _ hk _ (by omega)⟩
  | succ K ih =>
    intro n hk hW hw hb
    obtain ⟨w', h1, h2, h3, h4⟩ := inversa_cota _ hS H hR hH _ hW hw
    have hC := Cmax_nonneg (2 * a + 3 * b - 1) H
    have hR0 : R (2 * a + 3 * b - 1) H = 2 * a + 3 * b - 1 + 3 * Cmax (2 * a + 3 * b - 1) H := rfl
    obtain ⟨n', hn'⟩ : ∃ n' : Nat, w' = (n' : Int) + 2 * a - 1 :=
      ⟨(w' - 2 * a + 1).toNat, by omega⟩
    subst hn'
    have hk' : ∃ k, git a b k n' = n0 := by
      rw [← llega_git]
      exact llega_trans _ _ _ _ h4 ((llega_git a b n n0).mpr hk)
    have h3K : (0 : Int) ≤ 3 ^ K := Int.le_of_lt (Int.pow_pos (by decide))
    have b1 := Int.mul_le_mul_of_nonneg_left
      (show 2 * ((n' : Int) + 2 * a - 1 + 2) ≤ 3 * ((n : Int) + 2 * a - 1 + 2) by omega) h3K
    have e1 : (3 : Int) ^ K * (2 * ((n' : Int) + 2 * a - 1 + 2))
        = 2 * (3 ^ K * ((n' : Int) + 2 * a - 1 + 2)) := by ac_rfl
    have e2 : (3 : Int) ^ K * (3 * ((n : Int) + 2 * a - 1 + 2))
        = 3 ^ (K + 1) * ((n : Int) + 2 * a - 1 + 2) := by rw [Int.pow_succ]; ac_rfl
    have e3 : (2 : Int) ^ (K + 1) * ((X : Int) + 2 * a - 2 + 2)
        = 2 * (2 ^ K * ((X : Int) + 2 * a - 2 + 2)) := by rw [Int.pow_succ]; ac_rfl
    rw [e1, e2] at b1
    rw [e3] at hb
    obtain ⟨i1, i2⟩ := ih n' hk' h3 (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    rw [show X - n = (n' - n) + (X - n') by omega, cuenta_add]
    have c1 := cuenta_uno (fun x => ∃ k, git a b k (n + x) = n0) hk (n' - n) (by omega)
    have c2 : cuenta (fun x => ∃ k, git a b k (n' + x) = n0) (X - n')
        ≤ cuenta (fun x => ∃ k, git a b k (n + (n' - n + x)) = n0) (X - n') :=
      cuenta_mono _ _ _ (fun x hx => by rw [show n + (n' - n + x) = n' + x by omega]; exact hx)
    have c2 : cuenta (fun x => ∃ k, git a b k (n' + x) = n0) (X - n')
        ≤ cuenta (fun k => (fun x => ∃ k, git a b k (n + x) = n0) (n' - n + k)) (X - n') := c2
    omega

/-- **Cota con razón 3/2.** Si n1 es un testigo (w1 = n1 + 2a - 1 en W, w1 > R, de la
    cuenca de n0) y (3/2)^K·(w1 + 2) ≤ Y + 2, hay al menos K + 1 semillas de la cuenca
    con n < X, es decir con y ≤ Y = X + 2a - 2. -/
theorem semillas_tres_medios (a b H n0 n1 K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H)
    (hk : ∃ k, git a b k n1 = n0) (hW : EnW (2 * a + 3 * b - 1) ((n1 : Int) + 2 * a - 1))
    (hw : R (2 * a + 3 * b - 1) H < (n1 : Int) + 2 * a - 1)
    (hb : 3 ^ K * ((n1 : Int) + 2 * a - 1 + 2) ≤ 2 ^ K * ((X : Int) + 2 * a - 2 + 2)) :
    K + 1 ≤ cuenta (fun n => ∃ k, git a b k n = n0) X := by
  obtain ⟨h1, h2⟩ := cadena a b H n0 X hR (S_ge_3 _ H hR hQ) hH K n1 hk hW hw hb
  have h3 := cuenta_add (fun n => ∃ k, git a b k n = n0) n1 (X - n1)
  rw [show n1 + (X - n1) = X by omega] at h3
  omega

/-- (3/2)^K (w + 2) ≤ 2^K w + 2 para w ≥ 2. -/
theorem tres_medios_le_dos (w : Int) (hw : 2 ≤ w) (K : Nat) :
    3 ^ K * (w + 2) ≤ 2 ^ K * (2 ^ K * w + 2) := by
  induction K with
  | zero => rw [Int.pow_zero, Int.pow_zero]; omega
  | succ K ih =>
    have h2 : (1 : Int) ≤ 2 ^ K := Int.pow_pos (by decide)
    have e1 : (3 : Int) ^ (K + 1) * (w + 2) = 3 * (3 ^ K * (w + 2)) := by
      rw [Int.pow_succ]; ac_rfl
    have e2 : (2 : Int) ^ (K + 1) * (2 ^ (K + 1) * w + 2)
        = 4 * (2 ^ K * (2 ^ K * w)) + 4 * 2 ^ K := by
      rw [Int.pow_succ, Int.mul_add]
      have a1 : (2 : Int) ^ K * 2 * (2 ^ K * 2 * w) = 4 * (2 ^ K * (2 ^ K * w)) := by
        rw [show (4 : Int) = 2 * 2 from rfl]; ac_rfl
      rw [a1]; omega
    have e3 : (2 : Int) ^ K * (2 ^ K * w + 2) = 2 ^ K * (2 ^ K * w) + 2 * 2 ^ K := by
      rw [Int.mul_add]; omega
    have h3 : 2 * 2 ^ K ≤ (2 : Int) ^ K * (2 ^ K * w) := by
      have a1 := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ w by omega)
      have a2 := Int.mul_le_mul_of_nonneg_left (show 2 ≤ (2 : Int) ^ K * w by omega)
        (show (0 : Int) ≤ 2 ^ K by omega)
      omega
    rw [e1, e2]
    rw [e3] at ih
    omega

/-- **Cota logarítmica de R2** (página 3): con un testigo w1 y 2^K·w1 ≤ Y hay al menos
    K + 1 semillas de la cuenca con y ≤ Y. Es decir, 1 + ⌊log₂(Y/w1)⌋. -/
theorem semillas_log2 (a b H n0 n1 K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H)
    (hk : ∃ k, git a b k n1 = n0) (hW : EnW (2 * a + 3 * b - 1) ((n1 : Int) + 2 * a - 1))
    (hw : R (2 * a + 3 * b - 1) H < (n1 : Int) + 2 * a - 1)
    (hb : 2 ^ K * ((n1 : Int) + 2 * a - 1) ≤ (X : Int) + 2 * a - 2) :
    K + 1 ≤ cuenta (fun n => ∃ k, git a b k n = n0) X := by
  have hS := S_ge_3 _ H hR hQ
  have hC := Cmax_nonneg (2 * a + 3 * b - 1) H
  have hR0 : R (2 * a + 3 * b - 1) H = 2 * a + 3 * b - 1 + 3 * Cmax (2 * a + 3 * b - 1) H := rfl
  apply semillas_tres_medios a b H n0 n1 K X hR hQ hH hk hW hw
  have h1 := tres_medios_le_dos ((n1 : Int) + 2 * a - 1) (by omega) K
  have h2 := Int.mul_le_mul_of_nonneg_left
    (show 2 ^ K * ((n1 : Int) + 2 * a - 1) + 2 ≤ (X : Int) + 2 * a - 2 + 2 by omega)
    (show (0 : Int) ≤ 2 ^ K from Int.le_of_lt (Int.pow_pos (by decide)))
  omega

/-- **Para toda cuenca infinita** (H ≥ 3), sin mencionar el testigo:
    si 2^K·(3R/2) ≤ Y, hay al menos K + 1 semillas con y ≤ Y. -/
theorem cuenca_infinita_log (a b H n0 K X : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H)
    (hc : Ciclico a b n0) (hinf : CuencaInfinita a b n0)
    (hb : 2 ^ K * (3 * R (2 * a + 3 * b - 1) H) ≤ 2 * ((X : Int) + 2 * a - 2)) :
    K + 1 ≤ cuenta (fun n => ∃ k, git a b k n = n0) X := by
  obtain ⟨n1, hk, hW, hw, hw2⟩ := (criterio_testigo a b H n0 hR hQ hH hc).mp hinf
  apply semillas_log2 a b H n0 n1 K X hR hQ hH hk hW hw
  have h1 := Int.mul_le_mul_of_nonneg_left hw2
    (show (0 : Int) ≤ 2 ^ K from Int.le_of_lt (Int.pow_pos (by decide)))
  have e : (2 : Int) ^ K * (2 * ((n1 : Int) + 2 * a - 1)) = 2 * (2 ^ K * ((n1 : Int) + 2 * a - 1)) := by
    ac_rfl
  omega

/-! ## 3. La constante de R1 en el crecimiento exponencial -/

/-- En s ≤ v pasos pares desde 2^v·w el valor no baja. -/
theorem bajada_ge (S : Int) (v : Nat) (w : Int) (hw : 0 ≤ w) (s : Nat) (hs : s ≤ v) :
    2 ^ v * w ≤ fit S s (2 ^ v * w) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  have e1 : (2 : Int) ^ (s + d) * w = 2 ^ s * (2 ^ d * w) := by rw [Int.pow_add]; ac_rfl
  have h0 : (0 : Int) ≤ 2 ^ d * w := Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) hw
  have h23 : (2 : Int) ^ s ≤ 3 ^ s := by
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) s)
    rw [Int.natCast_pow, Int.natCast_pow] at this
    exact this
  rw [e1, bajada]
  exact Int.mul_le_mul_of_nonneg_right h23 h0

/-- Dentro de la copia de altura i, el valor nunca baja de 2^i·m. -/
theorem copia_ge (S : Int) (hS : 0 ≤ S) (H : Nat)
    (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i) (i : Nat) (hi : i < H) :
    ∀ m : Int, 0 < m → m % 2 = 1 → ∀ l, l ≤ T S i → 2 ^ i * m ≤ fit S l (3 ^ i * m) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      intro m _ _ l hl
      have t0 : T S 0 = 0 := by rw [T]
      have : l = 0 := by omega
      subst this
      exact Int.le_refl _
    | succ i =>
      obtain ⟨v, u, hv, hp, ho, hc, hT⟩ := paso_rec_T S i (hnr _ (by omega) hi)
      intro m hm hmo l hl
      have hcop := copia_T S H hnr i (by omega) (3 * m) (by omega)
      have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
      have e2 : (2 : Int) ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [Int.pow_succ]; ac_rfl
      have hpm : (0 : Int) < 2 ^ i * m := Int.mul_pos (Int.pow_pos (by decide)) hm
      by_cases h1 : l ≤ T S i
      · have h2 := ih i (by omega) (by omega) (3 * m) (by omega) (by omega) l h1
        have e3 : (2 : Int) ^ i * (3 * m) = 3 * (2 ^ i * m) := by ac_rfl
        rw [e1, e2]
        omega
      · -- tras el paso impar, el valor es p + 2^(i+1) m = 2^v·w
        obtain ⟨d, hd⟩ : ∃ d, i + 1 = v + (d + 1) := ⟨i - v, by omega⟩
        have hpos : 0 ≤ p S (i + 1) := by
          have := c_nonneg S hS i
          show 0 ≤ (2 * c S i + S) / 3
          omega
        have hw : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ v * (u + 2 ^ (d + 1) * m) := by
          rw [hp, hd, Int.pow_add, Int.mul_add]; ac_rfl
        have hwodd : (u + 2 ^ (d + 1) * m) % 2 = 1 := by
          have := pow2_par d m
          omega
        have hwpos : 0 < u + 2 ^ (d + 1) * m :=
          pos_factor (2 ^ v) _ (Int.pow_pos (by decide)) (by rw [← hw]; omega)
        have hs1 : fit S (1 + T S i) (3 ^ (i + 1) * m) = 2 ^ v * (u + 2 ^ (d + 1) * m) := by
          rw [fit_add, e1, hcop]
          change f S (c S i + 2 ^ i * (3 * m)) = _
          rw [subida S i m (impar_en S H hnr i (by omega) m hmo), hw]
        by_cases h2 : l ≤ v + (1 + T S i)
        · have h3 := bajada_ge S v _ (Int.le_of_lt hwpos) (l - (1 + T S i)) (by omega)
          rw [← hs1, ← fit_add, show l - (1 + T S i) + (1 + T S i) = l by omega, hs1, ← hw] at h3
          omega
        · have h3 := ih v hv (by omega) _ hwpos hwodd (l - (v + (1 + T S i))) (by omega)
          rw [← bajada S v, ← hs1, ← fit_add, ← fit_add,
            show l - (v + (1 + T S i)) + v + (1 + T S i) = l by omega, hs1, ← hw] at h3
          omega

/-- En todo el bloque de retorno (l ≤ P) el valor no baja de 2^H·m = (2/3)^H·3^H·m. -/
theorem bloque_ge (S : Int) (hS : 0 ≤ S) (H : Nat) (hR : RetornoEn S H) (m : Int) (hm : 0 < m)
    (hmo : m % 2 = 1) (l : Nat) (hl : l ≤ P S H) : 2 ^ H * m ≤ fit S l (3 ^ H * m) := by
  obtain ⟨h1, hd, hnr⟩ := hR
  cases H with
  | zero => omega
  | succ i =>
    have hcop := copia_T S (i + 1) hnr i (by omega) (3 * m) (by omega)
    have e1 : (3 : Int) ^ (i + 1) * m = 3 ^ i * (3 * m) := by rw [Int.pow_succ]; ac_rfl
    have e2 : (2 : Int) ^ (i + 1) * m = 2 * (2 ^ i * m) := by rw [Int.pow_succ]; ac_rfl
    have hpm : (0 : Int) < 2 ^ i * m := Int.mul_pos (Int.pow_pos (by decide)) hm
    have hl : l ≤ (i + 1) + (1 + T S i) := hl
    by_cases h2 : l ≤ T S i
    · have h3 := copia_ge S hS (i + 1) hnr i (by omega) (3 * m) (by omega) (by omega) l h2
      have e3 : (2 : Int) ^ i * (3 * m) = 3 * (2 ^ i * m) := by ac_rfl
      rw [e1, e2]
      omega
    · have hpos : 0 ≤ p S (i + 1) := by
        have := c_nonneg S hS i
        show 0 ≤ (2 * c S i + S) / 3
        omega
      have hw : p S (i + 1) + 2 ^ (i + 1) * m = 2 ^ (i + 1) * (m + Q S (i + 1)) := by
        rw [Int.mul_add]
        unfold Q
        rw [Int.mul_ediv_cancel' hd, Int.add_comm]
      have hwpos : 0 < m + Q S (i + 1) :=
        pos_factor (2 ^ (i + 1)) _ (Int.pow_pos (by decide)) (by rw [← hw]; omega)
      have hs1 : fit S (1 + T S i) (3 ^ (i + 1) * m) = 2 ^ (i + 1) * (m + Q S (i + 1)) := by
        rw [fit_add, e1, hcop]
        change f S (c S i + 2 ^ i * (3 * m)) = _
        rw [subida S i m (impar_en S (i + 1) hnr i (by omega) m hmo), hw]
      have h3 := bajada_ge S (i + 1) _ (Int.le_of_lt hwpos) (l - (1 + T S i)) (by omega)
      rw [← hs1, ← fit_add, show l - (1 + T S i) + (1 + T S i) = l by omega, hs1, ← hw] at h3
      omega

/-- Cota exponencial con constante (2/3)^H, para todo m > 0 y todo t:
    2^H·3^k·y_0 ≤ 3^H·2^k·y_t, con y_0 = 3^H·m y k = ⌊t/(P+1)⌋. -/
theorem exp_y_fuerte (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (himp : Q S H % 2 = 1) (t : Nat) : ∀ m : Int, 0 < m →
    2 ^ H * (3 ^ (t / (P S H + 1)) * (3 ^ H * m))
      ≤ 3 ^ H * (2 ^ (t / (P S H + 1)) * fit S t (3 ^ H * m)) := by
  have hS := S_ge_3 S H hR hQ
  have h3H : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  have h2H : (0 : Int) < 2 ^ H := Int.pow_pos (by decide)
  have h23 : (2 : Int) ^ H ≤ 3 ^ H := by
    have := Int.ofNat_le.mpr (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) H)
    rw [Int.natCast_pow, Int.natCast_pow] at this
    exact this
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro m hm
    have hy : 0 < (3 : Int) ^ H * m := Int.mul_pos h3H hm
    -- paso recursivo común
    have paso1 : ∀ q m', 1 ≤ q → q ≤ P S H + 1 → q ≤ t → 3 * m ≤ 2 * m' →
        fit S q (3 ^ H * m) = 3 ^ H * m' →
        2 ^ H * (3 ^ (t / (P S H + 1)) * (3 ^ H * m))
          ≤ 3 ^ H * (2 ^ (t / (P S H + 1)) * fit S t (3 ^ H * m)) := by
      intro q m' hq1 hq2 hqt hmm hf
      have hrec := ih (t - q) (by omega) m' (by omega)
      have ef : fit S (t - q) (3 ^ H * m') = fit S t (3 ^ H * m) := by
        rw [← hf, ← fit_add, show t - q + q = t by omega]
      rw [ef] at hrec
      have hk1 : t / (P S H + 1) ≤ (t - q) / (P S H + 1) + 1 := by
        rw [← Nat.add_div_right _ (Nat.succ_pos _)]
        exact Nat.div_le_div_right (by omega)
      have hk2 : (t - q) / (P S H + 1) ≤ t / (P S H + 1) := Nat.div_le_div_right (by omega)
      generalize (t - q) / (P S H + 1) = k' at hrec hk1 hk2
      generalize t / (P S H + 1) = k at hk1 hk2 ⊢
      generalize fit S t (3 ^ H * m) = w at hrec ⊢
      have hA : (0 : Int) ≤ 2 ^ H * (3 ^ k' * 3 ^ H) :=
        Int.mul_nonneg (Int.le_of_lt h2H)
          (Int.mul_nonneg (Int.le_of_lt (Int.pow_pos (by decide))) (Int.le_of_lt h3H))
      have r1 : (2 : Int) ^ H * (3 ^ k' * (3 ^ H * m')) = 2 ^ H * (3 ^ k' * 3 ^ H) * m' := by
        ac_rfl
      rw [r1] at hrec
      by_cases hk : k = k'
      · subst hk
        have r2 : (2 : Int) ^ H * (3 ^ k * (3 ^ H * m)) = 2 ^ H * (3 ^ k * 3 ^ H) * m := by ac_rfl
        rw [r2]
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) hA) hrec
      · have hkk : k = k' + 1 := by omega
        subst hkk
        have r3 : (2 : Int) ^ H * (3 ^ (k' + 1) * (3 ^ H * m))
            = 2 ^ H * (3 ^ k' * 3 ^ H) * (3 * m) := by rw [Int.pow_succ]; ac_rfl
        have r4 : (3 : Int) ^ H * (2 ^ (k' + 1) * w) = 2 * (3 ^ H * (2 ^ k' * w)) := by
          rw [Int.pow_succ]; ac_rfl
        have r5 : (2 : Int) ^ H * (3 ^ k' * 3 ^ H) * (2 * m')
            = 2 * (2 ^ H * (3 ^ k' * 3 ^ H) * m') := by ac_rfl
        have h9 := Int.mul_le_mul_of_nonneg_left hmm hA
        rw [r5] at h9
        rw [r3, r4]
        omega
    by_cases ht0 : t = 0
    · subst ht0
      rw [Nat.zero_div, Int.pow_zero, Int.pow_zero, Int.one_mul, Int.one_mul]
      exact Int.mul_le_mul_of_nonneg_right h23 (Int.le_of_lt hy)
    · have par : ∀ w : Int, w % 2 = 0 → f S (3 ^ H * w) = 3 ^ H * (3 * (w / 2)) := by
        intro w hw
        have e1 : (3 : Int) ^ H * w = 2 * (3 ^ H * (w / 2)) := by
          rw [show (2 : Int) * (3 ^ H * (w / 2)) = 3 ^ H * (2 * (w / 2)) by ac_rfl]
          congr 1
          omega
        have e2 : (3 : Int) ^ H * (3 * (w / 2)) = 3 * (3 ^ H * (w / 2)) := by ac_rfl
        rw [e1, e2]
        unfold f
        rw [if_pos (by omega)]
        omega
      by_cases he : m % 2 = 0
      · exact paso1 1 (3 * (m / 2)) (by omega) (by omega) (by omega) (by omega) (par m he)
      · by_cases hlt : t ≤ P S H
        · rw [Nat.div_eq_of_lt (by omega), Int.pow_zero, Int.pow_zero, Int.one_mul, Int.one_mul]
          have h1 := bloque_ge S (by omega) H hR m hm (by omega) t hlt
          have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt h3H)
          have e : (3 : Int) ^ H * (2 ^ H * m) = 2 ^ H * (3 ^ H * m) := by ac_rfl
          rw [e] at h2
          exact h2
        · refine paso1 (1 + P S H) (3 * ((m + Q S H) / 2)) (by omega) (by omega) (by omega)
            (by omega) ?_
          rw [fit_add, bloque_P S H hR m (by omega)]
          exact par _ (by omega)

/-- **Teorema N15-E.** Con Q impar y positivo, toda órbita divergente cumple, desde
    algún k0 con y_0 = g^k0(n) + 2a - 1 múltiplo positivo de 3^H, y para todo t:
    2^H·3^k·y_0 ≤ 3^H·2^k·y_t, con y_t = g^(k0+t)(n) + 2a - 1, k = ⌊t/(P+1)⌋. -/
theorem exponencial_fuerte (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k0, (∃ m : Int, 0 < m ∧ (git a b k0 n : Int) + 2 * a - 1 = 3 ^ H * m) ∧ ∀ t : Nat,
      2 ^ H * (3 ^ (t / (P (2 * a + 3 * b - 1) H + 1)) * ((git a b k0 n : Int) + 2 * a - 1))
        ≤ 3 ^ H * (2 ^ (t / (P (2 * a + 3 * b - 1) H + 1))
          * ((git a b (t + k0) n : Int) + 2 * a - 1)) := by
  obtain ⟨k0, m, hm, e⟩ := (diverge_iff_alcanza a b H n hR hQ).mp ht
  refine ⟨k0, ⟨m, hm, e⟩, fun t => ?_⟩
  have h1 := exp_y_fuerte _ H hR hQ himp t m hm
  rw [← e, puente_iter, ← GAB10.git_add] at h1
  exact h1

/-- Paso de la parte entera al exponente t/(P+1): si 2^H·3^k·u ≤ 3^H·2^k·v con
    k = ⌊t/q⌋, entonces (2/3)^((H+1)q)·(3/2)^t·u^q ≤ v^q. -/
theorem quitar_suelo (H q t u v : Nat) (hq : 0 < q)
    (h : 2 ^ H * (3 ^ (t / q) * u) ≤ 3 ^ H * (2 ^ (t / q) * v)) :
    2 ^ ((H + 1) * q) * (3 ^ t * u ^ q) ≤ 3 ^ ((H + 1) * q) * (2 ^ t * v ^ q) := by
  have hdm := Nat.div_add_mod t q
  have hr := Nat.mod_lt t hq
  generalize t / q = k at h hdm
  generalize t % q = r at hdm hr
  subst hdm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hr)
  have h1 := Nat.pow_le_pow_left h (r + d)
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k (r + d)] at h1
  have h2 : 2 ^ (r + d) * 3 ^ r ≤ 3 ^ (r + d) * 2 ^ r := by
    rw [Nat.pow_add, Nat.pow_add]
    have h3 := Nat.mul_le_mul_left (2 ^ r * 3 ^ r) (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) d)
    have e1 : 2 ^ r * 2 ^ d * 3 ^ r = 2 ^ r * 3 ^ r * 2 ^ d := by ac_rfl
    have e2 : 3 ^ r * 3 ^ d * 2 ^ r = 2 ^ r * 3 ^ r * 3 ^ d := by ac_rfl
    rw [e1, e2]; exact h3
  have h4 := Nat.mul_le_mul h1 h2
  rw [Nat.succ_mul, Nat.pow_add 2 (H * (r + d)), Nat.pow_add 3 (H * (r + d)),
    Nat.pow_add 3 ((r + d) * k), Nat.pow_add 2 ((r + d) * k)]
  have e1 : 2 ^ (H * (r + d)) * (3 ^ ((r + d) * k) * u ^ (r + d)) * (2 ^ (r + d) * 3 ^ r)
      = 2 ^ (H * (r + d)) * 2 ^ (r + d) * (3 ^ ((r + d) * k) * 3 ^ r * u ^ (r + d)) := by ac_rfl
  have e2 : 3 ^ (H * (r + d)) * (2 ^ ((r + d) * k) * v ^ (r + d)) * (3 ^ (r + d) * 2 ^ r)
      = 3 ^ (H * (r + d)) * 3 ^ (r + d) * (2 ^ ((r + d) * k) * 2 ^ r * v ^ (r + d)) := by ac_rfl
  rw [e1, e2] at h4
  exact h4

/-- **La cota de R1 tal cual**, y_t ≥ y_0·(3/2)^(-H-1)·(3/2)^(t/(P+1)) con exponente
    t/(P+1) sin redondear, elevada a P + 1 para escribirla con enteros. Aquí
    y = g(·) + 2a - 1 se escribe con resta de naturales; y_0 ≥ 1. -/
theorem exponencial_R1 (a b H n : Nat)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k0, 1 ≤ git a b k0 n + 2 * a - 1 ∧ ∀ t : Nat,
      2 ^ ((H + 1) * (P (2 * a + 3 * b - 1) H + 1))
          * (3 ^ t * (git a b k0 n + 2 * a - 1) ^ (P (2 * a + 3 * b - 1) H + 1))
        ≤ 3 ^ ((H + 1) * (P (2 * a + 3 * b - 1) H + 1))
          * (2 ^ t * (git a b (t + k0) n + 2 * a - 1) ^ (P (2 * a + 3 * b - 1) H + 1)) := by
  have hS := S_ge_3 _ H hR hQ
  obtain ⟨k0, ⟨m, hm, e⟩, h⟩ := exponencial_fuerte a b H n hR hQ himp ht
  have hy : 0 < (git a b k0 n : Int) + 2 * a - 1 := by
    rw [e]; exact Int.mul_pos (Int.pow_pos (by decide)) hm
  refine ⟨k0, by omega, fun t => quitar_suelo H _ t _ _ (Nat.succ_pos _) ?_⟩
  have h1 := h t
  have hyt : 0 < (git a b (t + k0) n : Int) + 2 * a - 1 := by
    have := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy t
    rw [puente_iter, ← GAB10.git_add] at this
    exact this
  have c0 : ((git a b k0 n + 2 * a - 1 : Nat) : Int) = (git a b k0 n : Int) + 2 * a - 1 := by omega
  have c1 : ((git a b (t + k0) n + 2 * a - 1 : Nat) : Int)
      = (git a b (t + k0) n : Int) + 2 * a - 1 := by omega
  rw [← c0, ← c1] at h1
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow,
    Int.natCast_pow, Int.natCast_pow, Int.natCast_pow]
  exact h1

end GAB15

namespace GAB16
open GAB4 GAB5 GAB10

/-! ## 1. El contador original

Estado (j, z): altura j y desplazamiento z en la coordenada y = n + 2a − 1.
A altura 0 aplica h si z es par y se rompe (`none`) si z es impar.
A altura positiva aplica h si z es impar (sube) y 3z/2 si z es par (baja). -/

def paso (S : Int) : Nat × Int → Option (Nat × Int)
  | (0, z) => if z % 2 = 0 then some (1, h S z) else none
  | (j + 1, z) => if z % 2 = 0 then some (j, 3 * z / 2) else some (j + 2, h S z)

/-- t pasos del autómata desde el estado e. -/
def corre (S : Int) : Nat → Nat × Int → Option (Nat × Int)
  | 0, e => some e
  | t + 1, e => (corre S t e).bind (paso S)

/-- El contador sale de altura 0 y desplazamiento 0. -/
def contador (S : Int) (t : Nat) : Option (Nat × Int) := corre S t (0, 0)

/-- Primera vuelta a altura 0: duración N, altura máxima H y desplazamiento final D. -/
def PrimeraVuelta (S : Int) (N H : Nat) (D : Int) : Prop :=
  0 < N ∧ contador S N = some (0, D) ∧
  (∀ t, 0 < t → t < N → ∃ j z, contador S t = some (j + 1, z)) ∧
  (∀ t j z, t ≤ N → contador S t = some (j, z) → j ≤ H) ∧
  (∃ t z, t ≤ N ∧ contador S t = some (H, z))

/-! ## 2. Lemas de recorrido -/

theorem corre_add (S : Int) (a b : Nat) (e e' : Nat × Int) (hb : corre S b e = some e') :
    corre S (a + b) e = corre S a e' := by
  induction a with
  | zero => rw [Nat.zero_add]; exact hb
  | succ a ih =>
    rw [Nat.succ_add]
    show (corre S (a + b) e).bind (paso S) = (corre S a e').bind (paso S)
    rw [ih]

theorem corre_suc (S : Int) (t : Nat) (e e' : Nat × Int) (ht : corre S t e = some e') :
    corre S (t + 1) e = paso S e' := by
  show (corre S t e).bind (paso S) = _
  rw [ht]; rfl

/-- Recorrido de n pasos de e a e', a altura entre 1 y L en los instantes 0 < t ≤ n. -/
def Va (S : Int) (n L : Nat) (e e' : Nat × Int) : Prop :=
  corre S n e = some e' ∧
  ∀ t, 0 < t → t ≤ n → ∃ j z, corre S t e = some (j + 1, z) ∧ j + 1 ≤ L

theorem va_trans (S : Int) (n1 n2 L : Nat) (e e1 e2 : Nat × Int)
    (v1 : Va S n1 L e e1) (v2 : Va S n2 L e1 e2) : Va S (n2 + n1) L e e2 := by
  refine ⟨by rw [corre_add S n2 n1 e e1 v1.1]; exact v2.1, ?_⟩
  intro t h0 ht
  by_cases hc : t ≤ n1
  · exact v1.2 t h0 hc
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + n1 := ⟨t - n1, by omega⟩
    rw [corre_add S r n1 e e1 v1.1]
    exact v2.2 r (by omega) (by omega)

theorem va_mono (S : Int) (n L L' : Nat) (e e' : Nat × Int) (hL : L ≤ L')
    (v : Va S n L e e') : Va S n L' e e' := by
  refine ⟨v.1, fun t h0 ht => ?_⟩
  obtain ⟨j, z, h1, h2⟩ := v.2 t h0 ht
  exact ⟨j, z, h1, by omega⟩

/-- r pasos pares seguidos bajan r alturas: 2^r·w ↦ 3^r·w. -/
theorem descenso (S : Int) (r a : Nat) (w : Int) :
    corre S r (a + r, 2 ^ r * w) = some (a, 3 ^ r * w) := by
  induction r generalizing a w with
  | zero => simp [corre]
  | succ r ih =>
    have e1 : (2 : Int) ^ (r + 1) * w = 2 ^ r * (2 * w) := by rw [Int.pow_succ]; ac_rfl
    have e2 : (3 : Int) ^ r * (2 * w) = 2 * (3 ^ r * w) := by ac_rfl
    have e3 : (3 : Int) ^ (r + 1) * w = 3 * (3 ^ r * w) := by rw [Int.pow_succ]; ac_rfl
    have hi := ih (a + 1) (2 * w)
    rw [show a + 1 + r = a + (r + 1) by omega, ← e1, e2] at hi
    rw [corre_suc S r _ _ hi, e3]
    show (if 2 * (3 ^ r * w) % 2 = 0 then some (a, 3 * (2 * (3 ^ r * w)) / 2) else _) = _
    rw [if_pos (by omega)]
    congr 2
    omega

theorem descenso_en (S : Int) (l a t : Nat) (w : Int) (ht : t ≤ l) :
    corre S t (a + l, 2 ^ l * w) = some (a + (l - t), 3 ^ t * (2 ^ (l - t) * w)) := by
  have hh := descenso S t (a + (l - t)) (2 ^ (l - t) * w)
  rw [← Int.mul_assoc, ← Int.pow_add] at hh
  rw [show a + (l - t) + t = a + l by omega, show t + (l - t) = l by omega] at hh
  exact hh

/-! ## 3. Lema de traslación -/

/-- Si el recorrido desde (0,0) se mantiene en alturas 1..L para 0 < t ≤ n, el que sale de
    (B, 3^L·m) lo copia con diferencia 2^j·3^(L−j)·m, siempre que su primer paso suba. -/
theorem traslada (S : Int) (n L B : Nat) (m : Int)
    (hs : 0 < n → paso S (B, 3 ^ L * m) = some (B + 1, h S (3 ^ L * m)))
    (hv : ∀ t, 0 < t → t < n → ∃ j z, contador S t = some (j + 1, z))
    (hL : ∀ t j z, t ≤ n → contador S t = some (j, z) → j ≤ L) :
    ∀ t, t ≤ n → ∀ j z, contador S t = some (j, z) →
      corre S t (B, 3 ^ L * m) = some (B + j, z + 2 ^ j * (3 ^ (L - j) * m)) := by
  intro t
  induction t with
  | zero =>
    intro _ j z hc
    have : (0, (0 : Int)) = (j, z) := Option.some.inj hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    simp [corre]
  | succ t ih =>
    intro ht j z hc
    have hj := hL (t + 1) j z ht hc
    by_cases h0 : t = 0
    · subst h0
      have hc' : some (1, h S 0) = some (j, z) := hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
      rw [corre_suc S 0 (B, 3 ^ L * m) _ rfl, hs (by omega)]
      obtain ⟨d, rfl⟩ : ∃ d, L = d + 1 := ⟨L - 1, by omega⟩
      have e1 : (3 : Int) ^ (d + 1) * m = 3 * (3 ^ d * m) := by rw [Int.pow_succ]; ac_rfl
      rw [show d + 1 - 1 = d by omega, e1]
      unfold h
      congr 2
      omega
    · obtain ⟨i, x, hx⟩ := hv t (by omega) (by omega)
      have hi := ih (by omega) (i + 1) x hx
      have hiL := hL t (i + 1) x (by omega) hx
      have hst : contador S (t + 1) = paso S (i + 1, x) := corre_suc S t _ _ hx
      rw [hst] at hc
      rw [corre_suc S t _ _ hi]
      have e2 : (2 : Int) ^ (i + 1) * (3 ^ (L - (i + 1)) * m)
          = 2 * (2 ^ i * (3 ^ (L - (i + 1)) * m)) := by rw [Int.pow_succ]; ac_rfl
      show (if (x + 2 ^ (i + 1) * (3 ^ (L - (i + 1)) * m)) % 2 = 0 then _ else _) = _
      by_cases hp : x % 2 = 0
      · have hc' : some (i, 3 * x / 2) = some (j, z) := by
          rw [← hc]; show _ = (if x % 2 = 0 then _ else _); rw [if_pos hp]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
        rw [if_pos (by omega)]
        have e3 : (2 : Int) ^ i * (3 ^ (L - i) * m) = 3 * (2 ^ i * (3 ^ (L - (i + 1)) * m)) := by
          rw [show L - i = (L - (i + 1)) + 1 by omega, Int.pow_succ]; ac_rfl
        rw [e3, e2]
        congr 2
        omega
      · have hc' : some (i + 2, h S x) = some (j, z) := by
          rw [← hc]; show _ = (if x % 2 = 0 then _ else _); rw [if_neg hp]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
        rw [if_neg (by omega)]
        have e3 : (2 : Int) ^ (i + 1) * (3 ^ (L - (i + 1)) * m)
            = 3 * (2 ^ (i + 1) * (3 ^ (L - (i + 2)) * m)) := by
          have e5 : (3 : Int) ^ (L - (i + 1)) = 3 ^ (L - (i + 2)) * 3 := by
            rw [show L - (i + 1) = (L - (i + 2)) + 1 by omega, Int.pow_succ]
          rw [e5]; ac_rfl
        have e4 : (2 : Int) ^ (i + 2) * (3 ^ (L - (i + 2)) * m)
            = 2 * (2 ^ (i + 1) * (3 ^ (L - (i + 2)) * m)) := by rw [Int.pow_succ]; ac_rfl
        rw [e3, e4]
        unfold h
        congr 2
        omega

/-! ## 4. El prefijo de la recurrencia es el recorrido del contador -/

theorem pow3_impar (l : Nat) (u : Int) (hu : u % 2 = 1) : (3 ^ l * u) % 2 = 1 := by
  induction l with
  | zero => rw [Int.pow_zero, Int.one_mul]; exact hu
  | succ l ih =>
    have e : (3 : Int) ^ (l + 1) * u = 3 * (3 ^ l * u) := by rw [Int.pow_succ]; ac_rfl
    omega

/-- La subida de altura i a i+1: del desplazamiento c_i a p_{i+1}. -/
theorem va_sube (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (hi : i < H) : Va S 1 (i + 1) (i, c S i) (i + 1, p S (i + 1)) := by
  have hc : corre S 1 (i, c S i) = some (i + 1, p S (i + 1)) := by
    rw [corre_suc S 0 (i, c S i) _ rfl]
    cases i with
    | zero =>
      show (if c S 0 % 2 = 0 then some (1, h S (c S 0)) else none) = _
      have e0 : c S 0 = 0 := by rw [c]
      rw [if_pos (by omega)]; rfl
    | succ i =>
      have := c_impar S H hnr (i + 1) (by omega) hi
      show (if c S (i + 1) % 2 = 0 then _ else some (i + 2, h S (c S (i + 1)))) = _
      rw [if_neg (by omega)]; rfl
  refine ⟨hc, fun t h0 ht => ⟨i, p S (i + 1), ?_, Nat.le_refl _⟩⟩
  rw [show t = 1 by omega]; exact hc

/-- **Llegada.** Antes del retorno, tras T_i pasos el contador está en (i, c_i),
    y en los instantes 0 < t ≤ T_i su altura está entre 1 e i. -/
theorem llegada (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (i : Nat) (hi : i < H) : Va S (T S i) i (0, 0) (i, c S i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      have e1 : T S 0 = 0 := by rw [T]
      rw [e0, e1]
      exact ⟨rfl, fun t h0 ht => absurd h0 (by omega)⟩
    | succ i =>
      obtain ⟨l, u, hl, hp, ho, hc, hT⟩ := paso_rec_T S i (hnr _ (by omega) hi)
      obtain ⟨d, hd⟩ : ∃ d, i = d + l := ⟨i - l, by omega⟩
      have v1 := va_mono S _ i (i + 1) _ _ (by omega) (ih i (by omega) (by omega))
      have v2 := va_sube S H hnr i (by omega)
      have v3 : Va S l (i + 1) (i + 1, p S (i + 1)) (d + 1, 3 ^ l * u) := by
        rw [hp, show i + 1 = d + 1 + l by omega]
        refine ⟨descenso S l (d + 1) u, fun t _ ht => ?_⟩
        exact ⟨d + (l - t), _, by
          rw [descenso_en S l (d + 1) t u ht, show d + 1 + (l - t) = d + (l - t) + 1 by omega],
          by omega⟩
      have vl := ih l hl (by omega)
      have hcop := traslada S (T S l) l (d + 1) u
        (fun _ => by
          have := pow3_impar l u ho
          show (if 3 ^ l * u % 2 = 0 then _ else some (d + 2, h S (3 ^ l * u))) = _
          rw [if_neg (by omega)])
        (fun t h0 ht => by
          obtain ⟨j, z, hz, _⟩ := vl.2 t h0 (by omega)
          exact ⟨j, z, hz⟩)
        (fun t j z ht hz => by
          by_cases h0 : t = 0
          · subst h0
            have : (0, (0 : Int)) = (j, z) := Option.some.inj hz
            have := (Prod.mk.inj this).1
            omega
          · obtain ⟨j', z', hz', hle⟩ := vl.2 t (by omega) ht
            have : some (j, z) = some (j' + 1, z') := hz.symm.trans hz'
            have := (Prod.mk.inj (Option.some.inj this)).1
            omega)
      have v4 : Va S (T S l) (i + 1) (d + 1, 3 ^ l * u) (i + 1, c S (i + 1)) := by
        constructor
        · rw [hcop (T S l) (Nat.le_refl _) l (c S l) vl.1, Nat.sub_self, Int.pow_zero,
            Int.one_mul, ← hp, hc, Int.add_comm, show d + 1 + l = i + 1 by omega]
        · intro t h0 ht
          obtain ⟨j, z, hz, hle⟩ := vl.2 t h0 ht
          exact ⟨d + 1 + j, _, hcop t ht (j + 1) z hz, by omega⟩
      rw [hT]
      exact va_trans S _ _ _ _ _ _
        (va_trans S _ _ _ _ _ _ (va_trans S _ _ _ _ _ _ v1 v2) v3) v4

theorem T_ge (S : Int) (hn : SinRetorno S) (i : Nat) : i ≤ T S i := by
  induction i with
  | zero => omega
  | succ i ih =>
    obtain ⟨l, u, _, _, _, _, hT⟩ := paso_rec_T S i (hn _ (by omega))
    omega

/-! ## 5. Equivalencia -/

theorem existe_retorno (S : Int) (hn : ¬ SinRetorno S) : ∃ H, RetornoEn S H := by
  apply Classical.byContradiction
  intro hno
  apply hn
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih => exact fun h1 hd => hno ⟨i, h1, hd, fun j hj hji => ih j hji hj⟩

/-- Si la recurrencia retorna en H, el contador vuelve a 0 por primera vez tras P pasos,
    con altura máxima H y desplazamiento 3^H·Q. -/
theorem vuelta_de_retorno (S : Int) (H : Nat) (hR : RetornoEn S H) :
    PrimeraVuelta S (P S H) H (3 ^ H * Q S H) := by
  obtain ⟨h1, hd, hnr⟩ := hR
  cases H with
  | zero => omega
  | succ i =>
    have v := va_trans S _ _ _ _ _ _
      (va_mono S _ i (i + 1) _ _ (by omega) (llegada S (i + 1) hnr i (by omega)))
      (va_sube S (i + 1) hnr i (by omega))
    have hq : p S (i + 1) = 2 ^ (i + 1) * Q S (i + 1) := (Int.mul_ediv_cancel' hd).symm
    have hP : P S (i + 1) = (i + 1) + (1 + T S i) := rfl
    have hbaja : ∀ r, r ≤ i + 1 → contador S (r + (1 + T S i))
        = some (i + 1 - r, 3 ^ r * (2 ^ (i + 1 - r) * Q S (i + 1))) := by
      intro r hr
      show corre S (r + (1 + T S i)) (0, 0) = _
      have := descenso_en S (i + 1) 0 r (Q S (i + 1)) hr
      rw [Nat.zero_add, Nat.zero_add] at this
      rw [corre_add S r (1 + T S i) _ _ v.1, hq]
      exact this
    refine ⟨by omega, ?_, ?_, ?_, 1 + T S i, p S (i + 1), by omega, v.1⟩
    · rw [hP, hbaja (i + 1) (Nat.le_refl _), Nat.sub_self, Int.pow_zero, Int.one_mul]
    · intro t h0 ht
      by_cases hc : t ≤ 1 + T S i
      · obtain ⟨j, z, hz, _⟩ := v.2 t h0 hc
        exact ⟨j, z, hz⟩
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + (1 + T S i) := ⟨t - (1 + T S i), by omega⟩
        exact ⟨i - r, _, by
          rw [hbaja r (by omega), show i + 1 - r = i - r + 1 by omega]⟩
    · intro t j z ht hz
      by_cases h0 : t = 0
      · subst h0
        have : (0, (0 : Int)) = (j, z) := Option.some.inj hz
        have := (Prod.mk.inj this).1
        omega
      · by_cases hc : t ≤ 1 + T S i
        · obtain ⟨j', z', hz', hle⟩ := v.2 t (by omega) hc
          have : some (j, z) = some (j' + 1, z') := hz.symm.trans hz'
          have := (Prod.mk.inj (Option.some.inj this)).1
          omega
        · obtain ⟨r, rfl⟩ : ∃ r, t = r + (1 + T S i) := ⟨t - (1 + T S i), by omega⟩
          rw [hbaja r (by omega)] at hz
          have := (Prod.mk.inj (Option.some.inj hz)).1
          omega

/-- Sin retorno en la recurrencia, el contador nunca vuelve a 0 ni se rompe. -/
theorem sin_vuelta (S : Int) (hn : SinRetorno S) (t : Nat) (h0 : 0 < t) :
    ∃ j z, contador S t = some (j + 1, z) := by
  obtain ⟨j, z, hz, _⟩ :=
    (llegada S (t + 1) (fun i h1 _ => hn i h1) t (by omega)).2 t h0 (T_ge S hn t)
  exact ⟨j, z, hz⟩

/-- La primera vuelta es única. -/
theorem vuelta_unica (S : Int) (N N' H H' : Nat) (D D' : Int)
    (v : PrimeraVuelta S N H D) (v' : PrimeraVuelta S N' H' D') :
    N = N' ∧ H = H' ∧ D = D' := by
  obtain ⟨n0, n1, n2, n3, t, z, n4, n5⟩ := v
  obtain ⟨m0, m1, m2, m3, t', z', m4, m5⟩ := v'
  have hN : N = N' := by
    rcases Nat.lt_trichotomy N N' with hlt | he | hlt
    · obtain ⟨j, x, hx⟩ := m2 N n0 hlt
      have := (Prod.mk.inj (Option.some.inj (n1.symm.trans hx))).1
      omega
    · exact he
    · obtain ⟨j, x, hx⟩ := n2 N' m0 hlt
      have := (Prod.mk.inj (Option.some.inj (m1.symm.trans hx))).1
      omega
  subst hN
  exact ⟨rfl, Nat.le_antisymm (m3 t H z n4 n5) (n3 t' H' z' m4 m5),
    (Prod.mk.inj (Option.some.inj (n1.symm.trans m1))).2⟩

/-- **Teorema N16 (vuelta si y solo si retorno).** Para todo entero S, el contador vuelve
    a altura 0 si y solo si la recurrencia tiene retorno. -/
theorem vuelve_iff (S : Int) :
    (∃ t z, 0 < t ∧ contador S t = some (0, z)) ↔ ∃ H, RetornoEn S H := by
  constructor
  · rintro ⟨t, z, h0, hz⟩
    apply existe_retorno
    intro hn
    obtain ⟨j, x, hx⟩ := sin_vuelta S hn t h0
    have := (Prod.mk.inj (Option.some.inj (hz.symm.trans hx))).1
    omega
  · rintro ⟨H, hR⟩
    have v := vuelta_de_retorno S H hR
    exact ⟨_, _, v.1, v.2.1⟩

/-- **Teorema N16 (equivalencia completa).** Los datos de la primera vuelta del contador
    son N, H, D si y solo si la recurrencia retorna en H, N = P y D = 3^H·Q. -/
theorem equivalencia (S : Int) (N H : Nat) (D : Int) :
    PrimeraVuelta S N H D ↔ RetornoEn S H ∧ N = P S H ∧ D = 3 ^ H * Q S H := by
  constructor
  · intro v
    obtain ⟨H', hR⟩ := (vuelve_iff S).1 ⟨N, D, v.1, v.2.1⟩
    obtain ⟨e1, e2, e3⟩ := vuelta_unica S _ _ _ _ _ _ v (vuelta_de_retorno S H' hR)
    subst e2
    exact ⟨hR, e1, e3⟩
  · rintro ⟨hR, rfl, rfl⟩
    exact vuelta_de_retorno S H hR

/-! ## 6. Los tres certificados -/

/-- Ciclo ascendente: altura positiva para siempre si y solo si no hay retorno. -/
theorem ascendente_iff (S : Int) :
    (∀ t, 0 < t → ∃ j z, contador S t = some (j + 1, z)) ↔ SinRetorno S := by
  constructor
  · intro ha
    apply Classical.byContradiction
    intro hn
    obtain ⟨t, z, h0, hz⟩ := (vuelve_iff S).2 (existe_retorno S hn)
    obtain ⟨j, x, hx⟩ := ha t h0
    have := (Prod.mk.inj (Option.some.inj (hz.symm.trans hx))).1
    omega
  · exact sin_vuelta S

theorem copia_vuelta (S : Int) (N H B : Nat) (D m : Int) (v : PrimeraVuelta S N H D)
    (hs : paso S (B, 3 ^ H * m) = some (B + 1, h S (3 ^ H * m))) :
    ∀ t, t ≤ N → ∀ j z, contador S t = some (j, z) →
      corre S t (B, 3 ^ H * m) = some (B + j, z + 2 ^ j * (3 ^ (H - j) * m)) :=
  traslada S N H B m (fun _ => hs) v.2.2.1 v.2.2.2.1

theorem par_mul (x y : Int) (hy : y % 2 = 0) : (x * y) % 2 = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, y = 2 * r := ⟨y / 2, by omega⟩
  rw [show x * (2 * r) = 2 * (x * r) by ac_rfl]
  omega

/-- **Escalera.** Si Q es par, la vuelta se repite siempre: en la vuelta k el recorrido es el
    primero más 2^j·3^(H−j)·(k·Q) a altura j. -/
theorem escalera (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : Q S H % 2 = 0) (k t : Nat)
    (ht : t ≤ P S H) (j : Nat) (z : Int) (hz : contador S t = some (j, z)) :
    contador S (t + k * P S H) = some (j, z + 2 ^ j * (3 ^ (H - j) * (k * Q S H))) := by
  have v := vuelta_de_retorno S H hR
  have hk : ∀ k : Nat, paso S (0, 3 ^ H * (k * Q S H)) = some (0 + 1, h S (3 ^ H * (k * Q S H))) := by
    intro k
    show (if 3 ^ H * (k * Q S H) % 2 = 0 then _ else _) = _
    rw [if_pos (par_mul _ _ (par_mul _ _ hQ))]
  have base : ∀ k : Nat, contador S (k * P S H) = some (0, 3 ^ H * (k * Q S H)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; simp [contador, corre]
    | succ k ih =>
      have := copia_vuelta S _ H 0 _ _ v (hk k) (P S H) (Nat.le_refl _) 0 _ v.2.1
      rw [Nat.succ_mul, Nat.add_comm]
      show corre S (P S H + k * P S H) (0, 0) = _
      rw [corre_add S _ _ _ _ ih, this, Int.pow_zero, Int.one_mul, Nat.sub_zero, ← Int.mul_add]
      congr 3
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]
  show corre S (t + k * P S H) (0, 0) = _
  rw [corre_add S _ _ _ _ (base k), copia_vuelta S _ H 0 _ _ v (hk k) t ht j z hz, Nat.zero_add]

/-- **Ruptura.** Si Q es impar, el contador se rompe justo después de la primera vuelta. -/
theorem ruptura (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : Q S H % 2 = 1) :
    contador S (P S H + 1) = none := by
  have v := vuelta_de_retorno S H hR
  have ho := pow3_impar H _ hQ
  show corre S (P S H + 1) (0, 0) = none
  rw [corre_suc S _ _ _ v.2.1]
  show (if 3 ^ H * Q S H % 2 = 0 then _ else none) = none
  rw [if_neg (by omega)]

/-- El contador se rompe alguna vez si y solo si hay retorno con Q impar. -/
theorem ruptura_iff (S : Int) :
    (∃ t, contador S t = none) ↔ ∃ H, RetornoEn S H ∧ Q S H % 2 = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have h0 : 0 < t := by
      apply Nat.pos_of_ne_zero
      intro e; subst e
      exact absurd ht (by simp [contador, corre])
    apply Classical.byContradiction
    intro hno
    by_cases hn : SinRetorno S
    · obtain ⟨j, z, hz⟩ := sin_vuelta S hn t h0
      rw [ht] at hz
      exact absurd hz (by simp)
    · obtain ⟨H, hR⟩ := existe_retorno S hn
      have hQ : Q S H % 2 = 0 := by
        have : ¬ Q S H % 2 = 1 := fun e => hno ⟨H, hR, e⟩
        omega
      have v := vuelta_de_retorno S H hR
      have hlt := Nat.mod_lt t v.1
      have hs : ∃ j z, contador S (t % P S H) = some (j, z) := by
        by_cases e : t % P S H = 0
        · rw [e]; exact ⟨0, 0, rfl⟩
        · obtain ⟨j, z, hz⟩ := v.2.2.1 (t % P S H) (by omega) hlt
          exact ⟨_, _, hz⟩
      obtain ⟨j, z, hz⟩ := hs
      have he := escalera S H hR hQ (t / P S H) _ (Nat.le_of_lt hlt) j z hz
      rw [show t % P S H + t / P S H * P S H = t by
        rw [Nat.mul_comm]; exact Nat.mod_add_div t _, ht] at he
      exact absurd he (by simp)
  · rintro ⟨H, hR, hQ⟩
    exact ⟨_, ruptura S H hR hQ⟩

/-! ## 7. El contador sigue al juego real -/

theorem paso_f (S : Int) (j : Nat) (y : Int) : ∃ j', paso S (j + 1, y) = some (j', f S y) := by
  by_cases hy : y % 2 = 0
  · refine ⟨j, ?_⟩
    show (if y % 2 = 0 then _ else _) = _
    unfold f; rw [if_pos hy, if_pos hy]
  · refine ⟨j + 2, ?_⟩
    show (if y % 2 = 0 then _ else _) = _
    unfold f; rw [if_neg hy, if_neg hy]; rfl

/-- Durante la primera vuelta, la órbita real de 3^H·m (m impar) es el desplazamiento del
    contador más 2^j·3^(H−j)·m. -/
theorem contador_real (S : Int) (N H : Nat) (D m : Int) (v : PrimeraVuelta S N H D)
    (hm : m % 2 = 1) :
    ∀ t, t ≤ N → ∀ j z, contador S t = some (j, z) →
      fit S t (3 ^ H * m) = z + 2 ^ j * (3 ^ (H - j) * m) := by
  have ho := pow3_impar H m hm
  have hcop := copia_vuelta S N H 1 D m v (by
    show (if 3 ^ H * m % 2 = 0 then _ else some (2, h S (3 ^ H * m))) = _
    rw [if_neg (by omega)])
  intro t
  induction t with
  | zero =>
    intro _ j z hc
    have : (0, (0 : Int)) = (j, z) := Option.some.inj hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    simp [fit]
  | succ t ih =>
    intro ht j z hc
    have hs : ∃ i x, contador S t = some (i, x) := by
      by_cases e : t = 0
      · subst e; exact ⟨0, 0, rfl⟩
      · obtain ⟨i, x, hx⟩ := v.2.2.1 t (by omega) (by omega)
        exact ⟨_, _, hx⟩
    obtain ⟨i, x, hx⟩ := hs
    have a1 := hcop t (by omega) i x hx
    have a2 := hcop (t + 1) ht j z hc
    rw [corre_suc S t _ _ a1, ← ih (by omega) i x hx, Nat.add_comm 1 i] at a2
    obtain ⟨j', hj'⟩ := paso_f S i (fit S t (3 ^ H * m))
    exact (Prod.mk.inj (Option.some.inj (hj'.symm.trans a2))).2

/-- Lo mismo en la coordenada original n, para la órbita de g_ab. -/
theorem contador_juego (a b n N H : Nat) (D m : Int)
    (v : PrimeraVuelta (2 * a + 3 * b - 1) N H D) (hm : m % 2 = 1)
    (hn : (n : Int) + 2 * a - 1 = 3 ^ H * m) (t : Nat) (ht : t ≤ N) (j : Nat) (z : Int)
    (hz : contador (2 * a + 3 * b - 1) t = some (j, z)) :
    (git a b t n : Int) + 2 * a - 1 = z + 2 ^ j * (3 ^ (H - j) * m) := by
  have h1 := contador_real _ N H D m v hm t ht j z hz
  have h2 := puente_iter a b n t
  rw [← h1, ← hn]
  omega

/-- **Clasificación con el contador original.** Para (a, b) ≠ (0, 0), alguna órbita de g_ab
    tiende a infinito si y solo si el contador vuelve a 0 con desplazamiento positivo. -/
theorem clasificacion_contador (a b : Nat) (h0 : ¬ (a = 0 ∧ b = 0)) :
    (∃ n, TiendeInf (fun k => git a b k n)) ↔
      ∃ N H D, PrimeraVuelta (2 * a + 3 * b - 1) N H D ∧ 0 < D := by
  rw [clasificacion a b h0]
  constructor
  · rintro ⟨H, hR, hQ⟩
    exact ⟨_, H, _, vuelta_de_retorno _ H hR, Int.mul_pos (Int.pow_pos (by decide)) hQ⟩
  · rintro ⟨N, H, D, v, hD⟩
    obtain ⟨hR, _, rfl⟩ := (equivalencia _ N H D).1 v
    have h3 : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
    refine ⟨H, hR, Int.lt_of_not_ge (fun hq => ?_)⟩
    have := Int.mul_le_mul_of_nonneg_left hq (Int.le_of_lt h3)
    omega

end GAB16

namespace GABR1
open GAB4 GAB5 GAB10

/-! ## 1. s = 2 y s = 3: infinitos ciclos de dos elementos -/

/-- {x, y} es un ciclo de g_ab con periodo mínimo exactamente 2. -/
def DosCiclo (a b x y : Nat) : Prop := x ≠ y ∧ g a b x = y ∧ g a b y = x

theorem git_dos (a b x y : Nat) (h : DosCiclo a b x y) (q : Nat) :
    git a b (2 * q) x = x ∧ git a b (2 * q + 1) x = y := by
  obtain ⟨_, h1, h2⟩ := h
  induction q with
  | zero => exact ⟨rfl, h1⟩
  | succ q ih =>
    have e : git a b (2 * (q + 1)) x = x := by
      show g a b (git a b (2 * q + 1) x) = x
      rw [ih.2, h2]
    exact ⟨e, by show g a b (git a b (2 * (q + 1)) x) = y; rw [e, h1]⟩

/-- En un 2-ciclo, los tiempos de regreso son exactamente los pares. -/
theorem regreso_iff (a b x y : Nat) (h : DosCiclo a b x y) (d : Nat) :
    git a b d x = x ↔ d % 2 = 0 := by
  constructor
  · intro hd
    apply Classical.byContradiction
    intro ho
    have := (git_dos a b x y h (d / 2)).2
    rw [show 2 * (d / 2) + 1 = d by omega, hd] at this
    exact h.1 this
  · intro he
    have := (git_dos a b x y h (d / 2)).1
    rwa [show 2 * (d / 2) = d by omega] at this

/-- Periodo mínimo 2. -/
theorem periodo_minimo (a b x y : Nat) (h : DosCiclo a b x y) :
    git a b 2 x = x ∧ ∀ d, 0 < d → d < 2 → git a b d x ≠ x := by
  refine ⟨(regreso_iff a b x y h 2).2 rfl, fun d h0 h2 hd => ?_⟩
  have := (regreso_iff a b x y h d).1 hd
  omega

theorem ciclo_s2 (k : Nat) : DosCiclo 1 0 (4 * k + 1) (6 * k + 2) := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold g <;> split <;> omega

theorem ciclo_s3 (k : Nat) : DosCiclo 0 1 (4 * k + 3) (6 * k + 4) := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold g <;> split <;> omega

/-- Ciclos de k distinto no comparten ningún elemento. -/
theorem disjuntos_s2 (k k' : Nat) (hk : k ≠ k') (x : Nat)
    (h : x = 4 * k + 1 ∨ x = 6 * k + 2) : ¬ (x = 4 * k' + 1 ∨ x = 6 * k' + 2) := by omega

theorem disjuntos_s3 (k k' : Nat) (hk : k ≠ k') (x : Nat)
    (h : x = 4 * k + 3 ∨ x = 6 * k + 4) : ¬ (x = 4 * k' + 3 ∨ x = 6 * k' + 4) := by omega

/-- Infinitud: hay 2-ciclos con todos sus elementos por encima de cualquier cota. -/
theorem infinitos_s2 (B : Nat) : ∃ x y, B < x ∧ B < y ∧ DosCiclo 1 0 x y :=
  ⟨_, _, by omega, by omega, ciclo_s2 B⟩

theorem infinitos_s3 (B : Nat) : ∃ x y, B < x ∧ B < y ∧ DosCiclo 0 1 x y :=
  ⟨_, _, by omega, by omega, ciclo_s3 B⟩

/-- No hay más 2-ciclos que los de la familia. -/
theorem completos_s2 (x y : Nat) : DosCiclo 1 0 x y ↔
    ∃ k, (x = 4 * k + 1 ∧ y = 6 * k + 2) ∨ (x = 6 * k + 2 ∧ y = 4 * k + 1) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨min x y / 4, ?_⟩
    unfold g at h1 h2
    split at h1 <;> split at h2 <;> omega
  · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ciclo_s2 k
    · exact ⟨(ciclo_s2 k).1.symm, (ciclo_s2 k).2.2, (ciclo_s2 k).2.1⟩

theorem completos_s3 (x y : Nat) : DosCiclo 0 1 x y ↔
    ∃ k, (x = 4 * k + 3 ∧ y = 6 * k + 4) ∨ (x = 6 * k + 4 ∧ y = 4 * k + 3) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨min x y / 4, ?_⟩
    unfold g at h1 h2
    split at h1 <;> split at h2 <;> omega
  · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ciclo_s3 k
    · exact ⟨(ciclo_s3 k).1.symm, (ciclo_s3 k).2.2, (ciclo_s3 k).2.1⟩

/-- Puntos fijos: solo 0 en (1,0); solo 1 y 2 en (0,1). -/
theorem fijos_s2 (n : Nat) : g 1 0 n = n ↔ n = 0 := by unfold g; split <;> omega

theorem fijos_s3 (n : Nat) : g 0 1 n = n ↔ n = 1 ∨ n = 2 := by unfold g; split <;> omega

/-! ## 2. Método para las cuencas exactas -/

/-- ¿Toca la órbita de n un y > 0 múltiplo de m3 en a lo sumo k pasos? -/
def toca (a b m3 : Nat) : Nat → Nat → Bool
  | 0, n => decide (1 < n + 2 * a ∧ (n + 2 * a - 1) % m3 = 0)
  | k + 1, n => decide (1 < n + 2 * a ∧ (n + 2 * a - 1) % m3 = 0) || toca a b m3 k (g a b n)

theorem toca_ok (a b m3 k n : Nat) (h : toca a b m3 k n = true) :
    ∃ j, 1 < git a b j n + 2 * a ∧ (git a b j n + 2 * a - 1) % m3 = 0 := by
  induction k generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ k ih =>
    unfold toca at h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ⟨0, of_decide_eq_true h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      refine ⟨j + 1, ?_⟩
      rw [GAB10.git_add]; exact hj

/-- Comprobación finita: E es invariante y cerrada por preimágenes (positivas), y todo
    n ≤ M fuera de E toca un múltiplo positivo de m3 en K pasos. -/
def certificado (a b m3 K M L : Nat) (E : List Nat) : Bool :=
  E.all (fun x => decide (x ≤ L) && E.contains (g a b x)) &&
  (List.range (2 * L + 3)).all (fun x => x == 0 || !E.contains (g a b x) || E.contains x) &&
  (List.range (M + 1)).all (fun x => x == 0 || E.contains x || toca a b m3 K x)

/-- La cota exponencial de R1 con H y q = P + 1, en enteros:
    (2/3)^((H+1)q)·(3/2)^t·y_0^q ≤ y_t^q desde algún instante k0, con y = n + 2a − 1. -/
def EscapaExp (a b H q n : Nat) : Prop :=
  ∃ k0, 1 ≤ git a b k0 n + 2 * a - 1 ∧ ∀ t : Nat,
    2 ^ ((H + 1) * q) * (3 ^ t * (git a b k0 n + 2 * a - 1) ^ q)
      ≤ 3 ^ ((H + 1) * q) * (2 ^ t * (git a b (t + k0) n + 2 * a - 1) ^ q)

/-- Descripción completa: las semillas positivas de E acaban en ciclo y no divergen;
    todas las demás escapan exponencialmente. -/
def CuencaExacta (a b H q : Nat) (E : List Nat) : Prop :=
  ∀ n, 0 < n →
    (n ∈ E → AcabaEnCiclo (g a b) n ∧ ¬ TiendeInf (fun k => git a b k n)) ∧
    (n ∉ E → TiendeInf (fun k => git a b k n) ∧ EscapaExp a b H q n)

theorem cuenca_exacta (a b H K M L : Nat) (C : Int) (E : List Nat) (hb : 1 ≤ b)
    (hR : RetornoEn (2 * a + 3 * b - 1) H) (hQ : 0 < Q (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1)
    (hC : ∀ i, i < H → c (2 * a + 3 * b - 1) i ≤ C)
    (hM : 2 * C + (2 * a + 3 * b - 1) - 2 * a + 1 ≤ M)
    (hcert : certificado a b (3 ^ H) K M L E = true) :
    CuencaExacta a b H (P (2 * a + 3 * b - 1) H + 1) E := by
  have hS := GAB6.S_ge_3 _ H hR hQ
  unfold certificado at hcert
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    List.all_eq_true] at hcert
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcert
  have hL : ∀ x, x ∈ E → x ≤ L ∧ g a b x ∈ E := by
    intro x hx
    have := h1 x hx
    simpa using this
  have hback : ∀ x, 0 < x → g a b x ∈ E → x ∈ E := by
    intro x hx hg
    have hle := (hL _ hg).1
    have hx2 : x < 2 * L + 3 := by
      unfold g at hle; split at hle <;> omega
    have := h2 x (List.mem_range.mpr hx2)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq, decide_eq_false_iff_not] at this
    rcases this with (h | h) | h
    · omega
    · exact absurd hg h
    · exact h
  have hpos : ∀ x, 0 < x → 0 < g a b x := by
    intro x hx; unfold g; split <;> omega
  have hsigue : ∀ n, 0 < n → n ∉ E → ∀ k, 0 < git a b k n ∧ git a b k n ∉ E := by
    intro n h0 hn k
    induction k with
    | zero => exact ⟨h0, hn⟩
    | succ k ih => exact ⟨hpos _ ih.1, fun h => ih.2 (hback _ ih.1 h)⟩
  have hnuc : ∀ n, 0 < n → n ≤ M → n ∉ E → ∃ k0, ∃ m : Int, 0 < m ∧
      (git a b k0 n : Int) + 2 * a - 1 = 3 ^ H * m := by
    intro n h0 hn hE
    have := h3 n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · omega
    · exact absurd h hE
    · obtain ⟨j, hj1, hj2⟩ := toca_ok _ _ _ _ _ h
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hj2
      have hm' : ((git a b j n + 2 * a - 1 : Nat) : Int) = 3 ^ H * (m : Int) := by
        have := congrArg (Nat.cast : Nat → Int) hm
        rw [Int.natCast_mul, Int.natCast_pow] at this
        exact this
      have h5 : (git a b j n : Int) + 2 * a - 1 = 3 ^ H * (m : Int) := by omega
      refine ⟨j, m, ?_, h5⟩
      have : m ≠ 0 := by
        intro e; rw [e, Nat.mul_zero] at hm; omega
      omega
  have hdiv : ∀ n, 0 < n → n ∉ E → TiendeInf (fun k => git a b k n) := by
    intro n h0 hn
    apply (diverge_iff_alcanza a b H n hR hQ).mpr
    by_cases hy : 0 < (n : Int) + 2 * a - 1
    · by_cases ha : Alcanza (2 * a + 3 * b - 1) H ((n : Int) + 2 * a - 1)
      · obtain ⟨k, m, hm⟩ := ha
        have hp := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy k
        rw [hm] at hp
        exact ⟨k, m, GAB6.pos_factor _ m (Int.pow_pos (by decide)) hp, by
          rw [← puente_iter]; exact hm⟩
      · obtain ⟨k, _, hk⟩ := vuelve _ hS H hR C hC _ hy ha 0
        rw [puente_iter] at hk
        obtain ⟨p1, p2⟩ := hsigue n h0 hn k
        obtain ⟨k0, m, hm, e⟩ := hnuc _ p1 (by omega) p2
        exact ⟨k0 + k, m, hm, by rw [GAB10.git_add]; exact e⟩
    · by_cases hnM : n ≤ M
      · exact hnuc n h0 hnM hn
      · have hc0 := hC 0 (by have := hR.1; omega)
        rw [show c (2 * a + 3 * b - 1) 0 = 0 by rw [c]] at hc0
        omega
  intro n h0
  constructor
  · intro hn
    have hE : ∀ k, git a b k n ∈ E := by
      intro k
      induction k with
      | zero => exact hn
      | succ k ih => exact (hL _ ih).2
    have hnt : ¬ TiendeInf (fun k => git a b k n) := by
      intro ht
      obtain ⟨k, hk⟩ := ht L
      have h6 : L < git a b k n := hk k (Nat.le_refl _)
      have := (hL _ (hE k)).1
      omega
    refine ⟨?_, hnt⟩
    rcases dicotomia (g a b) n with h | h
    · exact h
    · exact absurd (fun B => by
        obtain ⟨k, hk⟩ := h B
        exact ⟨k, fun j hj => by
          show B < git a b j n
          rw [git_orb]; exact hk j hj⟩) hnt
  · intro hn
    have ht := hdiv n h0 hn
    exact ⟨ht, GAB15.exponencial_R1 a b H n hR hQ himp ht⟩

/-! ## 3. Los seis casos del apartado 7 de R1 -/

/-- Retorno puro en altura 1, 2 o 3 con los c_i leídos directamente. -/
theorem puro1 (S x : Int) (e1 : h S 0 = x) (h2 : x % 4 = 2) :
    RetornoEn S 1 ∧ Q S 1 = x / 2 ∧ P S 1 = 2 ∧ ∀ i, i < 1 → c S i ≤ 0 := by
  have c0 : c S 0 = 0 := by rw [c]
  have p1 : p S 1 = x := by show h S (c S 0) = x; rw [c0, e1]
  refine ⟨⟨by decide, by rw [p1]; exact Int.dvd_of_emod_eq_zero (by omega),
    fun i h3 h4 => by omega⟩, by unfold Q; rw [p1]; rfl, ?_, ?_⟩
  · show 1 + (1 + T S 0) = 2
    rw [T]
  · intro i hi
    rw [show i = 0 by omega, c0]; exact Int.le_refl _

theorem v2_impar (n : Nat) (hn : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  rw [dif_neg (by omega), if_neg (by omega)]

theorem ct_impar (S x : Int) (i : Nat) (e : h S (c S i) = x) (ho : x % 2 = 1) :
    p S (i + 1) = x ∧ c S (i + 1) = x ∧ T S (i + 1) = 1 + T S i := by
  have hv : v2 (h S (c S i)).natAbs = 0 := v2_impar _ (by omega)
  have c0 : c S 0 = 0 := by rw [c]
  have t0 : T S 0 = 0 := by rw [T]
  refine ⟨e, ?_, ?_⟩
  · rw [c, dif_pos (by omega), hv, c0, e]; omega
  · rw [T, dif_pos (by omega), hv, t0]; omega

theorem puro2 (S x y : Int) (e1 : h S 0 = x) (o1 : x % 2 = 1) (e2 : h S x = y)
    (h4 : y % 8 = 4) (hx : 0 ≤ x) :
    RetornoEn S 2 ∧ Q S 2 = y / 4 ∧ P S 2 = 4 ∧ ∀ i, i < 2 → c S i ≤ x := by
  have c0 : c S 0 = 0 := by rw [c]
  have t0 : T S 0 = 0 := by rw [T]
  obtain ⟨p1, c1, t1⟩ := ct_impar S x 0 (by rw [c0]; exact e1) o1
  rw [Nat.zero_add] at p1 c1 t1
  have p2 : p S 2 = y := by show h S (c S 1) = y; rw [c1, e2]
  refine ⟨⟨by decide, by rw [p2]; exact Int.dvd_of_emod_eq_zero (by omega), ?_⟩,
    by unfold Q; rw [p2]; rfl, ?_, ?_⟩
  · intro i h5 h6 hd
    rw [show i = 1 by omega, p1] at hd
    omega
  · show 2 + (1 + T S 1) = 4
    rw [t1, t0]
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with e | e <;> subst e <;> omega

theorem puro3 (S x y z : Int) (e1 : h S 0 = x) (o1 : x % 2 = 1) (e2 : h S x = y)
    (o2 : y % 2 = 1) (e3 : h S y = z) (h8 : z % 16 = 8) (hx : 0 ≤ x) (hy : x ≤ y) :
    RetornoEn S 3 ∧ Q S 3 = z / 8 ∧ P S 3 = 6 ∧ ∀ i, i < 3 → c S i ≤ y := by
  have c0 : c S 0 = 0 := by rw [c]
  have t0 : T S 0 = 0 := by rw [T]
  obtain ⟨p1, c1, t1⟩ := ct_impar S x 0 (by rw [c0]; exact e1) o1
  rw [Nat.zero_add] at p1 c1 t1
  obtain ⟨p2, c2, t2⟩ := ct_impar S y 1 (by rw [c1]; exact e2) o2
  have c2' : c S 2 = y := c2
  have p3 : p S 3 = z := by show h S (c S 2) = z; rw [c2, e3]
  refine ⟨⟨by decide, by rw [p3]; exact Int.dvd_of_emod_eq_zero (by omega), ?_⟩,
    by unfold Q; rw [p3]; rfl, ?_, ?_⟩
  · intro i h5 h6 hd
    have : i = 1 ∨ i = 2 := by omega
    rcases this with e | e
    · rw [e, p1] at hd; omega
    · rw [e, p2] at hd; omega
  · show 3 + (1 + T S 2) = 6
    rw [t2, t1, t0]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with e | e | e <;> subst e <;> omega

/-- s = 7, (a,b) = (2,1). -/
theorem cuenca_s7 : CuencaExacta 2 1 1 3 [2] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro1 6 2 (by decide) (by decide)
  have := cuenca_exacta 2 1 1 1 3 2 0 [2] (by decide) hR (by
    show 0 < Q 6 1; rw [hQ]; decide) (by show Q 6 1 % 2 = 1; rw [hQ]; decide) hC
    (by decide) (by decide)
  rw [show P (2 * ((2 : Nat) : Int) + 3 * ((1 : Nat) : Int) - 1) 1 = 2 from hP] at this
  exact this

/-- s = 8, (a,b) = (1,2). -/
theorem cuenca_s8 : CuencaExacta 1 2 1 3 [4, 6] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro1 7 2 (by decide) (by decide)
  have := cuenca_exacta 1 2 1 1 6 6 0 [4, 6] (by decide) hR (by
    show 0 < Q 7 1; rw [hQ]; decide) (by show Q 7 1 % 2 = 1; rw [hQ]; decide) hC
    (by decide) (by decide)
  rw [show P (2 * ((1 : Nat) : Int) + 3 * ((2 : Nat) : Int) - 1) 1 = 2 from hP] at this
  exact this

/-- s = 9, (a,b) = (0,3). -/
theorem cuenca_s9 : CuencaExacta 0 3 1 3 [1, 8] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro1 8 2 (by decide) (by decide)
  have := cuenca_exacta 0 3 1 1 9 8 0 [1, 8] (by decide) hR (by
    show 0 < Q 8 1; rw [hQ]; decide) (by show Q 8 1 % 2 = 1; rw [hQ]; decide) hC
    (by decide) (by decide)
  rw [show P (2 * ((0 : Nat) : Int) + 3 * ((3 : Nat) : Int) - 1) 1 = 2 from hP] at this
  exact this

/-- s = 23, (a,b) = (1,7). -/
theorem cuenca_s23 :
    CuencaExacta 1 7 2 5 [10, 13, 20, 21, 22, 25, 28, 32, 33, 38, 40, 50] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro2 22 7 12 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have := cuenca_exacta 1 7 2 4 35 50 7 [10, 13, 20, 21, 22, 25, 28, 32, 33, 38, 40, 50]
    (by decide) hR (by show 0 < Q 22 2; rw [hQ]; decide)
    (by show Q 22 2 % 2 = 1; rw [hQ]; decide) hC (by decide) (by decide +kernel)
  rw [show P (2 * ((1 : Nat) : Int) + 3 * ((7 : Nat) : Int) - 1) 2 = 4 from hP] at this
  exact this

/-- s = 24, (a,b) = (0,8). -/
theorem cuenca_s24 : CuencaExacta 0 8 2 5 [1, 15, 22, 24] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro2 23 7 12 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have := cuenca_exacta 0 8 2 7 38 24 7 [1, 15, 22, 24]
    (by decide) hR (by show 0 < Q 23 2; rw [hQ]; decide)
    (by show Q 23 2 % 2 = 1; rw [hQ]; decide) hC (by decide) (by decide +kernel)
  rw [show P (2 * ((0 : Nat) : Int) + 3 * ((8 : Nat) : Int) - 1) 2 = 4 from hP] at this
  exact this

/-- s = 36, (a,b) = (0,12). -/
theorem cuenca_s36 : CuencaExacta 0 12 3 7 [1, 23, 34, 36] := by
  obtain ⟨hR, hQ, hP, hC⟩ := puro3 35 11 19 24 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have := cuenca_exacta 0 12 3 19 74 36 19 [1, 23, 34, 36]
    (by decide) hR (by show 0 < Q 35 3; rw [hQ]; decide)
    (by show Q 35 3 % 2 = 1; rw [hQ]; decide) hC (by decide) (by decide +kernel)
  rw [show P (2 * ((0 : Nat) : Int) + 3 * ((12 : Nat) : Int) - 1) 3 = 6 from hP] at this
  exact this

end GABR1

namespace GABR2
open GAB4 GAB5 GAB6 GAB10 GAB16 GABR1

/-! ## P1. Certificado finito del ciclo ascendente -/

/-- (2/3)-lema: si 3^l·x ≤ 5^l·s y 2^l ≤ p, entonces x⁴ ≤ p³·s⁴, porque (5/3)⁴ < 2³. -/
theorem clave (x s p l : Nat) (h1 : 3 ^ l * x ≤ 5 ^ l * s) (h2 : 2 ^ l ≤ p) :
    x ^ 4 ≤ p ^ 3 * s ^ 4 := by
  have a1 := Nat.pow_le_pow_left h1 4
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm l 4,
    Nat.pow_mul, Nat.pow_mul] at a1
  have a2 : (5 ^ 4) ^ l ≤ (3 ^ 4) ^ l * (2 ^ l) ^ 3 := by
    rw [← Nat.pow_mul 2 l 3, Nat.mul_comm l 3, Nat.pow_mul 2 3 l, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) l
  have a3 := Nat.pow_le_pow_left h2 3
  have a4 : (3 ^ 4) ^ l * x ^ 4 ≤ (3 ^ 4) ^ l * (p ^ 3 * s ^ 4) :=
    calc (3 ^ 4) ^ l * x ^ 4 ≤ (5 ^ 4) ^ l * s ^ 4 := a1
      _ ≤ (3 ^ 4) ^ l * (2 ^ l) ^ 3 * s ^ 4 := Nat.mul_le_mul_right _ a2
      _ ≤ (3 ^ 4) ^ l * p ^ 3 * s ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a3)
      _ = _ := by rw [Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left a4 (Nat.pow_pos (by decide))

theorem raiz4 (x y : Nat) (h : x ^ 4 ≤ y ^ 4) : x ≤ y := by
  apply Nat.not_lt.mp
  intro hlt
  have := Nat.pow_lt_pow_left hlt (show 4 ≠ 0 by decide)
  omega

/-- Los dos casos de R1 §3: p pequeño da x ≤ 8s⁴; p grande da 2x ≤ p. -/
theorem dos_casos (x s p l : Nat) (h1 : 3 ^ l * x ≤ 5 ^ l * s) (h2 : 2 ^ l ≤ p) :
    (p ≤ 16 * s ^ 4 ∧ x ≤ 8 * s ^ 4) ∨ 2 * x ≤ p := by
  have hk := clave x s p l h1 h2
  by_cases hp : p ≤ 16 * s ^ 4
  · refine Or.inl ⟨hp, raiz4 _ _ (Nat.le_trans hk ?_)⟩
    calc p ^ 3 * s ^ 4 ≤ (16 * s ^ 4) ^ 3 * s ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 3)
      _ = (8 * s ^ 4) ^ 4 := by
          generalize s ^ 4 = w
          rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ]
  · refine Or.inr (raiz4 _ _ ?_)
    calc (2 * x) ^ 4 = 16 * x ^ 4 := by rw [Nat.mul_pow]
      _ ≤ 16 * (p ^ 3 * s ^ 4) := Nat.mul_le_mul_left _ hk
      _ = p ^ 3 * (16 * s ^ 4) := by ac_rfl
      _ ≤ p ^ 3 * p := Nat.mul_le_mul_left _ (by omega)
      _ = p ^ 4 := by rw [← Nat.pow_succ]

/-- **Cota de R1 §3.** Antes del retorno, 0 ≤ c_i ≤ 20·S⁴. -/
theorem cota_20 (S : Int) (hS : 3 ≤ S) (H : Nat)
    (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i) (i : Nat) (hi : i < H) :
    0 ≤ c S i ∧ c S i ≤ 20 * S ^ 4 := by
  refine ⟨c_nonneg S (by omega) i, ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : Nat, S = s := ⟨S.toNat, by omega⟩
  have hs4 : (0 : Int) ≤ (s : Int) ^ 4 := Int.pow_nonneg (by omega)
  induction i with
  | zero => rw [show c (s : Int) 0 = 0 by rw [c]]; omega
  | succ i ih =>
    have hi1 := ih (by omega)
    obtain ⟨l, u, hl, hp, ho, hc⟩ := paso_rec _ i (hnr _ (by omega) hi)
    have hpd : p (s : Int) (i + 1) = (2 * c (s : Int) i + s) / 3 := rfl
    have hci := c_nonneg (s : Int) (by omega) i
    have hcl := c_nonneg (s : Int) (by omega) l
    have hpp : 0 < p (s : Int) (i + 1) := by omega
    have hu : 0 < u := pos_factor (2 ^ l) u (Int.pow_pos (by decide)) (by rw [← hp]; exact hpp)
    have h2l : (2 : Int) ^ l ≤ p (s : Int) (i + 1) := by
      rw [hp]
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ u by omega)
        (show (0 : Int) ≤ 2 ^ l from Int.le_of_lt (Int.pow_pos (by decide)))
      omega
    have hcr := GAB7.crecimiento_hasta (s : Int) (by omega) H hnr l (by omega) l (Nat.le_refl _)
    obtain ⟨x, hx⟩ : ∃ x : Nat, 2 * c (s : Int) l + s = x := ⟨(2 * c (s : Int) l + s).toNat, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q : Nat, p (s : Int) (i + 1) = q := ⟨(p (s : Int) (i + 1)).toNat, by omega⟩
    rw [hx] at hcr
    rw [hq] at h2l
    have k := dos_casos x s q l (by exact_mod_cast hcr) (by exact_mod_cast h2l)
    have e4 : ((s ^ 4 : Nat) : Int) = (s : Int) ^ 4 := Int.natCast_pow s 4
    rcases k with ⟨k1, k2⟩ | k1 <;> omega

/-- Repetición: si no hay retorno en los niveles 1..10S⁴+1, dos de esos c coinciden. -/
theorem repeticion (S : Int) (hS : 3 ≤ S)
    (hnr : ∀ i, 1 ≤ i → i ≤ 10 * S.toNat ^ 4 + 1 → ¬ (2 : Int) ^ i ∣ p S i) :
    ∃ i k, 1 ≤ i ∧ i < k ∧ k ≤ 10 * S.toNat ^ 4 + 1 ∧ c S i = c S k := by
  apply Classical.byContradiction
  intro hno
  have hnr' : ∀ i, 1 ≤ i → i < 10 * S.toNat ^ 4 + 2 → ¬ (2 : Int) ^ i ∣ p S i :=
    fun i h1 h2 => hnr i h1 (by omega)
  have e4 : ((S.toNat ^ 4 : Nat) : Int) = S ^ 4 := by
    rw [Int.natCast_pow, show ((S.toNat : Nat) : Int) = S by omega]
  have hpos : 0 < S.toNat ^ 4 := Nat.pow_pos (by omega)
  have dat : ∀ j, j ≤ 10 * S.toNat ^ 4 →
      0 ≤ c S (j + 1) ∧ c S (j + 1) ≤ 20 * S ^ 4 ∧ c S (j + 1) % 2 = 1 := fun j hj =>
    ⟨(cota_20 S hS _ hnr' (j + 1) (by omega)).1, (cota_20 S hS _ hnr' (j + 1) (by omega)).2,
      c_impar S _ hnr' (j + 1) (by omega) (by omega)⟩
  have := GAB14.palomar (10 * S.toNat ^ 4 - 1) (fun j => (c S (j + 1) / 2).toNat)
    (10 * S.toNat ^ 4)
    (fun j hj => by have := dat j hj; show (c S (j + 1) / 2).toNat ≤ _; omega)
    (fun i j hij hj he => by
      have d1 := dat i (by omega)
      have d2 := dat j hj
      have he' : (c S (i + 1) / 2).toNat = (c S (j + 1) / 2).toNat := he
      exact hno ⟨i + 1, j + 1, by omega, by omega, by omega, by omega⟩)
  omega

/-- A altura positiva las reglas solo dependen de z: se pueden desplazar. -/
theorem paso_sube (S : Int) (j D : Nat) (z : Int) (e : Nat × Int)
    (hp : paso S (j + 1, z) = some e) : paso S (j + 1 + D, z) = some (e.1 + D, e.2) := by
  rw [show j + 1 + D = j + D + 1 by omega]
  by_cases hz : z % 2 = 0
  · have h' : (if z % 2 = 0 then some (j, 3 * z / 2) else some (j + 2, h S z)) = some e := hp
    rw [if_pos hz] at h'
    obtain rfl := Option.some.inj h'
    show (if z % 2 = 0 then _ else _) = _
    rw [if_pos hz]
  · have h' : (if z % 2 = 0 then some (j, 3 * z / 2) else some (j + 2, h S z)) = some e := hp
    rw [if_neg hz] at h'
    obtain rfl := Option.some.inj h'
    show (if z % 2 = 0 then _ else some (j + D + 2, _)) = _
    rw [if_neg hz, show j + D + 2 = j + 2 + D by omega]

theorem T_ge_hasta (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (d i : Nat) (hi : i + d < H) : T S i + d ≤ T S (i + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    obtain ⟨l, u, _, _, _, _, hT⟩ := paso_rec_T S (i + d) (hnr _ (by omega) hi)
    have := ih (by omega)
    rw [show i + (d + 1) = i + d + 1 by omega, hT]; omega

/-- **El tramo se repite.** Si no hay retorno hasta k y c_i = c_k con 1 ≤ i < k, entonces
    para todo t ≥ T_i la altura es positiva, y T_k − T_i pasos después el contador tiene
    el mismo desplazamiento y k − i niveles más. -/
theorem tramo_repite (S : Int) (i k : Nat) (h1 : 1 ≤ i) (hik : i < k)
    (hnr : ∀ j, 1 ≤ j → j ≤ k → ¬ (2 : Int) ^ j ∣ p S j) (hc : c S i = c S k) (t : Nat)
    (ht : T S i ≤ t) :
    ∃ j z, contador S t = some (j + 1, z) ∧
      contador S (t + (T S k - T S i)) = some (j + 1 + (k - i), z) := by
  have hnr' : ∀ j, 1 ≤ j → j < k + 1 → ¬ (2 : Int) ^ j ∣ p S j :=
    fun j h2 h3 => hnr j h2 (by omega)
  have vi := llegada S (k + 1) hnr' i (by omega)
  have vk := llegada S (k + 1) hnr' k (by omega)
  have hT := T_ge_hasta S (k + 1) hnr' (k - i) i (by omega)
  rw [show i + (k - i) = k by omega] at hT
  have hT0 := T_ge_hasta S (k + 1) hnr' i 0 (by omega)
  rw [Nat.zero_add] at hT0
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t = T S i
    · subst e
      refine ⟨i - 1, c S i, ?_, ?_⟩
      · rw [show i - 1 + 1 = i by omega]; exact vi.1
      · rw [show T S i + (T S k - T S i) = T S k by omega,
          show i - 1 + 1 + (k - i) = k by omega, hc]; exact vk.1
    · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      obtain ⟨j, z, a1, a2⟩ := ih r (by omega) (by omega)
      have hpos : ∃ j' z', contador S (r + 1) = some (j' + 1, z') := by
        by_cases hk : r + 1 ≤ T S k
        · obtain ⟨j', z', q, _⟩ := vk.2 (r + 1) (by omega) hk
          exact ⟨j', z', q⟩
        · obtain ⟨j', z', _, q⟩ := ih (r + 1 - (T S k - T S i)) (by omega) (by omega)
          rw [show r + 1 - (T S k - T S i) + (T S k - T S i) = r + 1 by omega] at q
          exact ⟨j' + (k - i), z', by rw [q]; congr 2; omega⟩
      obtain ⟨j', z', q⟩ := hpos
      refine ⟨j', z', q, ?_⟩
      have b1 : contador S (r + 1) = paso S (j + 1, z) := corre_suc S r _ _ a1
      have b2 : contador S (r + (T S k - T S i) + 1) = paso S (j + 1 + (k - i), z) :=
        corre_suc S _ _ _ a2
      rw [show r + 1 + (T S k - T S i) = r + (T S k - T S i) + 1 by omega, b2]
      exact paso_sube S j (k - i) z (j' + 1, z') (by rw [← b1]; exact q)

/-- **Validez del certificado.** Una repetición sin retorno previo prueba que no hay retorno. -/
theorem certificado_valido (S : Int) (i k : Nat) (h1 : 1 ≤ i) (hik : i < k)
    (hnr : ∀ j, 1 ≤ j → j ≤ k → ¬ (2 : Int) ^ j ∣ p S j) (hc : c S i = c S k) :
    SinRetorno S := by
  apply (ascendente_iff S).1
  intro t h0
  by_cases ht : T S i ≤ t
  · obtain ⟨j, z, h, _⟩ := tramo_repite S i k h1 hik hnr hc t ht
    exact ⟨j, z, h⟩
  · obtain ⟨j, z, h, _⟩ := (llegada S (k + 1) (fun j h2 h3 => hnr j h2 (by omega)) i
      (by omega)).2 t h0 (by omega)
    exact ⟨j, z, h⟩

/-- **Certificado finito (R1 §1).** Para S = s − 1 ≥ 3 bastan 10·S⁴ + 1 niveles: o hay retorno
    en uno de ellos, o hay en ellos una repetición y no hay retorno nunca. -/
theorem certificado_finito (S : Int) (hS : 3 ≤ S) :
    (∃ H, H ≤ 10 * S.toNat ^ 4 + 1 ∧ RetornoEn S H) ∨
    (∃ i k, 1 ≤ i ∧ i < k ∧ k ≤ 10 * S.toNat ^ 4 + 1 ∧ c S i = c S k ∧ SinRetorno S) := by
  by_cases hR : ∃ H, H ≤ 10 * S.toNat ^ 4 + 1 ∧ RetornoEn S H
  · exact Or.inl hR
  · right
    have hnr : ∀ i, 1 ≤ i → i ≤ 10 * S.toNat ^ 4 + 1 → ¬ (2 : Int) ^ i ∣ p S i := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        exact fun h1 h2 hd => hR ⟨i, h2, h1, hd, fun j hj hji => ih j hji hj (by omega)⟩
    obtain ⟨i, k, h1, h2, h3, h4⟩ := repeticion S hS hnr
    exact ⟨i, k, h1, h2, h3, h4, certificado_valido S i k h1 h2
      (fun j a b => hnr j a (by omega)) h4⟩

/-! ## P2. El caso (a, b) = (0, 0), es decir s = 0 -/

theorem impar_no_div (i : Nat) (h1 : 1 ≤ i) (x : Int) (hx : x % 2 = 1) : ¬ (2 : Int) ^ i ∣ x := by
  rintro ⟨m, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  have := pow2_par d m
  omega

theorem c_s0 (i : Nat) : p (-1) (i + 1) = -1 ∧ c (-1) (i + 1) = -1 := by
  induction i with
  | zero =>
    obtain ⟨a, b, _⟩ := ct_impar (-1) (-1) 0 (by rw [show c (-1) 0 = 0 by rw [c]]; decide) (by decide)
    exact ⟨a, b⟩
  | succ i ih =>
    obtain ⟨a, b, _⟩ := ct_impar (-1) (-1) (i + 1) (by rw [ih.2]; decide) (by decide)
    exact ⟨a, b⟩

/-- En s = 0 no hay retorno: el contador sube siempre. -/
theorem sin_retorno_s0 : SinRetorno (-1) := by
  intro i h1
  obtain ⟨d, rfl⟩ : ∃ d, i = d + 1 := ⟨i - 1, by omega⟩
  rw [(c_s0 d).1]
  exact impar_no_div _ h1 _ (by decide)

/-- Fórmula exacta de F (R1 §5): v + T_v + 1 pasos llevan y a ⌊(2(y + c_v) + S)/3⌋. -/
theorem formula_F (S : Int) (H : Nat) (hnr : ∀ i, 1 ≤ i → i < H → ¬ (2 : Int) ^ i ∣ p S i)
    (y : Int) (h0 : y ≠ 0) (hv : v2 y.natAbs < H) :
    fit S (1 + (T S (v2 y.natAbs) + v2 y.natAbs)) y = (2 * (y + c S (v2 y.natAbs)) + S) / 3 ∧
      (y + c S (v2 y.natAbs)) % 2 = 1 := by
  obtain ⟨u, hu, ho⟩ := v2_int y h0
  generalize v2 y.natAbs = v at hu hv ⊢
  have hw : (y + c S v) % 2 = 1 := by
    cases v with
    | zero =>
      have e0 : c S 0 = 0 := by rw [c]
      rw [Int.pow_zero, Int.one_mul] at hu
      omega
    | succ v =>
      have := c_impar S H hnr (v + 1) (by omega) hv
      have := pow2_par v u
      omega
  refine ⟨?_, hw⟩
  have e : fit S (T S v + v) y = c S v + y := by
    have h1 : fit S v y = 3 ^ v * u := by
      have := bajada S v u
      rw [← hu] at this
      exact this
    rw [GAB4.fit_add, h1, copia_T S H hnr v hv u ho, ← hu]
  rw [GAB4.fit_add, e, Int.add_comm (c S v) y]
  show f S (y + c S v) = _
  unfold f
  rw [if_neg (by omega)]

theorem baja_a_cero (N : Nat) : ∀ y : Int, 0 ≤ y → y.toNat ≤ N → ∃ k, fit (-1) k y = 0 := by
  induction N with
  | zero => intro y h1 h2; exact ⟨0, by show y = 0; omega⟩
  | succ N ih =>
    intro y h1 h2
    by_cases h0 : y = 0
    · exact ⟨0, h0⟩
    · obtain ⟨e, ho⟩ := formula_F (-1) (v2 y.natAbs + 1)
        (fun i a _ => sin_retorno_s0 i a) y h0 (Nat.lt_succ_self _)
      have hc : c (-1) (v2 y.natAbs) = 0 ∨ c (-1) (v2 y.natAbs) = -1 := by
        cases v2 y.natAbs with
        | zero => left; rw [c]
        | succ i => right; exact (c_s0 i).2
      obtain ⟨k, hk⟩ := ih ((2 * (y + c (-1) (v2 y.natAbs)) + -1) / 3)
        (by rcases hc with h | h <;> rw [h] at ho ⊢ <;> omega)
        (by rcases hc with h | h <;> rw [h] at ho ⊢ <;> omega)
      exact ⟨k + (1 + (T (-1) (v2 y.natAbs) + v2 y.natAbs)), by rw [GAB4.fit_add, e]; exact hk⟩

/-- **s = 0.** Con (a, b) = (0, 0), toda semilla n ≥ 1 llega al punto fijo 1. -/
theorem todo_a_uno (n : Nat) (hn : 1 ≤ n) : ∃ k, git 0 0 k n = 1 := by
  obtain ⟨k, hk⟩ := baja_a_cero n ((n : Int) - 1) (by omega) (by omega)
  refine ⟨k, ?_⟩
  have := puente_iter 0 0 n k
  rw [show (2 * ((0 : Nat) : Int) + 3 * ((0 : Nat) : Int) - 1) = -1 by decide,
    show ((n : Int) + 2 * ((0 : Nat) : Int) - 1) = (n : Int) - 1 by omega, hk] at this
  omega

theorem fijo_uno : g 0 0 1 = 1 ∧ g 0 0 0 = 0 := by decide

/-- El único ciclo de enteros positivos en (0, 0) es el punto fijo 1. -/
theorem ciclos_s0 (n d : Nat) (hn : 1 ≤ n) (hd : 0 < d) (h : git 0 0 d n = n) : n = 1 := by
  obtain ⟨k, hk⟩ := todo_a_uno n hn
  have h1 : ∀ j, git 0 0 j 1 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => show g 0 0 (git 0 0 j 1) = 1; rw [ih]; rfl
  have h2 : ∀ q, git 0 0 (q * d) n = n := by
    intro q
    induction q with
    | zero => rw [Nat.zero_mul]; rfl
    | succ q ih => rw [Nat.succ_mul, GAB10.git_add, h, ih]
  have h3 := h2 (k + 1)
  have h4 : k ≤ (k + 1) * d := Nat.le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hd)
  rw [show (k + 1) * d = ((k + 1) * d - k) + k by omega, GAB10.git_add, hk, h1] at h3
  exact h3.symm

/-- Sin retorno, toda órbita acaba en un ciclo, ahora para todo (a, b). -/
theorem ascendente_todo_ciclos (a b : Nat) (hn : SinRetorno (2 * a + 3 * b - 1)) (n : Nat) :
    AcabaEnCiclo (g a b) n := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    by_cases h1 : n = 0
    · subst h1; exact ciclo_de_repite _ 0 0 1 (by decide) (by decide)
    · obtain ⟨k, hk⟩ := todo_a_uno n (by omega)
      rw [git_orb] at hk
      refine ciclo_de_repite _ n k (k + 1) (by omega) ?_
      show _ = g 0 0 (orb (g 0 0) n k)
      rw [hk]; rfl
  · exact todo_ciclos a b h0 (fun ⟨H, hR, _⟩ => hn H hR.1 hR.2.1) n

/-! ## P3. Rupturas en 2, 4 y 6 pasos -/

/-- x_i = h^i(0). -/
def xh (S : Int) : Nat → Int
  | 0 => 0
  | i + 1 => h S (xh S i)

theorem c_puro (S : Int) (i : Nat) (ho : ∀ j, 1 ≤ j → j ≤ i → xh S j % 2 = 1) :
    c S i = xh S i ∧ T S i = i := by
  induction i with
  | zero => exact ⟨by rw [c]; rfl, by rw [T]⟩
  | succ i ih =>
    obtain ⟨a, b⟩ := ih (fun j h1 h2 => ho j h1 (by omega))
    obtain ⟨_, q, r⟩ := ct_impar S (xh S (i + 1)) i (by rw [a]; rfl) (ho _ (by omega) (by omega))
    exact ⟨q, by rw [r, b]; omega⟩

/-- **Retorno puro.** El primer retorno dura P = 2H si y solo si x_1, …, x_{H−1} son
    impares y 2^H divide a x_H. En ese caso Q = x_H / 2^H. -/
theorem puro_iff (S : Int) (H : Nat) :
    (RetornoEn S H ∧ P S H = 2 * H) ↔
      (1 ≤ H ∧ (∀ j, 1 ≤ j → j < H → xh S j % 2 = 1) ∧ (2 : Int) ^ H ∣ xh S H) := by
  constructor
  · rintro ⟨⟨h1, hd, hnr⟩, hP⟩
    obtain ⟨i, rfl⟩ : ∃ i, H = i + 1 := ⟨H - 1, by omega⟩
    have hT : T S i = i := by
      have : P S (i + 1) = i + 1 + (1 + T S i) := rfl
      omega
    have todo : ∀ j, j ≤ i → c S j = xh S j ∧ (1 ≤ j → xh S j % 2 = 1) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨by rw [c]; rfl, fun h => absurd h (by omega)⟩
      | succ j ih =>
        intro hj
        have hcj := (ih (by omega)).1
        obtain ⟨l, u, _, hp, ho, hc, hT'⟩ := paso_rec_T S j (hnr _ (by omega) (by omega))
        have t1 := T_ge_hasta S (i + 1) hnr j 0 (by omega)
        have t2 := T_ge_hasta S (i + 1) hnr (i - (j + 1)) (j + 1) (by omega)
        rw [show j + 1 + (i - (j + 1)) = i by omega] at t2
        rw [Nat.zero_add] at t1
        have hl : l = 0 := by omega
        subst hl
        have hx : p S (j + 1) = xh S (j + 1) := by show h S (c S j) = _; rw [hcj]; rfl
        rw [Int.pow_zero, Int.one_mul, hx] at hp
        rw [hx, show c S 0 = 0 by rw [c]] at hc
        exact ⟨by omega, fun _ => by omega⟩
    refine ⟨h1, fun j h2 h3 => (todo j (by omega)).2 h2, ?_⟩
    have hx : p S (i + 1) = xh S (i + 1) := by
      show h S (c S i) = _; rw [(todo i (Nat.le_refl _)).1]; rfl
    rw [← hx]; exact hd
  · rintro ⟨h1, ho, hd⟩
    obtain ⟨i, rfl⟩ : ∃ i, H = i + 1 := ⟨H - 1, by omega⟩
    have px : ∀ j, j ≤ i → p S (j + 1) = xh S (j + 1) := by
      intro j hj
      show h S (c S j) = _
      rw [(c_puro S j (fun q a b => ho q a (by omega))).1]; rfl
    refine ⟨⟨h1, by rw [px i (Nat.le_refl _)]; exact hd, fun j h2 h3 => ?_⟩, ?_⟩
    · obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
      rw [px q (by omega)]
      exact impar_no_div _ h2 _ (ho _ h2 h3)
    · show i + 1 + (1 + T S i) = _
      rw [(c_puro S i (fun q a b => ho q a (by omega))).2]; omega

theorem Q_puro (S : Int) (H : Nat) (hR : RetornoEn S H) (hP : P S H = 2 * H) :
    Q S H = xh S H / 2 ^ H := by
  obtain ⟨h1, ho, _⟩ := (puro_iff S H).1 ⟨hR, hP⟩
  obtain ⟨i, rfl⟩ : ∃ i, H = i + 1 := ⟨H - 1, by omega⟩
  have : p S (i + 1) = xh S (i + 1) := by
    show h S (c S i) = _
    rw [(c_puro S i (fun q a b => ho q a (by omega))).1]; rfl
  unfold Q; rw [this]

/-- El primer retorno dura al menos 2H. -/
theorem P_ge (S : Int) (H : Nat) (hR : RetornoEn S H) : 2 * H ≤ P S H := by
  obtain ⟨h1, _, hnr⟩ := hR
  have := T_ge_hasta S H hnr (H - 1) 0 (by omega)
  rw [Nat.zero_add] at this
  show 2 * H ≤ H + (1 + T S (H - 1))
  omega

/-- **Forma del recorrido.** P = 2, 4 o 6 obliga a H = 1, 2 o 3. -/
theorem forma_corta (S : Int) (H : Nat) (hR : RetornoEn S H)
    (hP : P S H = 2 ∨ P S H = 4 ∨ P S H = 6) : P S H = 2 * H := by
  have hge := P_ge S H hR
  have h1 := hR.1
  have t0 : T S 0 = 0 := by rw [T]
  by_cases e1 : H = 1
  · subst e1; show 1 + (1 + T S 0) = 2; rw [t0]
  · by_cases e2 : H = 2
    · subst e2
      obtain ⟨l, u, hl, _, _, _, hT⟩ := paso_rec_T S 0 (hR.2.2 1 (by omega) (by omega))
      have hl0 : l = 0 := by omega
      subst hl0
      have hT1 : T S 1 = 1 := by
        have : T S (0 + 1) = T S 1 := rfl
        omega
      show 2 + (1 + T S 1) = 4
      rw [hT1]
    · omega

/-- Ruptura en el primer retorno, con duración exactamente N. -/
def RupturaEn (S : Int) (N : Nat) : Prop := ∃ H, RetornoEn S H ∧ P S H = N ∧ Q S H % 2 = 1

/-- Criterio de R1 §7 para P = 2H con H ≤ 3: x_1..x_{H−1} impares y x_H ≡ 2^H mód 2^(H+1). -/
theorem ruptura_corta_iff (S : Int) (H : Nat) (h1 : 1 ≤ H) (h3 : H ≤ 3) :
    RupturaEn S (2 * H) ↔
      (∀ j, 1 ≤ j → j < H → xh S j % 2 = 1) ∧ (2 : Int) ^ H ∣ xh S H ∧
        (xh S H / 2 ^ H) % 2 = 1 := by
  constructor
  · rintro ⟨H', hR, hP, hQ⟩
    have hf := forma_corta S H' hR (by omega)
    have e : H' = H := by omega
    subst e
    obtain ⟨_, a, b⟩ := (puro_iff S H').1 ⟨hR, hf⟩
    exact ⟨a, b, by rw [← Q_puro S H' hR hf]; exact hQ⟩
  · rintro ⟨a, b, d⟩
    obtain ⟨hR, hP⟩ := (puro_iff S H).2 ⟨h1, a, b⟩
    exact ⟨H, hR, hP, by rw [Q_puro S H hR hP]; exact d⟩

/-- **Traslación.** Sumar 2·6^H a s cambia x_i en 2^(H+1)·3^(H−i)·(3^i − 2^i), para i ≤ H. -/
theorem traslacion_s (S : Int) (H i : Nat) (hi : i ≤ H) :
    xh (S + 2 * 6 ^ H) i = xh S i + 2 ^ (H + 1) * (3 ^ (H - i) * (3 ^ i - 2 ^ i)) := by
  induction i with
  | zero => simp [xh]
  | succ i ih =>
    have e := ih (by omega)
    show h (S + 2 * 6 ^ H) (xh (S + 2 * 6 ^ H) i) = h S (xh S i) + _
    rw [e]
    have e6 : (2 : Int) * 6 ^ H = 3 * (2 ^ (H + 1) * (3 ^ (H - (i + 1)) * 3 ^ i)) := by
      have a : (6 : Int) ^ H = 2 ^ H * 3 ^ H := by rw [← Int.mul_pow]; rfl
      have b : (3 : Int) ^ H = 3 ^ (H - (i + 1)) * (3 ^ i * 3) := by
        rw [← Int.pow_succ, ← Int.pow_add, show H - (i + 1) + (i + 1) = H by omega]
      rw [a, b, Int.pow_succ]; ac_rfl
    have e3 : (3 : Int) ^ (H - i) = 3 * 3 ^ (H - (i + 1)) := by
      rw [show H - i = H - (i + 1) + 1 by omega, Int.pow_succ, Int.mul_comm]
    rw [e6, e3, Int.pow_succ 3 i, Int.pow_succ 2 i]
    generalize (2 : Int) ^ (H + 1) = A
    generalize (3 : Int) ^ (H - (i + 1)) = B
    generalize (3 : Int) ^ i = C
    generalize (2 : Int) ^ i = D
    have x1 : A * (3 * B * (C - D)) = 3 * (A * (B * C)) - 3 * (A * (B * D)) := by
      rw [Int.mul_sub, Int.mul_sub]
      congr 1 <;> ac_rfl
    have x2 : A * (B * (C * 3 - D * 2)) = 3 * (A * (B * C)) - 2 * (A * (B * D)) := by
      rw [Int.mul_sub, Int.mul_sub]
      congr 1 <;> ac_rfl
    rw [x1, x2]
    unfold h
    omega

/-- La traslación conserva la ruptura de P = 2H (H ≤ 3). -/
theorem ruptura_traslada (S : Int) (H : Nat) (h1 : 1 ≤ H) (h3 : H ≤ 3) :
    RupturaEn (S + 2 * 6 ^ H) (2 * H) ↔ RupturaEn S (2 * H) := by
  rw [ruptura_corta_iff _ H h1 h3, ruptura_corta_iff _ H h1 h3]
  have : H = 1 ∨ H = 2 ∨ H = 3 := by omega
  have t := fun i hi => traslacion_s S H i hi
  have par : ∀ j, j < H → (xh (S + 2 * 6 ^ H) j % 2 = 1 ↔ xh S j % 2 = 1) := by
    intro j hj
    rw [t j (by omega)]
    have := pow2_par H (3 ^ (H - j) * (3 ^ j - 2 ^ j))
    omega
  have fin : ((2 : Int) ^ H ∣ xh (S + 2 * 6 ^ H) H ∧ (xh (S + 2 * 6 ^ H) H / 2 ^ H) % 2 = 1) ↔
      ((2 : Int) ^ H ∣ xh S H ∧ (xh S H / 2 ^ H) % 2 = 1) := by
    rw [t H (Nat.le_refl _)]
    rcases this with e | e | e <;> subst e <;> simp only [Int.reducePow, Nat.reduceAdd] <;> omega
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun j x y => (par j y).1 (a j x y), fin.1 b⟩
  · rintro ⟨a, b⟩; exact ⟨fun j x y => (par j y).2 (a j x y), fin.2 b⟩

theorem ruptura_mod (H : Nat) (h1 : 1 ≤ H) (h3 : H ≤ 3) (r : Int) (k : Nat) :
    RupturaEn (r + 2 * 6 ^ H * k) (2 * H) ↔ RupturaEn r (2 * H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← ruptura_traslada (r + 2 * 6 ^ H * k) H h1 h3,
      show r + 2 * 6 ^ H * ((k + 1 : Nat) : Int) = r + 2 * 6 ^ H * k + 2 * 6 ^ H by
        rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]]

/-- Forma comprobable del criterio. -/
def criterio (H : Nat) (S : Int) : Bool :=
  (List.range H).all (fun j => j == 0 || xh S j % 2 == 1) && xh S H % 2 ^ (H + 1) == 2 ^ H

theorem criterio_ok (H : Nat) (h1 : 1 ≤ H) (h3 : H ≤ 3) (S : Int) :
    criterio H S = true ↔ RupturaEn S (2 * H) := by
  rw [ruptura_corta_iff S H h1 h3]
  unfold criterio
  rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  have e : xh S H % 2 ^ (H + 1) = 2 ^ H ↔ (2 : Int) ^ H ∣ xh S H ∧ (xh S H / 2 ^ H) % 2 = 1 := by
    have : H = 1 ∨ H = 2 ∨ H = 3 := by omega
    rcases this with e | e | e <;> subst e <;> simp only [Int.reducePow, Nat.reduceAdd] <;> omega
  rw [e]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun j x y => ?_, b⟩
    have := a j (List.mem_range.2 y)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    omega
  · rintro ⟨a, b⟩
    refine ⟨fun j hj => ?_, b⟩
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases h0 : j = 0
    · exact Or.inl h0
    · exact Or.inr (a j (by omega) (List.mem_range.1 hj))

/-- Paso de los residuos a todo s ≥ 1, dada la comprobación de un periodo M = 2·6^H. -/
theorem tabla (H M : Nat) (L : List Nat) (h1 : 1 ≤ H) (h3 : H ≤ 3) (hM : (M : Int) = 2 * 6 ^ H)
    (hc : (List.range M).all (fun r => criterio H ((r : Int) - 1) == L.contains r) = true)
    (s : Nat) : RupturaEn ((s : Int) - 1) (2 * H) ↔ s % M ∈ L := by
  have hM0 : 0 < M := by
    have : (0 : Int) < 6 ^ H := Int.pow_pos (by decide)
    omega
  have hs : (s : Int) - 1 = ((s % M : Nat) : Int) - 1 + 2 * 6 ^ H * ((s / M : Nat) : Int) := by
    have := congrArg (Nat.cast : Nat → Int) (Nat.mod_add_div s M)
    rw [Int.natCast_add, Int.natCast_mul, hM] at this
    omega
  rw [hs, ruptura_mod H h1 h3, ← criterio_ok H h1 h3]
  have := List.all_eq_true.1 hc (s % M) (List.mem_range.2 (Nat.mod_lt _ hM0))
  rw [beq_iff_eq] at this
  rw [this, List.contains_eq_mem, decide_eq_true_eq]

/-- **Tabla de R1 §7, P = 2.** -/
theorem tabla_2 (s : Nat) : RupturaEn ((s : Int) - 1) 2 ↔ s % 12 ∈ [7, 8, 9] :=
  tabla 1 12 [7, 8, 9] (by decide) (by decide) (by decide) (by decide +kernel) s

/-- **Tabla de R1 §7, P = 4.** -/
theorem tabla_4 (s : Nat) : RupturaEn ((s : Int) - 1) 4 ↔ s % 72 ∈ [23, 24, 52, 53] :=
  tabla 2 72 [23, 24, 52, 53] (by decide) (by decide) (by decide) (by decide +kernel) s

/-- **Tabla de R1 §7, P = 6.** -/
theorem tabla_6 (s : Nat) :
    RupturaEn ((s : Int) - 1) 6 ↔ s % 432 ∈ [36, 172, 173, 263, 264, 400] :=
  tabla 3 432 [36, 172, 173, 263, 264, 400] (by decide) (by decide) (by decide)
    (by decide +kernel) s

/-! ## P4. Rupturas y escaleras de altura arbitraria -/

theorem pow_dif (H : Nat) : (1 : Int) ≤ 3 ^ (H + 1) - 2 ^ (H + 1) := by
  induction H with
  | zero => decide
  | succ H ih =>
    have e3 : (3 : Int) ^ (H + 1 + 1) = 3 * 3 ^ (H + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have e2 : (2 : Int) ^ (H + 1 + 1) = 2 * 2 ^ (H + 1) := by rw [Int.pow_succ, Int.mul_comm]
    have : (0 : Int) < 3 ^ (H + 1) := Int.pow_pos (by decide)
    omega

/-- Para S = 3^(H−1)·L se tiene x_i = (3^i − 2^i)·3^(H−1−i)·L si i < H. -/
theorem x_familia (h' : Nat) (L : Int) (i : Nat) (hi : i ≤ h') :
    xh (3 ^ h' * L) i = (3 ^ i - 2 ^ i) * (3 ^ (h' - i) * L) := by
  induction i with
  | zero => simp [xh]
  | succ i ih =>
    show h _ (xh _ i) = _
    rw [ih (by omega)]
    have a : (3 : Int) ^ h' = 3 ^ (h' - (i + 1)) * (3 ^ i * 3) := by
      rw [← Int.pow_succ, ← Int.pow_add, show h' - (i + 1) + (i + 1) = h' by omega]
    have b : (3 : Int) ^ (h' - i) = 3 ^ (h' - (i + 1)) * 3 := by
      rw [show h' - i = h' - (i + 1) + 1 by omega, Int.pow_succ]
    rw [a, b, Int.pow_succ 3 i, Int.pow_succ 2 i]
    generalize (3 : Int) ^ (h' - (i + 1)) = B
    generalize (3 : Int) ^ i = C
    generalize (2 : Int) ^ i = D
    have x1 : (C - D) * (B * 3 * L) = 3 * (C * (B * L)) - 3 * (D * (B * L)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have x2 : (C * 3 - D * 2) * (B * L) = 3 * (C * (B * L)) - 2 * (D * (B * L)) := by
      rw [Int.sub_mul]; congr 1 <;> ac_rfl
    have x3 : B * (C * 3) * L = 3 * (C * (B * L)) := by ac_rfl
    rw [x1, x2, x3]
    unfold h
    omega

theorem x_final (h' : Nat) (L : Int) :
    xh (3 ^ h' * L) (h' + 1) = (3 ^ (h' + 1) - 2 ^ (h' + 1)) * L / 3 := by
  show h _ (xh _ h') = _
  rw [x_familia h' L h' (Nat.le_refl _), Nat.sub_self, Int.pow_zero, Int.one_mul,
    Int.pow_succ 3 h', Int.pow_succ 2 h']
  generalize (3 : Int) ^ h' = C
  generalize (2 : Int) ^ h' = D
  have x1 : (C - D) * L = C * L - D * L := Int.sub_mul _ _ _
  have x2 : (C * 3 - D * 2) * L = 3 * (C * L) - 2 * (D * L) := by
    rw [Int.sub_mul]; congr 1 <;> ac_rfl
  rw [x1, x2]
  unfold h
  omega

theorem mod3_dif (h' : Nat) : ((3 : Int) ^ (h' + 1) - 2 ^ (h' + 1)) * 2 ^ (h' + 2) % 3 ≠ 0 := by
  have e : ((3 : Int) ^ (h' + 1) - 2 ^ (h' + 1)) * 2 ^ (h' + 2)
      = 3 * (3 ^ h' * 2 ^ (h' + 2)) - 2 ^ (h' + 1 + (h' + 2)) := by
    rw [Int.sub_mul, ← Int.pow_add, Int.pow_succ 3 h']; congr 1; ac_rfl
  have := pow2_mod3 (h' + 1 + (h' + 2))
  omega

/-- Existe L > B con (3^H − 2^H)·L = 1 + 3·(2^H·e + 2^(H+1)·t). -/
theorem existe_L (h' : Nat) (e : Int) (B : Nat) : ∃ L t : Int, (B : Int) + 2 < L ∧
    (3 ^ (h' + 1) - 2 ^ (h' + 1)) * L = 1 + 3 * (2 ^ (h' + 1) * e + 2 ^ (h' + 2) * t) := by
  have hA2 : ((3 : Int) ^ (h' + 1) - 2 ^ (h' + 1)) % 2 = 1 := by
    have a := pow3_mod2 (h' + 1)
    have b := pow2_par h' 1
    omega
  have hm := mod3_dif h'
  generalize hA : (3 : Int) ^ (h' + 1) - 2 ^ (h' + 1) = A at hA2 hm ⊢
  obtain ⟨u, _, hu⟩ := resto_nulo 2 A (fun w => by
    by_cases c0 : w % 2 = 0
    · exact ⟨0, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩
    · exact ⟨1, by decide, Int.dvd_of_emod_eq_zero (by omega)⟩)
    (-(1 + 3 * (2 ^ (h' + 1) * e))) (h' + 2)
  obtain ⟨z, hz⟩ := hu
  have hz' : A * u = 1 + 3 * (2 ^ (h' + 1) * e) + 2 ^ (h' + 2) * z := by
    have : ((2 : Nat) : Int) = 2 := rfl
    rw [this] at hz; omega
  -- v ∈ {0,1,2} para que 3 divida
  have hv : ∃ v : Int, 0 ≤ v ∧ (z + A * v) % 3 = 0 := by
    have hA3 : A % 3 ≠ 0 := by
      intro h0
      apply hm
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h0
      rw [hq, Int.mul_assoc]; omega
    have h1 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    have h2 : A % 3 = 1 ∨ A % 3 = 2 := by omega
    rcases h1 with h | h | h
    · exact ⟨0, by decide, by omega⟩
    · rcases h2 with k | k
      · exact ⟨2, by decide, by omega⟩
      · exact ⟨1, by decide, by omega⟩
    · rcases h2 with k | k
      · exact ⟨1, by decide, by omega⟩
      · exact ⟨2, by decide, by omega⟩
  obtain ⟨v, hv0, hv3⟩ := hv
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hv3
  refine ⟨u + 2 ^ (h' + 2) * v + 2 ^ (h' + 2) * (3 * (B + 3)), t + A * (B + 3), ?_, ?_⟩
  · have p1 : (1 : Int) ≤ 2 ^ (h' + 2) := Int.pow_pos (by decide)
    have p2 := Int.mul_nonneg (show (0 : Int) ≤ 2 ^ (h' + 2) by omega) hv0
    have p3 := Int.mul_le_mul_of_nonneg_right p1 (show (0 : Int) ≤ 3 * (B + 3) by omega)
    omega
  · have y1 : A * (u + 2 ^ (h' + 2) * v + 2 ^ (h' + 2) * (3 * ((B : Int) + 3)))
        = A * u + 2 ^ (h' + 2) * (A * v) + 3 * (2 ^ (h' + 2) * (A * (B + 3))) := by
      rw [Int.mul_add, Int.mul_add]
      congr 1
      · congr 1; ac_rfl
      · ac_rfl
    have y2 : (2 : Int) ^ (h' + 2) * z + 2 ^ (h' + 2) * (A * v) = 3 * (2 ^ (h' + 2) * t) := by
      rw [← Int.mul_add, ht]; ac_rfl
    have y3 : (2 : Int) ^ (h' + 2) * (t + A * (B + 3))
        = 2 ^ (h' + 2) * t + 2 ^ (h' + 2) * (A * (B + 3)) := Int.mul_add _ _ _
    rw [y1, y3, hz']
    omega

/-- **Alturas arbitrarias.** Para toda altura H ≥ 1, todo tipo (e = 1 ruptura, e = 0 escalera)
    y toda cota B, hay s = 2a + 3b > B con primer retorno en H, P = 2H, Q > 0 y Q ≡ e mód 2. -/
theorem altura_arbitraria (H : Nat) (h1 : 1 ≤ H) (e : Int) (he : e = 0 ∨ e = 1) (B : Nat) :
    ∃ a b : Nat, B < 2 * a + 3 * b ∧ RetornoEn (2 * a + 3 * b - 1) H ∧
      P (2 * a + 3 * b - 1) H = 2 * H ∧ 0 < Q (2 * a + 3 * b - 1) H ∧
      Q (2 * a + 3 * b - 1) H % 2 = e := by
  obtain ⟨h', rfl⟩ : ∃ h', H = h' + 1 := ⟨H - 1, by omega⟩
  obtain ⟨L, t, hL, hN⟩ := existe_L h' e B
  have hA := pow_dif h'
  have hSL : L ≤ 3 ^ h' * L := by
    have := Int.mul_le_mul_of_nonneg_right (pow3_pos h') (show 0 ≤ L by omega)
    omega
  have hx : xh (3 ^ h' * L) (h' + 1) = 2 ^ (h' + 1) * (e + 2 * t) := by
    rw [x_final, hN, Int.mul_add (2 ^ (h' + 1)) e (2 * t)]
    have : (2 : Int) ^ (h' + 1) * (2 * t) = 2 ^ (h' + 2) * t := by
      rw [Int.pow_succ 2 (h' + 1)]; ac_rfl
    rw [this]; omega
  have hLo : L % 2 = 1 := by
    have a := pow2_par h' e
    have b : (2 : Int) ^ (h' + 2) * t % 2 = 0 := pow2_par (h' + 1) t
    apply Classical.byContradiction
    intro hc
    have := par_mul (3 ^ (h' + 1) - 2 ^ (h' + 1)) L (by omega)
    rw [hN] at this
    generalize (2 : Int) ^ (h' + 1) * e = x at a this
    generalize (2 : Int) ^ (h' + 2) * t = y at b this
    omega
  have himp : ∀ j, 1 ≤ j → j < h' + 1 → xh (3 ^ h' * L) j % 2 = 1 := by
    intro j j1 j2
    rw [x_familia h' L j (by omega)]
    have o1 := pow3_impar (h' - j) L hLo
    have o2 := pow3_mod2 j
    obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
    have o3 := pow2_par q 1
    generalize 3 ^ (h' - (q + 1)) * L = w at o1 ⊢
    rw [Int.mul_one] at o3
    obtain ⟨r, hr⟩ : ∃ r : Int, (3 : Int) ^ (q + 1) - 2 ^ (q + 1) = 2 * r + 1 :=
      ⟨((3 : Int) ^ (q + 1) - 2 ^ (q + 1)) / 2, by omega⟩
    rw [hr, Int.add_mul, Int.mul_assoc]; omega
  obtain ⟨hR, hP⟩ := (puro_iff (3 ^ h' * L) (h' + 1)).2 ⟨h1, himp, ⟨_, hx⟩⟩
  have hQ : Q (3 ^ h' * L) (h' + 1) = e + 2 * t := by
    rw [Q_puro _ _ hR hP, hx]
    exact Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.pow_pos (by decide)))
  have hQ0 : 0 < e + 2 * t := by
    have h5 := Int.mul_le_mul_of_nonneg_right hA (show 0 ≤ L by omega)
    have h6 : 0 < (2 : Int) ^ (h' + 1) * (e + 2 * t) := by
      have : (2 : Int) ^ (h' + 1) * (2 * t) = 2 ^ (h' + 2) * t := by
        rw [Int.pow_succ 2 (h' + 1)]; ac_rfl
      rw [Int.mul_add, this]; omega
    exact pos_factor _ _ (Int.pow_pos (by decide)) h6
  obtain ⟨s, hs⟩ : ∃ s : Nat, 3 ^ h' * L + 1 = s := ⟨(3 ^ h' * L + 1).toNat, by omega⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : Nat, 2 * a + 3 * b = s := by
    by_cases hp : s % 2 = 0
    · exact ⟨s / 2, 0, by omega⟩
    · exact ⟨(s - 3) / 2, 1, by omega⟩
  have hS : (2 * (a : Int) + 3 * b - 1) = 3 ^ h' * L := by omega
  refine ⟨a, b, by omega, ?_⟩
  rw [hS]
  exact ⟨hR, hP, by rw [hQ]; exact hQ0, by rw [hQ]; omega⟩

/-! ## Detalles menores -/

/-- s = 1 no es representable; todos los demás s sí. -/
theorem s_representable (s : Nat) : (∃ a b : Nat, 2 * a + 3 * b = s) ↔ s ≠ 1 := by
  constructor
  · rintro ⟨a, b, h⟩; omega
  · intro h
    by_cases hp : s % 2 = 0
    · exact ⟨s / 2, 0, by omega⟩
    · exact ⟨(s - 3) / 2, 1, by omega⟩

/-- El único y = 0 con n ≥ 1 es a = 0, n = 1, y es un punto fijo. -/
theorem y_cero (a b n : Nat) (hn : 1 ≤ n) :
    ((n : Int) + 2 * a - 1 = 0 ↔ a = 0 ∧ n = 1) ∧ g 0 b 1 = 1 := by
  refine ⟨by omega, ?_⟩
  unfold g; simp

/-- **Escalera real.** En la órbita de 3^H·m (m impar), k vueltas después el valor en la fase
    de altura j ha aumentado exactamente k·2^j·3^(H−j)·Q. -/
theorem incremento_fase (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : Q S H % 2 = 0) (m : Int)
    (hm : m % 2 = 1) (t : Nat) (ht : t ≤ P S H) (j : Nat) (z : Int)
    (hz : contador S t = some (j, z)) (k : Nat) :
    fit S (t + k * P S H) (3 ^ H * m)
      = fit S t (3 ^ H * m) + k * (2 ^ j * (3 ^ (H - j) * Q S H)) := by
  have v := vuelta_de_retorno S H hR
  have e : fit S (k * P S H) (3 ^ H * m) = 3 ^ H * (m + k * Q S H) := by
    rw [escalera_P S H hR hQ k m hm, Int.mul_add]; congr 1; ac_rfl
  have hk := par_mul (k : Int) (Q S H) hQ
  rw [GAB4.fit_add, e, contador_real S _ H _ _ v (by omega) t ht j z hz,
    contador_real S _ H _ _ v hm t ht j z hz, Int.mul_add, Int.mul_add, Int.add_assoc]
  congr 2
  ac_rfl

/-- Descenso: F(y) < y si y > 2C + S. -/
theorem descenso_F (S C cv y : Int) (h1 : cv ≤ C) (hy : 2 * C + S < y) :
    (2 * (y + cv) + S) / 3 < y := by omega

/-- El intervalo 0 ≤ y ≤ max(1, 2C + S) es invariante para F, si S ≥ 0. -/
theorem intervalo_F (S C cv y : Int) (hS : 0 ≤ S) (h0 : 0 ≤ cv) (h1 : cv ≤ C) (hy0 : 0 ≤ y)
    (hy : y ≤ max 1 (2 * C + S)) :
    0 ≤ (2 * (y + cv) + S) / 3 ∧ (2 * (y + cv) + S) / 3 ≤ max 1 (2 * C + S) := by omega

/-- Recuento por ventanas: en j ventanas de 2^H·3^(Hb) hay a lo sumo j·2^H·(3^H−1)^b excepciones. -/
theorem ventanas (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (b j : Nat) :
    cuenta (fun x => ¬ Esc S (1 + (x : Int))) (2 ^ H * (3 ^ H) ^ b * j)
      ≤ j * (2 ^ H * (3 ^ H - 1) ^ b) := by
  induction j with
  | zero => rw [Nat.mul_zero]; exact Nat.zero_le _
  | succ j ih =>
    rw [Nat.mul_succ, cuenta_add, Nat.succ_mul]
    apply Nat.add_le_add ih
    have := GAB8.ventana_y S H hR hQ b (1 + ((2 ^ H * (3 ^ H) ^ b * j : Nat) : Int)) (by omega)
    refine Nat.le_trans (cuenta_mono _ _ _ (fun x hx => ?_)) this
    rw [show 1 + ((2 ^ H * (3 ^ H) ^ b * j : Nat) : Int) + (x : Int)
      = 1 + ((2 ^ H * (3 ^ H) ^ b * j + x : Nat) : Int) by omega]
    exact hx

/-- **Recuento de R1 §6 con su constante.** Con M = 2^H, q = 3^H y Y < q^(b+1), entre
    1 ≤ y ≤ Y hay a lo sumo (q + M)·(q − 1)^b valores que no escapan. Con b = ⌊log_q Y⌋ es
    la cota (q + M)·Y^(log_q(q−1)). -/
theorem recuento_y (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (b Y : Nat)
    (hY : Y < (3 ^ H) ^ (b + 1)) :
    cuenta (fun x => ¬ Esc S (1 + (x : Int))) Y ≤ (3 ^ H + 2 ^ H) * (3 ^ H - 1) ^ b := by
  have hW : 0 < 2 ^ H * (3 ^ H) ^ b :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have h1 := ventanas S H hR hQ b (Y / (2 ^ H * (3 ^ H) ^ b) + 1)
  have h2 : Y ≤ 2 ^ H * (3 ^ H) ^ b * (Y / (2 ^ H * (3 ^ H) ^ b) + 1) :=
    Nat.le_of_lt (Nat.lt_mul_div_succ Y hW)
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le h2
  rw [hw, cuenta_add] at h1
  have h3 : Y / (2 ^ H * (3 ^ H) ^ b) * 2 ^ H ≤ 3 ^ H := by
    have a1 := Nat.div_mul_le_self Y (2 ^ H * (3 ^ H) ^ b)
    rw [← Nat.mul_assoc] at a1
    have a2 : Y / (2 ^ H * (3 ^ H) ^ b) * 2 ^ H * (3 ^ H) ^ b < 3 ^ H * (3 ^ H) ^ b := by
      rw [Nat.pow_succ, Nat.mul_comm] at hY
      omega
    exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right a2)
  have h4 : (Y / (2 ^ H * (3 ^ H) ^ b) + 1) * (2 ^ H * (3 ^ H - 1) ^ b)
      ≤ (3 ^ H + 2 ^ H) * (3 ^ H - 1) ^ b := by
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- Trayectorias citadas en R1 §7: (altura, desplazamiento) en cada paso. -/
theorem trayectoria_23 : (List.range 5).map (contador 22)
    = [some (0, 0), some (1, 7), some (2, 12), some (1, 18), some (0, 27)] := by decide

theorem trayectoria_24 : (List.range 5).map (contador 23)
    = [some (0, 0), some (1, 7), some (2, 12), some (1, 18), some (0, 27)] := by decide

theorem trayectoria_36 : (List.range 7).map (contador 35)
    = [some (0, 0), some (1, 11), some (2, 19), some (3, 24), some (2, 36), some (1, 54),
       some (0, 81)] := by decide

/-- El ejemplo s = 5 de R1 §8: c_1 = 1 y c_v = 3 para todo v ≥ 2. -/
theorem ejemplo_s5 : c 4 1 = 1 ∧ ∀ i, c 4 (i + 2) = 3 := by
  have c1 : c 4 1 = 1 := by simp [c, h, v2]
  refine ⟨c1, fun i => ?_⟩
  induction i with
  | zero => rw [c, c1]; simp [c, h, v2]
  | succ i ih => exact (ct_impar 4 3 (i + 2) (by rw [ih]; decide) (by decide)).2.1

end GABR2

namespace GABR3
open GAB4 GAB5 GAB6 GAB10 GAB11 GAB12

/-! ## P1. El conjunto de todas las excepciones -/

/-- Hay infinitas semillas cuya órbita acaba en un ciclo. -/
def ExcInfinitas (a b : Nat) : Prop := ∀ B, ∃ n, B < n ∧ AcabaEnCiclo (g a b) n

/-- Acabar en ciclo es llegar a un punto cíclico. -/
theorem acaba_iff (a b n : Nat) :
    AcabaEnCiclo (g a b) n ↔ ∃ n0, Ciclico a b n0 ∧ ∃ k, git a b k n = n0 := by
  constructor
  · rintro ⟨i, d, hd, h1⟩
    refine ⟨git a b i n, ⟨d, hd, ?_⟩, i, rfl⟩
    rw [← GAB10.git_add, git_orb, git_orb, Nat.add_comm]
    exact h1 i (Nat.le_refl _)
  · rintro ⟨n0, ⟨d, hd, h1⟩, k, hk⟩
    apply ciclo_de_repite _ n k (d + k) (by omega)
    rw [← git_orb, ← git_orb, GAB10.git_add, hk, h1]

/-- **Cota total.** Si ninguna excepción y ∈ W cumple R < y ≤ 3R/2, toda excepción
    cumple y ≤ 3R/2 (H ≥ 2). -/
theorem cota_total (a b H : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 2 ≤ H)
    (hno : ¬ ∃ n : Nat, AcabaEnCiclo (g a b) n ∧ EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ∧
      R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 ∧
      2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H)
    (n : Nat) (hn : AcabaEnCiclo (g a b) n) :
    2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H := by
  obtain ⟨n0, hc, k, hk⟩ := (acaba_iff a b n).1 hn
  refine GAB15.cuenca_acotada_fuerte a b H n0 hR hQ hH hc ?_ n k hk
  rintro ⟨m, hm, h1, h2, h3⟩
  exact hno ⟨m, (acaba_iff a b m).2 ⟨n0, hc, hm⟩, h1, h2, h3⟩

/-- **Criterio total (R2, p. 4).** Para H ≥ 3 hay infinitas excepciones si y solo si alguna
    excepción y ∈ W cumple R < y ≤ 3R/2. -/
theorem criterio_total (a b H : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hH : 3 ≤ H) :
    ExcInfinitas a b ↔ ∃ n : Nat, AcabaEnCiclo (g a b) n ∧
      EnW (2 * a + 3 * b - 1) ((n : Int) + 2 * a - 1) ∧
      R (2 * a + 3 * b - 1) H < (n : Int) + 2 * a - 1 ∧
      2 * ((n : Int) + 2 * a - 1) ≤ 3 * R (2 * a + 3 * b - 1) H := by
  constructor
  · intro hi
    apply Classical.byContradiction
    intro hno
    obtain ⟨n, h1, h2⟩ := hi (3 * R (2 * a + 3 * b - 1) H + 2).toNat
    have := cota_total a b H hR hQ (by omega) hno n h2
    omega
  · rintro ⟨m, hm, h1, h2, h3⟩
    obtain ⟨n0, hc, hk⟩ := (acaba_iff a b m).1 hm
    have hinf := (criterio_testigo a b H n0 hR hQ hH hc).2 ⟨m, hk, h1, h2, h3⟩
    intro B
    obtain ⟨n, hn, hk'⟩ := hinf B
    exact ⟨n, hn, (acaba_iff a b n).2 ⟨n0, hc, hk'⟩⟩

/-- Hay infinitas excepciones si y solo si algún ciclo tiene cuenca infinita, y basta
    mirar ciclos con un punto n0 ≤ S + 2C + 1. -/
theorem infinitas_iff_ciclo (a b H : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) :
    ExcInfinitas a b ↔ ∃ n0 : Nat, (n0 : Int) ≤ 2 * a + 3 * b - 1 + 2 * Cmax (2 * a + 3 * b - 1) H + 1 ∧
      Ciclico a b n0 ∧ CuencaInfinita a b n0 := by
  have hS := S_ge_3 _ H hR hQ
  have hC0 := Cmax_nonneg (2 * a + 3 * b - 1) H
  constructor
  · intro hi
    have hH3 : 3 ≤ H := by
      have h1 := hR.1
      apply Classical.byContradiction
      intro hlt
      obtain ⟨M, hM⟩ := excepciones_finitas a b H hR hQ (by omega)
      obtain ⟨n, h2, h3⟩ := hi M
      have := hM n h3
      omega
    obtain ⟨m, hm, h1, h2, h3⟩ := (criterio_total a b H hR hQ hH3).1 hi
    obtain ⟨n0, hc, hk⟩ := (acaba_iff a b m).1 hm
    have hinf := (criterio_testigo a b H n0 hR hQ hH3 hc).2 ⟨m, hk, h1, h2, h3⟩
    by_cases hy : 0 < (n0 : Int) + 2 * a - 1
    · have hac : AcabaEnCiclo (g a b) n0 := (acaba_iff a b n0).2 ⟨n0, hc, 0, rfl⟩
      obtain ⟨j, _, hj⟩ := vuelve _ hS H hR _ (fun i hi => c_le_Cmax _ H i hi) _ hy
        (GAB12.no_alcanza_de_ciclo a b H n0 hR hQ hy hac) 0
      rw [puente_iter] at hj
      refine ⟨git a b j n0, by omega, ?_, ?_⟩
      · obtain ⟨d, hd, h4⟩ := hc
        exact ⟨d, hd, by rw [← GAB10.git_add, Nat.add_comm, GAB10.git_add, h4]⟩
      · intro B
        obtain ⟨n, hn, k, hk'⟩ := hinf B
        exact ⟨n, hn, j + k, by rw [GAB10.git_add, hk']⟩
    · exact ⟨n0, by omega, hc, hinf⟩
  · rintro ⟨n0, _, hc, hinf⟩ B
    obtain ⟨n, hn, hk⟩ := hinf B
    exact ⟨n, hn, (acaba_iff a b n).2 ⟨n0, hc, hk⟩⟩

/-- **Decisor total.** Recibe solo (a, b). `none`: no hay retorno con Q > 0.
    `some true`: infinitas excepciones. `some false`: un número finito. -/
def excepciones (a b : Nat) : Option Bool :=
  let S : Int := 2 * a + 3 * b - 1
  match GAB14.retorno S (4 * S.toNat) 1 [0] [0] 0 with
  | none => none
  | some (_, C, _) =>
    some ((List.range (S + 2 * C + 2).toNat).any fun n0 => GAB14.cuenca a b n0 == some true)

theorem excepciones_valor (a b : Nat) (v : Bool) : excepciones a b = some v ↔
    ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧ 0 < Q (2 * a + 3 * b - 1) H ∧
      (v = true ↔ ExcInfinitas a b) := by
  have key : ∀ H, RetornoEn (2 * a + 3 * b - 1) H → 0 < Q (2 * a + 3 * b - 1) H →
      (((List.range ((2 * a + 3 * b - 1 : Int) + 2 * Cmax (2 * a + 3 * b - 1) H + 2).toNat).any
        fun n0 => GAB14.cuenca a b n0 == some true) = true ↔ ExcInfinitas a b) := by
    intro H hR hQ
    rw [infinitas_iff_ciclo a b H hR hQ, List.any_eq_true]
    constructor
    · rintro ⟨n0, h1, h2⟩
      have h1' := List.mem_range.1 h1
      obtain ⟨_, h3, h4⟩ := (GAB14.cuenca_correcta a b n0).1.1 (beq_iff_eq.1 h2)
      exact ⟨n0, by omega, h3, h4⟩
    · rintro ⟨n0, h1, h3, h4⟩
      exact ⟨n0, List.mem_range.2 (by omega),
        beq_iff_eq.2 ((GAB14.cuenca_correcta a b n0).1.2 ⟨⟨H, hR, hQ⟩, h3, h4⟩)⟩
  unfold excepciones
  simp only
  cases hr : GAB14.retorno (2 * a + 3 * b - 1) (4 * (2 * a + 3 * b - 1 : Int).toNat) 1 [0] [0] 0 with
  | none =>
    simp only
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨H, hR, hQ, _⟩
      have := (GAB14.retorno_correcto (2 * a + 3 * b - 1) (H, Cmax _ H, P _ H)).2 ⟨H, hR, hQ, rfl⟩
      rw [hr] at this; exact absurd this (by simp)
  | some r =>
    obtain ⟨H, hR, hQ, rfl⟩ := (GAB14.retorno_correcto (2 * a + 3 * b - 1) r).1 hr
    simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨H, hR, hQ, key H hR hQ⟩
    · rintro ⟨_, _, _, hv⟩
      exact Bool.eq_iff_iff.2 ((key H hR hQ).trans hv.symm)

/-- **Corrección del decisor total (teorema principal de R2).** -/
theorem excepciones_correcta (a b : Nat) :
    (excepciones a b = some true ↔ (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧
      0 < Q (2 * a + 3 * b - 1) H) ∧ ExcInfinitas a b) ∧
    (excepciones a b = some false ↔ (∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧
      0 < Q (2 * a + 3 * b - 1) H) ∧ ∃ M, ∀ n, AcabaEnCiclo (g a b) n → n ≤ M) ∧
    (excepciones a b = none ↔ ¬ ∃ H, RetornoEn (2 * a + 3 * b - 1) H ∧
      0 < Q (2 * a + 3 * b - 1) H) := by
  have hfin : (∃ M, ∀ n, AcabaEnCiclo (g a b) n → n ≤ M) ↔ ¬ ExcInfinitas a b := by
    constructor
    · rintro ⟨M, hM⟩ hi
      obtain ⟨n, h1, h2⟩ := hi M
      have := hM n h2; omega
    · intro h
      apply Classical.byContradiction
      intro hno
      apply h
      intro B
      apply Classical.byContradiction
      intro hB
      exact hno ⟨B, fun n hn => Nat.not_lt.1 (fun hlt => hB ⟨n, hlt, hn⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [excepciones_valor]
    constructor
    · rintro ⟨H, h1, h2, h3⟩; exact ⟨⟨H, h1, h2⟩, h3.1 rfl⟩
    · rintro ⟨⟨H, h1, h2⟩, h3⟩; exact ⟨H, h1, h2, fun _ => h3, fun _ => rfl⟩
  · rw [excepciones_valor, hfin]
    constructor
    · rintro ⟨H, h1, h2, h3⟩; exact ⟨⟨H, h1, h2⟩, fun h => absurd (h3.2 h) (by simp)⟩
    · rintro ⟨⟨H, h1, h2⟩, h3⟩; exact ⟨H, h1, h2, fun h => absurd h (by simp), fun h => absurd h h3⟩
  · constructor
    · rintro hn ⟨H, h1, h2⟩
      by_cases hi : ExcInfinitas a b
      · rw [(excepciones_valor a b true).2 ⟨H, h1, h2, fun _ => hi, fun _ => rfl⟩] at hn
        exact absurd hn (by simp)
      · rw [(excepciones_valor a b false).2 ⟨H, h1, h2, fun h => absurd h (by simp),
          fun h => absurd h hi⟩] at hn
        exact absurd hn (by simp)
    · intro hno
      cases hv : excepciones a b with
      | none => rfl
      | some v =>
        obtain ⟨H, h1, h2, _⟩ := (excepciones_valor a b v).1 hv
        exact absurd ⟨H, h1, h2⟩ hno

/-! ## P3. La aplicación G -/

/-- De x ≠ 0 con v = ν₂(x) < H la órbita llega al impar x + c_v. -/
theorem sube_c (S : Int) (H : Nat) (hR : RetornoEn S H) (x : Int) (h0 : x ≠ 0)
    (hd : ¬ (2 : Int) ^ H ∣ x) :
    v2 x.natAbs < H ∧ fit S (T S (v2 x.natAbs) + v2 x.natAbs) x = x + c S (v2 x.natAbs) ∧
      (x + c S (v2 x.natAbs)) % 2 = 1 := by
  obtain ⟨u, hu, ho⟩ := v2_int x h0
  have hv : v2 x.natAbs < H := by
    apply Nat.not_le.1
    intro hle
    obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hle
    apply hd
    rw [hu, hd']
    exact Int.dvd_trans (GAB8.pow_div H d) (Int.dvd_mul_right _ _)
  refine ⟨hv, ?_, (GABR2.formula_F S H hR.2.2 x h0 hv).2⟩
  generalize v2 x.natAbs = v at hu hv ⊢
  have h1 : fit S v x = 3 ^ v * u := by
    have := bajada S v u
    rw [← hu] at this
    exact this
  rw [GAB4.fit_add, h1, copia_T S H hR.2.2 v hv u ho, ← hu, Int.add_comm]

/-- **G(w) está en la órbita real de w**, es impar, y cumple las dos cotas de R2 p. 2.
    La condición es que w no vaya a †, es decir, que 2^H no divida a h(w). -/
theorem G_real (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (w : Int) (hw : 0 < w)
    (ho : w % 2 = 1) (hd : ¬ (2 : Int) ^ H ∣ h S w) :
    (∃ k, 1 ≤ k ∧ fit S k w = G S w) ∧ G S w % 2 = 1 ∧
      2 * w + S - 2 ≤ 3 * G S w ∧ 3 * G S w ≤ 2 * w + R S H := by
  have hx : h S w = (2 * w + S) / 3 := rfl
  obtain ⟨hv, e, hi⟩ := sube_c S H hR (h S w) (by omega) hd
  have hG : G S w = h S w + c S (v2 (h S w).natAbs) := rfl
  have c0 := c_nonneg S (by omega) (v2 (h S w).natAbs)
  have c1 := c_le_Cmax S H _ hv
  refine ⟨⟨T S (v2 (h S w).natAbs) + v2 (h S w).natAbs + 1, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [GAB4.fit_add, GAB12.f_impar S w ho, ← hx, e, hG]
  · rw [hG]; exact hi
  · rw [hG]; omega
  · rw [hG]; unfold R; omega

/-- G conserva W cuando H ≥ 2. -/
theorem G_en_W (S : Int) (H : Nat) (hR : RetornoEn S H) (hS : 3 ≤ S)
    (hH : 2 ≤ H) (w : Int) (hw : 0 < w) (ho : w % 2 = 1) (hd : ¬ (2 : Int) ^ H ∣ h S w) :
    EnW S (G S w) := by
  refine ⟨(G_real S hS H hR w hw ho hd).2.1, fun hS2 => ?_⟩
  have hx : h S w = (2 * w + S) / 3 := rfl
  obtain ⟨hv, _, _⟩ := sube_c S H hR (h S w) (by omega) hd
  obtain ⟨u, hu, hou⟩ := v2_int (h S w) (by omega)
  obtain ⟨hc1, hA⟩ := c_uno S H hR hH
  show (h S w + c S (v2 (h S w).natAbs)) % 4 = _
  generalize v2 (h S w).natAbs = v at hv hu ⊢
  exact clase4 S w (h S w) (c S v) u v hS2 hA ho hx hu hou
    (fun e => by rw [e, c]) (fun e => by rw [e, hc1])
    (fun e => c_clase4 S H hR hH hS2 v e hv)

/-- Descenso fuera del intervalo e invariancia de [1, R]. -/
theorem G_intervalo (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (w : Int)
    (hw : 0 < w) (ho : w % 2 = 1) (hd : ¬ (2 : Int) ^ H ∣ h S w) :
    (R S H < w → G S w < w) ∧ (w ≤ R S H → 0 < G S w ∧ G S w ≤ R S H) := by
  obtain ⟨_, _, h1, h2⟩ := G_real S hS H hR w hw ho hd
  constructor <;> intro h3 <;> omega

/-- Iteración de G. -/
def Gk (S : Int) : Nat → Int → Int
  | 0, w => w
  | k + 1, w => G S (Gk S k w)

/-- La sucesión de G desde w no toca nunca †. -/
def Evita (S : Int) (H : Nat) (w : Int) : Prop := ∀ k, ¬ (2 : Int) ^ H ∣ h S (Gk S k w)

theorem Gk_real (S : Int) (hS : 3 ≤ S) (H : Nat) (hR : RetornoEn S H) (w : Int) (hw : 0 < w)
    (ho : w % 2 = 1) (k : Nat) (he : ∀ j, j < k → ¬ (2 : Int) ^ H ∣ h S (Gk S j w)) :
    0 < Gk S k w ∧ Gk S k w % 2 = 1 ∧ Gk S k w ≤ max w (R S H) ∧
      ∀ i, i < k → ∃ d, 1 ≤ d ∧ fit S d (Gk S i w) = Gk S k w := by
  induction k with
  | zero => exact ⟨hw, ho, by show w ≤ _; omega, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih (fun j hj => he j (by omega))
    obtain ⟨⟨d, hd, e⟩, b1, b2, b3⟩ := G_real S hS H hR _ a1 a2 (he k (by omega))
    refine ⟨by show 0 < G S _; omega, b1, by show G S _ ≤ _; omega, fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik; exact ⟨d, hd, e⟩
    · obtain ⟨d', hd', e'⟩ := a4 i (by omega)
      exact ⟨d + d', by omega, by rw [GAB4.fit_add, e', e]; rfl⟩

/-- **Evitar † equivale a no escapar** (R2 p. 2), para w impar positivo. -/
theorem evita_iff (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H) (w : Int)
    (hw : 0 < w) (ho : w % 2 = 1) : Evita S H w ↔ ¬ Alcanza S H w := by
  have hS := S_ge_3 S H hR hQ
  constructor
  · intro he
    have dat := fun k => Gk_real S hS H hR w hw ho k (fun j _ => he j)
    -- por el palomar, la sucesión acotada repite un valor
    have hrep : ∃ i j, i < j ∧ Gk S i w = Gk S j w := by
      apply Classical.byContradiction
      intro hno
      have := GAB14.palomar (max w (R S H)).toNat (fun k => (Gk S k w).toNat)
        ((max w (R S H)).toNat + 1)
        (fun i _ => by have := dat i; show (Gk S i w).toNat ≤ _; omega)
        (fun i j hij _ e => by
          have d1 := dat i
          have d2 := dat j
          have e' : (Gk S i w).toNat = (Gk S j w).toNat := e
          exact hno ⟨i, j, hij, by omega⟩)
      omega
    obtain ⟨i, j, hij, e⟩ := hrep
    obtain ⟨d, hd, hdj⟩ := (dat j).2.2.2 i hij
    rw [← e] at hdj
    have hl : Llega S w (Gk S i w) := by
      by_cases h0 : i = 0
      · subst h0; exact ⟨0, rfl⟩
      · obtain ⟨q, _, hq⟩ := (dat i).2.2.2 0 (by omega)
        exact ⟨q, hq⟩
    exact no_alcanza S H hR hQ w _ hw d hd hdj hl
  · intro hna k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨a1, a2, _, a4⟩ := Gk_real S hS H hR w hw ho k ih
      have hna' : ¬ Alcanza S H (Gk S k w) := by
        by_cases h0 : k = 0
        · subst h0; exact hna
        · obtain ⟨d, _, e⟩ := a4 0 (by omega)
          have := no_alcanza_sigue S H w d hna
          rwa [show fit S d w = Gk S k w from e] at this
      have h1 := no_alcanza_sigue S H _ 1 hna'
      rw [GAB12.f_impar S _ a2] at h1
      exact no_div S H _ h1

/-- En la variable n: evitar † equivale a acabar en ciclo. -/
theorem evita_iff_ciclo (a b H n : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) (hy : 0 < (n : Int) + 2 * a - 1)
    (ho : ((n : Int) + 2 * a - 1) % 2 = 1) :
    Evita (2 * a + 3 * b - 1) H ((n : Int) + 2 * a - 1) ↔ AcabaEnCiclo (g a b) n := by
  rw [evita_iff _ H hR hQ _ hy ho]
  constructor
  · intro hna
    rcases dicotomia (g a b) n with h | h
    · exact h
    · exfalso
      have ht : TiendeInf (fun k => git a b k n) := fun B => by
        obtain ⟨K, hK⟩ := h B
        exact ⟨K, fun k hk => by show B < git a b k n; rw [git_orb]; exact hK k hk⟩
      obtain ⟨k, m, _, e⟩ := (diverge_iff_alcanza a b H n hR hQ).1 ht
      exact hna ⟨k, m, by rw [puente_iter]; exact e⟩
  · exact GAB12.no_alcanza_de_ciclo a b H n hR hQ hy

/-! ## P2. Ramas inversas explícitas -/

theorem fit_par (S y : Int) (hy : y % 2 = 0) : fit S 1 y = 3 * y / 2 := by
  show f S y = _
  unfold f; rw [if_pos hy]

/-- **s par.** w = S + 2t, w' = S + 2⌈3t/2⌉: w' es impar, w' > w, h(w') = w. -/
theorem rama_par (S : Int) (hS : S % 2 = 1) (t : Int) (ht : 0 < t) :
    S + 2 * ((3 * t + 1) / 2) > S + 2 * t ∧ (S + 2 * ((3 * t + 1) / 2)) % 2 = 1 ∧
      h S (S + 2 * ((3 * t + 1) / 2)) = S + 2 * t ∧
      G S (S + 2 * ((3 * t + 1) / 2)) = S + 2 * t := by
  have e : h S (S + 2 * ((3 * t + 1) / 2)) = S + 2 * t := by unfold h; omega
  refine ⟨by omega, by omega, e, ?_⟩
  show h S _ + c S (v2 (h S _).natAbs) = _
  rw [e, GABR1.v2_impar _ (by omega), show c S 0 = 0 by rw [c]]
  omega

theorem v2_dos (x : Int) (hx : x % 4 = 2) : v2 x.natAbs = 1 := by
  unfold v2
  rw [dif_neg (by omega), if_pos (by omega), GABR1.v2_impar _ (by omega)]

/-- 2S − 1 ≤ R si H ≥ 2. -/
theorem R_ge (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 2 ≤ H) (hS2 : S % 6 = 4) :
    2 * S - 1 ≤ R S H := by
  have h1 := c_le_Cmax S H 1 (by omega)
  rw [(c_uno S H hR hH).1] at h1
  unfold R; omega

/-- s ≡ 5 (mód 6) cuando s es impar y H ≥ 2. -/
theorem s_mod6 (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 2 ≤ H) (hS2 : S % 2 = 0) :
    S % 6 = 4 := by
  have := (c_uno S H hR hH).2; omega

/-- **s impar, H ≥ 2.** Con p = S − 1, A = S/3, B = ⌊s/4⌋ y w = p + 4t > R, las dos
    entradas z0 = p + 6t y z1 = p + 6t − 2B cumplen h(z0) = w, h(z1) = w − A,
    G(z0) = G(z1) = w y 2·z ≥ 3w − R > 2w. -/
theorem ramas_impar (S : Int) (H : Nat) (hR : RetornoEn S H) (hS : 3 ≤ S) (hH : 2 ≤ H)
    (hS2 : S % 2 = 0) (t : Int) (hw : R S H < S - 1 + 4 * t) :
    (h S (S - 1 + 6 * t) = S - 1 + 4 * t ∧ G S (S - 1 + 6 * t) = S - 1 + 4 * t ∧
      3 * (S - 1 + 4 * t) - R S H ≤ 2 * (S - 1 + 6 * t)) ∧
    (h S (S - 1 + 6 * t - 2 * ((S + 1) / 4)) = S - 1 + 4 * t - S / 3 ∧
      G S (S - 1 + 6 * t - 2 * ((S + 1) / 4)) = S - 1 + 4 * t ∧
      3 * (S - 1 + 4 * t) - R S H ≤ 2 * (S - 1 + 6 * t - 2 * ((S + 1) / 4))) ∧
    2 * (S - 1 + 4 * t) < 3 * (S - 1 + 4 * t) - R S H := by
  have h6 := s_mod6 S H hR hH hS2
  have hRg := R_ge S H hR hH h6
  obtain ⟨hc1, hA⟩ := c_uno S H hR hH
  have e0 : h S (S - 1 + 6 * t) = S - 1 + 4 * t := by unfold h; omega
  have e1 : h S (S - 1 + 6 * t - 2 * ((S + 1) / 4)) = S - 1 + 4 * t - S / 3 := by unfold h; omega
  refine ⟨⟨e0, ?_, by omega⟩, ⟨e1, ?_, by omega⟩, by omega⟩
  · show h S _ + c S (v2 (h S _).natAbs) = _
    rw [e0, GABR1.v2_impar _ (by omega), show c S 0 = 0 by rw [c]]
    omega
  · show h S _ + c S (v2 (h S _).natAbs) = _
    rw [e1, v2_dos _ (by omega), hc1]
    omega

/-- Los tres pasos reales de la rama 1: z1 → w − A → 3(w − A)/2 → w. -/
theorem rama1_pasos (S : Int) (hS6 : S % 6 = 4) (t : Int) :
    fit S 1 (S - 1 + 6 * t - 2 * ((S + 1) / 4)) = S - 1 + 4 * t - S / 3 ∧
    fit S 1 (S - 1 + 4 * t - S / 3) = 3 * (S - 1 + 4 * t - S / 3) / 2 ∧
    fit S 1 (3 * (S - 1 + 4 * t - S / 3) / 2) = S - 1 + 4 * t := by
  refine ⟨?_, fit_par _ _ (by omega), ?_⟩
  · rw [GAB12.f_impar _ _ (by omega)]; omega
  · rw [GAB12.f_impar _ _ (by omega)]; omega

/-- Elección por paridad: si H ≥ 3, la rama t mód 2 cae en la clase p mód 4. -/
theorem eleccion (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : 3 ≤ H) (hS2 : S % 2 = 0)
    (t : Int) : EnW S (S - 1 + 6 * t - 2 * ((S + 1) / 4) * (t % 2)) := by
  have h8 := S_mod8 S H hR hH hS2
  have : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases this with e | e <;> rw [e] <;> unfold EnW <;> omega

/-! ## Menores -/

/-- Ejemplo de R2 p. 1: el ciclo de 1389 en (0, 220). -/
theorem ciclo_1389 : (List.range 6).map (fun k => git 0 220 k 1389)
    = [1389, 2083, 3124, 2302, 1754, 1389] := by decide

/-- t_0 = 1232, t_{j+1} = ⌈3t_j/2⌉. -/
def tj : Nat → Nat
  | 0 => 1232
  | j + 1 => (3 * tj j + 1) / 2

/-- n_j = 660 + 2t_j crece estrictamente y g(n_{j+1}) = n_j, con n_0 = 3124. -/
theorem cadena_660 (j : Nat) : 660 + 2 * tj 0 = 3124 ∧ 660 + 2 * tj j < 660 + 2 * tj (j + 1) ∧
    g 0 220 (660 + 2 * tj (j + 1)) = 660 + 2 * tj j ∧ git 0 220 j (660 + 2 * tj j) = 3124 := by
  have hpos : ∀ i, 1232 ≤ tj i := by
    intro i
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => show 1232 ≤ (3 * tj i + 1) / 2; omega
  have hg : ∀ i, g 0 220 (660 + 2 * tj (i + 1)) = 660 + 2 * tj i := by
    intro i
    show g 0 220 (660 + 2 * ((3 * tj i + 1) / 2)) = _
    unfold g; rw [if_neg (by omega)]; omega
  refine ⟨rfl, ?_, hg j, ?_⟩
  · have := hpos j
    show _ < 660 + 2 * ((3 * tj j + 1) / 2); omega
  · induction j with
    | zero => rfl
    | succ j ih => rw [GAB10.git_add 0 220 j 1]; show git 0 220 j (g 0 220 (660 + 2 * tj (j + 1))) = _; rw [hg j, ih]

/-- El dominio n ≥ 1 es invariante. -/
theorem dominio (a b n : Nat) (hn : 1 ≤ n) : 1 ≤ g a b n := by unfold g; split <;> omega

/-- s impar: h omite la clase s mód 4 en los impares. -/
theorem omite_impar (S w : Int) (hS : S % 2 = 0) (hw : w % 2 = 1) : h S w % 4 ≠ (S + 1) % 4 := by
  unfold h; omega

/-- s par: h omite la clase 2 − s mód 4 en los impares. -/
theorem omite_par (S w : Int) (hS : S % 2 = 1) (hw : w % 2 = 1) : h S w % 4 ≠ (1 - S) % 4 := by
  unfold h; omega

/-- H = 2 y s par obligan a s ≡ 0 (mód 4); la clase omitida es 2 y G = h en los impares
    que no van a †. -/
theorem H2_par (S : Int) (hR : RetornoEn S 2) (hS : S % 2 = 1) :
    S % 4 = 3 ∧ ∀ w : Int, 0 < w → w % 2 = 1 → ¬ (2 : Int) ^ 2 ∣ h S w →
      h S w % 2 = 1 ∧ G S w = h S w := by
  obtain ⟨hc1, hA⟩ := c_uno S 2 hR (Nat.le_refl _)
  have h4 : (4 : Int) ∣ h S (c S 1) := hR.2.1
  rw [hc1] at h4
  have h3 : S % 4 = 3 := by unfold h at h4; omega
  refine ⟨h3, fun w _ ho hd => ?_⟩
  have h1 := omite_par S w hS ho
  have h2 : ¬ (4 : Int) ∣ h S w := hd
  have hi : h S w % 2 = 1 := by omega
  refine ⟨hi, ?_⟩
  show h S w + c S (v2 (h S w).natAbs) = _
  rw [GABR1.v2_impar _ (by omega), show c S 0 = 0 by rw [c]]
  omega

/-! ## Datos de la tabla de R2: s = 143 y s = 252 -/

theorem nivel (S x q : Int) (i l : Nat) (hc : c S i = x) (hp : h S x = q)
    (hv : v2 q.natAbs = l) (hl : l < i + 1) :
    p S (i + 1) = q ∧ c S (i + 1) = q + c S l ∧ T S (i + 1) = T S l + (l + (1 + T S i)) := by
  have e : h S (c S i) = q := by rw [hc, hp]
  refine ⟨e, ?_, ?_⟩
  · rw [c, e, hv, dif_pos hl]
  · rw [T, e, hv, dif_pos hl]

theorem datos_143 : RetornoEn 142 8 ∧ Q 142 8 = 1 ∧ P 142 8 = 32 ∧ R 142 8 = 1129 := by
  have c0 : c 142 0 = 0 := by rw [c]
  have t0 : T 142 0 = 0 := by rw [T]
  obtain ⟨p1, c1, t1⟩ := nivel 142 0 47 0 0 c0 (by decide) (by simp [v2]) (by decide)
  rw [c0] at c1; rw [t0] at t1
  obtain ⟨p2, c2, t2⟩ := nivel 142 47 78 1 1 c1 (by decide) (by simp [v2]) (by decide)
  rw [c1] at c2; rw [t1] at t2
  obtain ⟨p3, c3, t3⟩ := nivel 142 125 130 2 1 c2 (by decide) (by simp [v2]) (by decide)
  rw [c1] at c3; rw [t1, t2] at t3
  obtain ⟨p4, c4, t4⟩ := nivel 142 177 165 3 0 c3 (by decide) (by simp [v2]) (by decide)
  rw [c0] at c4; rw [t0, t3] at t4
  obtain ⟨p5, c5, t5⟩ := nivel 142 165 157 4 0 c4 (by decide) (by simp [v2]) (by decide)
  rw [c0] at c5; rw [t0, t4] at t5
  obtain ⟨p6, c6, t6⟩ := nivel 142 157 152 5 3 c5 (by decide) (by simp [v2]) (by decide)
  rw [c3] at c6; rw [t3, t5] at t6
  obtain ⟨p7, c7, t7⟩ := nivel 142 329 266 6 1 c6 (by decide) (by simp [v2]) (by decide)
  rw [c1] at c7; rw [t1, t6] at t7
  have p8 : p 142 8 = 256 := by show h 142 (c 142 7) = 256; rw [c7]; decide
  refine ⟨⟨by decide, by rw [p8]; decide, fun i h1 h2 => ?_⟩, by unfold Q; rw [p8]; decide, ?_, ?_⟩
  · have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with e | e | e | e | e | e | e <;> subst e
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide
    · rw [p4]; decide
    · rw [p5]; decide
    · rw [p6]; decide
    · rw [p7]; decide
  · show 8 + (1 + T 142 7) = 32
    rw [t7]
  · unfold R; simp only [Cmax]; rw [c0, c1, c2, c3, c4, c5, c6, c7]; decide

theorem datos_252 : RetornoEn 251 3 ∧ Q 251 3 = 22 ∧ P 251 3 = 6 ∧ R 251 3 = 668 := by
  obtain ⟨hR, hQ⟩ := retorno_s252
  have c0 : c 251 0 = 0 := by rw [c]
  have t0 : T 251 0 = 0 := by rw [T]
  obtain ⟨_, c1, t1⟩ := nivel 251 0 83 0 0 c0 (by decide) (by simp [v2]) (by decide)
  rw [c0] at c1; rw [t0] at t1
  obtain ⟨_, c2, t2⟩ := nivel 251 83 139 1 0 c1 (by decide) (by simp [v2]) (by decide)
  rw [c0] at c2; rw [t0, t1] at t2
  exact ⟨hR, hQ, by show 3 + (1 + T 251 2) = 6; rw [t2], by unfold R; simp only [Cmax]; rw [c0, c1, c2]; decide⟩

/-- s = 143 en (1, 47): el testigo y = 1133 (n = 1132) da infinitas excepciones. -/
theorem infinitas_143 : ExcInfinitas 1 47 := by
  obtain ⟨hR, hQ, _, hRR⟩ := datos_143
  refine (criterio_total 1 47 8 hR (by show 0 < Q 142 8; rw [hQ]; decide) (by decide)).2
    ⟨1132, (acaba_iff 1 47 1132).2 ⟨479, ⟨26, by decide, by decide +kernel⟩, 89, by decide +kernel⟩,
      ⟨by decide, fun _ => by decide⟩, ?_, ?_⟩
  · show R 142 8 < 1133; rw [hRR]; decide
  · show 2 * 1133 ≤ 3 * R 142 8; rw [hRR]; decide

/-- s = 252 en (0, 84): el testigo y = 693 (n = 694) da infinitas excepciones. -/
theorem infinitas_252 : ExcInfinitas 0 84 := by
  obtain ⟨hR, hQ, _, hRR⟩ := datos_252
  refine (criterio_total 0 84 3 hR (by show 0 < Q 251 3; rw [hQ]; decide) (by decide)).2
    ⟨694, (acaba_iff 0 84 694).2 ⟨694, ⟨7, by decide, by decide +kernel⟩, 0, rfl⟩,
      ⟨by decide, fun h => absurd h (by decide)⟩, ?_, ?_⟩
  · show R 251 3 < 693; rw [hRR]; decide
  · show 2 * 693 ≤ 3 * R 251 3; rw [hRR]; decide

/-! ## No vacuidad: las hipótesis se cumplen en casos concretos -/

/-- `criterio_total` se aplica con H ≥ 3 y se dan los dos resultados: infinitas en (0, 84),
    finitas en (0, 12). -/
theorem no_vacuo_criterio :
    (∃ H, 3 ≤ H ∧ RetornoEn (2 * (0 : Nat) + 3 * (84 : Nat) - 1) H ∧
      0 < Q (2 * (0 : Nat) + 3 * (84 : Nat) - 1) H ∧ ExcInfinitas 0 84) ∧
    (∃ H, 3 ≤ H ∧ RetornoEn (2 * (0 : Nat) + 3 * (12 : Nat) - 1) H ∧
      0 < Q (2 * (0 : Nat) + 3 * (12 : Nat) - 1) H ∧ ¬ ExcInfinitas 0 12) := by
  constructor
  · obtain ⟨hR, hQ, _, _⟩ := datos_252
    exact ⟨3, by decide, hR, by show 0 < Q 251 3; rw [hQ]; decide, infinitas_252⟩
  · obtain ⟨hR, hQ, _, _⟩ := GABR1.puro3 35 11 19 24 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    refine ⟨3, by decide, hR, by show 0 < Q 35 3; rw [hQ]; decide, fun hi => ?_⟩
    obtain ⟨n, h1, h2⟩ := hi 36
    have := GABR1.cuenca_s36 n (by omega)
    by_cases hm : n ∈ [1, 23, 34, 36]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
    · exact no_tiende_de_ciclo _ n h2 (fun B => by
        obtain ⟨K, hK⟩ := (this.2 hm).1 B
        exact ⟨K, fun k hk => by rw [← git_orb]; exact hK k hk⟩)

/-- El decisor devuelve sus tres valores posibles. -/
theorem no_vacuo_decisor : excepciones 0 84 = some true ∧ excepciones 0 12 = some false ∧
    excepciones 0 0 = none := by
  obtain ⟨⟨H1, _, a2, a3, a4⟩, ⟨H2, _, b2, b3, b4⟩⟩ := no_vacuo_criterio
  refine ⟨(excepciones_valor 0 84 true).2 ⟨H1, a2, a3, fun _ => a4, fun _ => rfl⟩,
    (excepciones_valor 0 12 false).2 ⟨H2, b2, b3, fun h => absurd h (by simp), fun h => absurd h b4⟩,
    (excepciones_correcta 0 0).2.2.2 ?_⟩
  rintro ⟨H, h1, _⟩
  exact GABR2.sin_retorno_s0 H h1.1 h1.2.1

/-- G se puede aplicar, hay w que evitan † y w que van a † (s = 252, H = 3). -/
theorem no_vacuo_G : (∃ w : Int, 0 < w ∧ w % 2 = 1 ∧ Evita 251 3 w) ∧
    (∃ w : Int, 0 < w ∧ w % 2 = 1 ∧ ¬ Evita 251 3 w) := by
  obtain ⟨hR, hQ, _, _⟩ := datos_252
  constructor
  · refine ⟨693, by decide, by decide, (evita_iff_ciclo 0 84 3 694 hR
      (by show 0 < Q 251 3; rw [hQ]; decide) (by decide) (by decide)).2 ?_⟩
    exact (acaba_iff 0 84 694).2 ⟨694, ⟨7, by decide, by decide +kernel⟩, 0, rfl⟩
  · exact ⟨139, by decide, by decide, fun he => he 0 (by show (8 : Int) ∣ h 251 139; decide)⟩

/-- Las ramas de `ramas_impar` y `eleccion` tienen parámetros: s = 143 es impar con H = 8. -/
theorem no_vacuo_ramas : RetornoEn 142 8 ∧ (142 : Int) % 2 = 0 ∧ R 142 8 < 142 - 1 + 4 * 248 := by
  obtain ⟨hR, _, _, hRR⟩ := datos_143
  exact ⟨hR, by decide, by rw [hRR]; decide⟩

end GABR3

namespace GABR4
open GAB4 GAB5 GAB6 GAB10 GAB11 GAB12

/-- H = 3 y s impar: en W, si 4 divide a h(w), también 8 (R2 p. 4). -/
theorem cuatro_da_ocho (S : Int) (hR : RetornoEn S 3) (hS2 : S % 2 = 0) (w : Int)
    (hw : w % 4 = (S - 1) % 4) (h4 : (4 : Int) ∣ h S w) : (8 : Int) ∣ h S w := by
  have h8 := S_mod8 S 3 hR (Nat.le_refl _) hS2
  unfold h at h4 ⊢
  omega

/-- **Flechas ordinarias (R2 p. 4).** H = 2 o 3 y s impar. Para todo w = S − 1 + 4t cuya
    flecha no vaya a † (2^H no divide a h(w)), G(w) = S − 1 + 4t' con
    3t' = 2t si h(w) es impar, y 3t' = 2t + ⌊s/4⌋ si h(w) es par.
    No se pide que w evite † más adelante, ni que Q sea positivo. -/
theorem flecha_ordinaria (S : Int) (H : Nat) (hR : RetornoEn S H) (hH : H = 2 ∨ H = 3)
    (hS2 : S % 2 = 0) (t : Int) (hd : ¬ (2 : Int) ^ H ∣ h S (S - 1 + 4 * t)) :
    ∃ t', G S (S - 1 + 4 * t) = S - 1 + 4 * t' ∧
      ((h S (S - 1 + 4 * t) % 2 = 1 ∧ 3 * t' = 2 * t) ∨
       (h S (S - 1 + 4 * t) % 2 = 0 ∧ 3 * t' = 2 * t + (S + 1) / 4)) := by
  have h6 := GABR3.s_mod6 S H hR (by omega) hS2
  obtain ⟨hc1, hA⟩ := c_uno S H hR (by omega)
  have hom := GABR3.omite_impar S (S - 1 + 4 * t) hS2 (by omega)
  have h4 : ¬ (4 : Int) ∣ h S (S - 1 + 4 * t) := by
    intro h4
    rcases hH with e | e
    · subst e; exact hd h4
    · subst e; exact hd (cuatro_da_ocho S hR hS2 _ (by omega) h4)
  have hG : G S (S - 1 + 4 * t)
      = h S (S - 1 + 4 * t) + c S (v2 (h S (S - 1 + 4 * t)).natAbs) := rfl
  have hx : h S (S - 1 + 4 * t) = (2 * (S - 1 + 4 * t) + S) / 3 := rfl
  by_cases ho : h S (S - 1 + 4 * t) % 2 = 1
  · rw [GABR1.v2_impar _ (by omega), show c S 0 = 0 by rw [c]] at hG
    exact ⟨2 * t / 3, by omega, Or.inl ⟨ho, by omega⟩⟩
  · rw [GABR3.v2_dos _ (by omega), hc1] at hG
    have hx2 : h S (S - 1 + 4 * t) % 4 = 2 := by omega
    generalize hX : h S (S - 1 + 4 * t) = X at *
    obtain ⟨k, hk⟩ : ∃ k, S = 6 * k + 4 := ⟨S / 6, by omega⟩
    have hA3 : S / 3 = 2 * k + 1 := by omega
    rw [hA3] at hG
    have hdiv : (2 * t + (S + 1) / 4) % 3 = 0 := by
      obtain ⟨q, hq⟩ : ∃ q, X = 4 * q + 2 := ⟨X / 4, by omega⟩
      have e1 : 3 * X ≤ 18 * k + 10 + 8 * t ∧ 18 * k + 10 + 8 * t ≤ 3 * X + 2 := by omega
      have e2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases e2 with e | e
      · obtain ⟨l, hl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
        have : (S + 1) / 4 = 3 * l + 1 := by omega
        omega
      · obtain ⟨l, hl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
        have : (S + 1) / 4 = 3 * l + 2 := by omega
        omega
    obtain ⟨t', ht'⟩ : ∃ t', 2 * t + (S + 1) / 4 = 3 * t' := ⟨(2 * t + (S + 1) / 4) / 3, by omega⟩
    refine ⟨t', ?_, Or.inr ⟨by omega, by omega⟩⟩
    omega

/-- No vacuidad y diferencia real con `GAB12.flecha_t`: en S = 22 (s = 23, H = 2) hay flechas
    ordinarias de los dos tipos desde w que sí escapan más adelante, y además flechas a †. -/
theorem no_vacuo_flecha :
    RetornoEn 22 2 ∧
    (Alcanza 22 2 93 ∧ h 22 93 % 2 = 1 ∧ ¬ (2 : Int) ^ 2 ∣ h 22 93) ∧
    (Alcanza 22 2 65 ∧ h 22 65 % 2 = 0 ∧ ¬ (2 : Int) ^ 2 ∣ h 22 65) ∧
    (2 : Int) ^ 2 ∣ h 22 25 := by
  obtain ⟨hR, _⟩ := GABR1.puro2 22 7 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hR, ⟨⟨4, by decide⟩, by decide, by decide⟩, ⟨⟨4, by decide⟩, by decide, by decide⟩,
    by decide⟩

/-- El caso H = 3 con s impar también ocurre: s = 263. -/
theorem no_vacuo_H3 : RetornoEn 262 3 ∧ (262 : Int) % 2 = 0 := by
  obtain ⟨hR, _⟩ := GABR1.puro3 262 87 145 184 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨hR, by decide⟩

end GABR4

namespace GABR5
open GAB4 GABR2

/-! ## 1. El ciclo, transición a transición

x_i = h^i(0) es `GABR2.xh S i`, como en R2 p. 5. -/

/-- Las cinco transiciones 4m → 6m → 9m → 6m + x_1 → 4m + x_2 → 4m, cada una un solo paso
    de f, con la paridad de cada punto. -/
def CincoPasos (S m : Int) : Prop :=
  (4 * m % 2 = 0 ∧ f S (4 * m) = 6 * m) ∧
  (6 * m % 2 = 0 ∧ f S (6 * m) = 9 * m) ∧
  (9 * m % 2 = 1 ∧ f S (9 * m) = 6 * m + xh S 1) ∧
  ((6 * m + xh S 1) % 2 = 1 ∧ f S (6 * m + xh S 1) = 4 * m + xh S 2) ∧
  ((4 * m + xh S 2) % 2 = 1 ∧ f S (4 * m + xh S 2) = 4 * m)

/-- Lo que usa el ciclo: x_1, x_2 y m impares y 2x_2 + S = 4m + 1. -/
theorem cinco_pasos (S m : Int) (o1 : xh S 1 % 2 = 1) (o2 : xh S 2 % 2 = 1)
    (hm : 2 * xh S 2 + S = 4 * m + 1) (om : m % 2 = 1) : CincoPasos S m := by
  have e1 : xh S 1 = (2 * 0 + S) / 3 := rfl
  have e2 : xh S 2 = (2 * xh S 1 + S) / 3 := rfl
  unfold CincoPasos
  generalize xh S 1 = x1 at *
  generalize xh S 2 = x2 at *
  refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
  all_goals unfold f; split <;> omega

/-- El periodo mínimo es exactamente 5: se vuelve a 4m solo en múltiplos de 5. -/
theorem periodo_cinco (S m : Int) (hc : CincoPasos S m) (d : Nat) : fit S d (4 * m) = 4 * m ↔ d % 5 = 0 := by
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨o3, a3⟩, ⟨o4, a4⟩, ⟨o5, a5⟩⟩ := hc
  have key : ∀ q, fit S (5 * q) (4 * m) = 4 * m := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih =>
      show f S (f S (f S (f S (f S (fit S (5 * q) (4 * m)))))) = _
      rw [ih, a1, a2, a3, a4, a5]
  have k0 := key (d / 5)
  have k1 : fit S (5 * (d / 5) + 1) (4 * m) = 6 * m := by show f S _ = _; rw [k0, a1]
  have k2 : fit S (5 * (d / 5) + 2) (4 * m) = 9 * m := by show f S _ = _; rw [k1, a2]
  have k3 : fit S (5 * (d / 5) + 3) (4 * m) = 6 * m + xh S 1 := by show f S _ = _; rw [k2, a3]
  have k4 : fit S (5 * (d / 5) + 4) (4 * m) = 4 * m + xh S 2 := by show f S _ = _; rw [k3, a4]
  constructor
  · intro h
    have : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    rcases this with e | e | e | e | e
    · exact e
    · rw [show 5 * (d / 5) + 1 = d by omega, h] at k1; omega
    · rw [show 5 * (d / 5) + 2 = d by omega, h] at k2; omega
    · rw [show 5 * (d / 5) + 3 = d by omega, h] at k3; omega
    · rw [show 5 * (d / 5) + 4 = d by omega, h] at k4; omega
  · intro h
    rw [show 5 * (d / 5) = d by omega] at k0
    exact k0

/-! ## 2. Las dos progresiones, con la tabla de R2 -/

theorem xh1 (S : Int) : xh S 1 = S / 3 := by
  show (2 * 0 + S) / 3 = _
  rw [Int.mul_zero, Int.zero_add]

theorem xh2 (S : Int) : xh S 2 = (2 * xh S 1 + S) / 3 := rfl

theorem xh3 (S : Int) : xh S 3 = (2 * xh S 2 + S) / 3 := rfl

theorem xh4 (S : Int) : xh S 4 = (2 * xh S 3 + S) / 3 := rfl

/-- Tabla de R2 p. 5, s = 660 + 2592k (S = s − 1): x_1, x_2, x_3, x_4. -/
theorem valores_660 (k : Nat) :
    xh (659 + 2592 * k) 1 = 219 + 864 * k ∧ xh (659 + 2592 * k) 2 = 365 + 1440 * k ∧
    xh (659 + 2592 * k) 3 = 463 + 1824 * k ∧ xh (659 + 2592 * k) 4 = 528 + 2080 * k := by
  have e1 := xh1 (659 + 2592 * k)
  have e2 := xh2 (659 + 2592 * k)
  have e3 := xh3 (659 + 2592 * k)
  have e4 := xh4 (659 + 2592 * k)
  omega

/-- Tabla de R2 p. 5, s = 720 + 2592k. -/
theorem valores_720 (k : Nat) :
    xh (719 + 2592 * k) 1 = 239 + 864 * k ∧ xh (719 + 2592 * k) 2 = 399 + 1440 * k ∧
    xh (719 + 2592 * k) 3 = 505 + 1824 * k ∧ xh (719 + 2592 * k) 4 = 576 + 2080 * k := by
  have e1 := xh1 (719 + 2592 * k)
  have e2 := xh2 (719 + 2592 * k)
  have e3 := xh3 (719 + 2592 * k)
  have e4 := xh4 (719 + 2592 * k)
  omega

/-- **Ciclo de R2 p. 5, primera progresión.** Para todo k, con S = 659 + 2592k y
    m = 347 + 1368k: m es impar, 2x_2 + S = 4m + 1, se cumplen las cinco transiciones, el
    periodo mínimo es 5, y 9m es impar y mayor que S. -/
theorem ciclo_660 (k : Nat) :
    ((347 + 1368 * k : Int) % 2 = 1 ∧
      2 * xh (659 + 2592 * k) 2 + (659 + 2592 * k) = 4 * (347 + 1368 * k) + 1) ∧
    CincoPasos (659 + 2592 * k) (347 + 1368 * k) ∧
    (∀ d, fit (659 + 2592 * k) d (4 * (347 + 1368 * k)) = 4 * (347 + 1368 * k) ↔ d % 5 = 0) ∧
    (9 * (347 + 1368 * k : Int) % 2 = 1 ∧ (659 + 2592 * k : Int) < 9 * (347 + 1368 * k)) := by
  obtain ⟨e1, e2, _, _⟩ := valores_660 k
  have hc := cinco_pasos (659 + 2592 * k) (347 + 1368 * k) (by omega) (by omega) (by omega)
    (by omega)
  exact ⟨⟨by omega, by omega⟩, hc,
    periodo_cinco _ _ hc, by omega, by omega⟩

/-- **Ciclo de R2 p. 5, segunda progresión.** S = 719 + 2592k y m = 379 + 1368k. -/
theorem ciclo_720 (k : Nat) :
    ((379 + 1368 * k : Int) % 2 = 1 ∧
      2 * xh (719 + 2592 * k) 2 + (719 + 2592 * k) = 4 * (379 + 1368 * k) + 1) ∧
    CincoPasos (719 + 2592 * k) (379 + 1368 * k) ∧
    (∀ d, fit (719 + 2592 * k) d (4 * (379 + 1368 * k)) = 4 * (379 + 1368 * k) ↔ d % 5 = 0) ∧
    (9 * (379 + 1368 * k : Int) % 2 = 1 ∧ (719 + 2592 * k : Int) < 9 * (379 + 1368 * k)) := by
  obtain ⟨e1, e2, _, _⟩ := valores_720 k
  have hc := cinco_pasos (719 + 2592 * k) (379 + 1368 * k) (by omega) (by omega) (by omega)
    (by omega)
  exact ⟨⟨by omega, by omega⟩, hc,
    periodo_cinco _ _ hc, by omega, by omega⟩

/-! ## 3. Dominio y ciclo en la variable original n -/

/-- «El ciclo entero queda en el dominio para cualquier representante»: los cinco puntos son
    al menos s, y s ≥ 2a. Vale para las dos progresiones. -/
theorem ciclo_dominio (a b k : Nat) (m : Int)
    (h : (2 * a + 3 * b = 660 + 2592 * k ∧ m = 347 + 1368 * k) ∨
      (2 * a + 3 * b = 720 + 2592 * k ∧ m = 379 + 1368 * k)) :
    2 * a ≤ 2 * a + 3 * b ∧
    ((2 * a + 3 * b : Nat) : Int) ≤ 4 * m ∧ ((2 * a + 3 * b : Nat) : Int) ≤ 6 * m ∧
    ((2 * a + 3 * b : Nat) : Int) ≤ 9 * m ∧
    ((2 * a + 3 * b : Nat) : Int) ≤ 6 * m + xh (2 * a + 3 * b - 1) 1 ∧
    ((2 * a + 3 * b : Nat) : Int) ≤ 4 * m + xh (2 * a + 3 * b - 1) 2 := by
  have e1 := xh1 (2 * a + 3 * b - 1)
  have e2 := xh2 (2 * a + 3 * b - 1)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- El ciclo en n = y + 1 − 2a, para todo (a, b) con 2a + 3b = 660 + 2592k: los cinco
    valores son naturales ≥ 1 y cada flecha es un paso de g_ab. Las restas son exactas. -/
theorem ciclo_n_660 (k a b : Nat) (hs : 2 * a + 3 * b = 660 + 2592 * k) :
    2 * a < 1389 + 5472 * k ∧
    g a b (1389 + 5472 * k - 2 * a) = 2083 + 8208 * k - 2 * a ∧
    g a b (2083 + 8208 * k - 2 * a) = 3124 + 12312 * k - 2 * a ∧
    g a b (3124 + 12312 * k - 2 * a) = 2302 + 9072 * k - 2 * a ∧
    g a b (2302 + 9072 * k - 2 * a) = 1754 + 6912 * k - 2 * a ∧
    g a b (1754 + 6912 * k - 2 * a) = 1389 + 5472 * k - 2 * a := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold g <;> split <;> omega

theorem ciclo_n_720 (k a b : Nat) (hs : 2 * a + 3 * b = 720 + 2592 * k) :
    2 * a < 1517 + 5472 * k ∧
    g a b (1517 + 5472 * k - 2 * a) = 2275 + 8208 * k - 2 * a ∧
    g a b (2275 + 8208 * k - 2 * a) = 3412 + 12312 * k - 2 * a ∧
    g a b (3412 + 12312 * k - 2 * a) = 2514 + 9072 * k - 2 * a ∧
    g a b (2514 + 9072 * k - 2 * a) = 1916 + 6912 * k - 2 * a ∧
    g a b (1916 + 6912 * k - 2 * a) = 1517 + 5472 * k - 2 * a := by
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold g <;> split <;> omega

/-! ## 4. No vacuidad -/

/-- Para cada k hay parejas (a, b) en las dos progresiones, y con más de un representante. -/
theorem no_vacuo_parametros (k : Nat) :
    (∃ a b a' b' : Nat, a ≠ a' ∧ 2 * a + 3 * b = 660 + 2592 * k ∧
      2 * a' + 3 * b' = 660 + 2592 * k) ∧
    (∃ a b a' b' : Nat, a ≠ a' ∧ 2 * a + 3 * b = 720 + 2592 * k ∧
      2 * a' + 3 * b' = 720 + 2592 * k) :=
  ⟨⟨0, 220 + 864 * k, 330 + 1296 * k, 0, by omega, by omega, by omega⟩,
    ⟨0, 240 + 864 * k, 360 + 1296 * k, 0, by omega, by omega, by omega⟩⟩

/-- Los dos ciclos con k = 0, calculados con g: s = 660 en (0, 220) y en (330, 0), y
    s = 720 en (0, 240). -/
theorem no_vacuo_ciclos :
    (List.range 6).map (fun j => git 0 220 j 1389) = [1389, 2083, 3124, 2302, 1754, 1389] ∧
    (List.range 6).map (fun j => git 330 0 j 729) = [729, 1423, 2464, 1642, 1094, 729] ∧
    (List.range 6).map (fun j => git 0 240 j 1517) = [1517, 2275, 3412, 2514, 1916, 1517] := by
  decide

end GABR5

namespace GABR6
open GAB4 GAB5 GAB6 GAB10 GAB15 GAB16 GABR1

/-! ## 1. Entradas y primera entrada (R1 §4) -/

/-- Coordenada y del paso k: y = g^k(n) + 2a − 1, en enteros. -/
def Y (a b n k : Nat) : Int := (git a b k n : Int) + 2 * a - 1

/-- Entrada real de R1 §4: w = 3^H·m con m > 0 impar. -/
def Entrada (H : Nat) (w : Int) : Prop := ∃ m : Int, 0 < m ∧ m % 2 = 1 ∧ w = 3 ^ H * m

/-- k0 es el primer paso en que la órbita de n está en una entrada. -/
def PrimeraEntrada (a b H n k0 : Nat) : Prop :=
  Entrada H (Y a b n k0) ∧ ∀ k, k < k0 → ¬ Entrada H (Y a b n k)

/-- Cota de R1 entre dos valores u (inicial) y v (tras t pasos):
    v ≥ u·(3/2)^(−H−1)·(3/2)^(t/q), elevada a q para escribirla con enteros. -/
def CotaR1 (H q t : Nat) (u v : Int) : Prop :=
  2 ^ ((H + 1) * q) * (3 ^ t * u ^ q) ≤ 3 ^ ((H + 1) * q) * (2 ^ t * v ^ q)

/-- En ruptura (Q impar), Q > 0 sale solo: no hace falta pedirlo. -/
theorem Q_pos_de_ruptura (a b H : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) : 0 < Q (2 * a + 3 * b - 1) H := by
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    exact absurd hR.2.1 (GABR2.sin_retorno_s0 H hR.1)
  · have hS : (0 : Int) ≤ 2 * a + 3 * b - 1 := by omega
    have h1 := hR.1
    obtain ⟨i, rfl⟩ : ∃ i, H = i + 1 := ⟨H - 1, by omega⟩
    have hc := c_nonneg _ hS i
    have hp : 0 ≤ p (2 * a + 3 * b - 1) (i + 1) := by
      show 0 ≤ (2 * c (2 * a + 3 * b - 1) i + (2 * a + 3 * b - 1)) / 3
      omega
    have : 0 ≤ Q (2 * a + 3 * b - 1) (i + 1) :=
      Int.ediv_nonneg hp (Int.le_of_lt (Int.pow_pos (by decide)))
    omega

/-! ## 2. La cota desde cualquier entrada -/

theorem cota_y (S : Int) (H : Nat) (hR : RetornoEn S H) (hQ : 0 < Q S H)
    (himp : Q S H % 2 = 1) (m : Int) (hm : 0 < m) (t : Nat) :
    CotaR1 H (P S H + 1) t (3 ^ H * m) (fit S t (3 ^ H * m)) := by
  have hS := S_ge_3 S H hR hQ
  have hu : 0 < (3 : Int) ^ H * m := Int.mul_pos (Int.pow_pos (by decide)) hm
  have hv := fit_pos S (by omega) _ hu t
  have h := exp_y_fuerte S H hR hQ himp t m hm
  generalize fit S t (3 ^ H * m) = v at h hv ⊢
  generalize (3 : Int) ^ H * m = u at h hu ⊢
  obtain ⟨u', rfl⟩ : ∃ u' : Nat, u = u' := ⟨u.toNat, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v' : Nat, v = v' := ⟨v.toNat, by omega⟩
  have h' : 2 ^ H * (3 ^ (t / (P S H + 1)) * u') ≤ 3 ^ H * (2 ^ (t / (P S H + 1)) * v') := by
    exact_mod_cast h
  have := quitar_suelo H (P S H + 1) t u' v' (Nat.succ_pos _) h'
  unfold CotaR1
  exact_mod_cast this

/-- **Desde cualquier entrada.** En ruptura, si la órbita de n está en una entrada en el
    paso k0, la cota de R1 vale desde k0 para todo t. -/
theorem cota_desde_entrada (a b H n k0 : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (he : Entrada H (Y a b n k0)) (t : Nat) :
    CotaR1 H (P (2 * a + 3 * b - 1) H + 1) t (Y a b n k0) (Y a b n (t + k0)) := by
  obtain ⟨m, hm, _, e⟩ := he
  have h := cota_y _ H hR (Q_pos_de_ruptura a b H hR himp) himp m hm t
  rw [← e] at h
  unfold Y at h ⊢
  rw [puente_iter, ← GAB10.git_add] at h
  exact h

/-! ## 3. Existencia y unicidad de la primera entrada -/

theorem existe_entrada (a b H n : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (hQ : 0 < Q (2 * a + 3 * b - 1) H) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k, Entrada H (Y a b n k) := by
  obtain ⟨k, m, hm, e⟩ := (diverge_iff_alcanza a b H n hR hQ).mp ht
  obtain ⟨u, hu, ho⟩ := v2_int m (by omega)
  generalize v2 m.natAbs = r at hu
  have hu0 : 0 < u := pos_factor (2 ^ r) u (Int.pow_pos (by decide)) (by rw [← hu]; exact hm)
  refine ⟨r + k, 3 ^ r * u, Int.mul_pos (Int.pow_pos (by decide)) hu0, pow3_impar r u ho, ?_⟩
  have h := bajada (2 * a + 3 * b - 1) r (3 ^ H * u)
  have e1 : (2 : Int) ^ r * (3 ^ H * u) = (git a b k n : Int) + 2 * a - 1 := by
    rw [e, hu]; ac_rfl
  rw [e1, puente_iter, ← GAB10.git_add] at h
  unfold Y
  rw [h]; ac_rfl

theorem existe_primera (a b H n : Nat) (h : ∃ k, Entrada H (Y a b n k)) :
    ∃ k0, PrimeraEntrada a b H n k0 := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h' : ∃ j, j < k ∧ Entrada H (Y a b n j)
    · obtain ⟨j, hj, he⟩ := h'
      exact ih j hj he
    · exact ⟨k, hk, fun j hj he => h' ⟨j, hj, he⟩⟩

theorem primera_unica (a b H n k k' : Nat) (h : PrimeraEntrada a b H n k)
    (h' : PrimeraEntrada a b H n k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with hl | e | hl
  · exact absurd h.1 (h'.2 k hl)
  · exact e
  · exact absurd h'.1 (h.2 k' hl)

/-- **R1 §4, tal como está escrita.** Hipótesis: hay ruptura (primer retorno en H con Q
    impar) y la semilla n escapa. Entonces existe la primera entrada k0, es única, y desde
    ella, para todo t,
    y_t ≥ w_0·(3/2)^(−H−1)·(3/2)^(t/(P+1)). -/
theorem cota_primera_entrada (a b H n : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (ht : TiendeInf (fun k => git a b k n)) :
    ∃ k0, PrimeraEntrada a b H n k0 ∧ (∀ k, PrimeraEntrada a b H n k → k = k0) ∧
      ∀ t, CotaR1 H (P (2 * a + 3 * b - 1) H + 1) t (Y a b n k0) (Y a b n (t + k0)) := by
  obtain ⟨k0, h0⟩ := existe_primera a b H n
    (existe_entrada a b H n hR (Q_pos_de_ruptura a b H hR himp) ht)
  exact ⟨k0, h0, fun k hk => primera_unica a b H n k k0 hk h0,
    cota_desde_entrada a b H n k0 hR himp h0.1⟩

/-! ## 4. La misma cota desde el objetivo de R1 §5 (múltiplos de 2^H) -/

theorem subir_base (e q r t : Nat) (hq : 1 ≤ q) (y w v : Nat) (hw : 2 ^ r * w = 3 ^ r * y)
    (h : 2 ^ (e * q) * (3 ^ t * w ^ q) ≤ 3 ^ (e * q) * (2 ^ t * v ^ q)) :
    2 ^ (e * q) * (3 ^ (t + r) * y ^ q) ≤ 3 ^ (e * q) * (2 ^ (t + r) * v ^ q) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
  have k1 : 3 ^ r * y ^ (d + 1) ≤ 2 ^ r * w ^ (d + 1) := by
    have a1 := congrArg (· ^ (d + 1)) hw
    simp only [Nat.mul_pow] at a1
    have a2 : (2 ^ r) ^ d ≤ (3 ^ r) ^ d :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) r) d
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (show 0 < 3 by decide)) :
      0 < (3 ^ r) ^ d)
    calc (3 ^ r) ^ d * (3 ^ r * y ^ (d + 1)) = (3 ^ r) ^ (d + 1) * y ^ (d + 1) := by
          rw [Nat.pow_succ (3 ^ r) d]; ac_rfl
      _ = (2 ^ r) ^ (d + 1) * w ^ (d + 1) := a1.symm
      _ = (2 ^ r) ^ d * (2 ^ r * w ^ (d + 1)) := by rw [Nat.pow_succ (2 ^ r) d]; ac_rfl
      _ ≤ (3 ^ r) ^ d * (2 ^ r * w ^ (d + 1)) := Nat.mul_le_mul_right _ a2
  generalize e * (d + 1) = E at h ⊢
  rw [Nat.pow_add 3 t r, Nat.pow_add 2 t r]
  calc 2 ^ E * (3 ^ t * 3 ^ r * y ^ (d + 1)) = 2 ^ E * 3 ^ t * (3 ^ r * y ^ (d + 1)) := by ac_rfl
    _ ≤ 2 ^ E * 3 ^ t * (2 ^ r * w ^ (d + 1)) := Nat.mul_le_mul_left _ k1
    _ = 2 ^ r * (2 ^ E * (3 ^ t * w ^ (d + 1))) := by ac_rfl
    _ ≤ 2 ^ r * (3 ^ E * (2 ^ t * v ^ (d + 1))) := Nat.mul_le_mul_left _ h
    _ = 3 ^ E * (2 ^ t * 2 ^ r * v ^ (d + 1)) := by ac_rfl

/-- **Desde el objetivo.** En ruptura, si en el paso k0 el valor y > 0 es múltiplo de 2^H,
    la misma cota vale desde k0. En particular, desde la primera llegada al objetivo. -/
theorem cota_desde_objetivo (a b H n k0 : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H)
    (himp : Q (2 * a + 3 * b - 1) H % 2 = 1) (hy : 0 < Y a b n k0)
    (hd : (2 : Int) ^ H ∣ Y a b n k0) (t : Nat) :
    CotaR1 H (P (2 * a + 3 * b - 1) H + 1) t (Y a b n k0) (Y a b n (t + k0)) := by
  have hQ := Q_pos_de_ruptura a b H hR himp
  have hS := S_ge_3 _ H hR hQ
  have hval : ∀ j, Y a b n (j + k0) = fit (2 * a + 3 * b - 1) j (Y a b n k0) := by
    intro j; unfold Y; rw [puente_iter, ← GAB10.git_add]
  rw [hval]
  generalize Y a b n k0 = y at hy hd ⊢
  obtain ⟨u, rfl⟩ := hd
  have hu : 0 < u := pos_factor _ u (Int.pow_pos (by decide)) hy
  have hv := fit_pos (2 * a + 3 * b - 1) (by omega) _ hy t
  obtain ⟨u', rfl⟩ : ∃ u' : Nat, u = u' := ⟨u.toNat, by omega⟩
  unfold CotaR1
  by_cases hc : H ≤ t
  · obtain ⟨j, rfl⟩ : ∃ j, t = j + H := ⟨t - H, by omega⟩
    have h := cota_y _ H hR hQ himp u' hu j
    rw [GAB4.fit_add, bajada] at hv ⊢
    unfold CotaR1 at h
    generalize fit (2 * a + 3 * b - 1) j (3 ^ H * (u' : Int)) = v at h hv ⊢
    obtain ⟨v', rfl⟩ : ∃ v' : Nat, v = v' := ⟨v.toNat, by omega⟩
    have := subir_base (H + 1) (P (2 * a + 3 * b - 1) H + 1) H j (Nat.succ_pos _)
      (2 ^ H * u') (3 ^ H * u') v' (by ac_rfl) (by exact_mod_cast h)
    exact_mod_cast this
  · obtain ⟨d, rfl⟩ : ∃ d, H = t + d := ⟨H - t, by omega⟩
    have e : fit (2 * a + 3 * b - 1) t (2 ^ (t + d) * (u' : Int)) = 3 ^ t * (2 ^ d * u') := by
      rw [Int.pow_add, Int.mul_assoc]; exact bajada _ t _
    rw [e]
    have := subir_base (t + d + 1) (P (2 * a + 3 * b - 1) (t + d) + 1) t 0 (Nat.succ_pos _)
      (2 ^ (t + d) * u') (3 ^ t * (2 ^ d * u')) (3 ^ t * (2 ^ d * u'))
      (by rw [Nat.pow_add]; ac_rfl)
      (by
        rw [Nat.pow_zero]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    rw [Nat.zero_add] at this
    exact_mod_cast this

/-! ## 5. No vacuidad -/

/-- s = 7, (a, b) = (2, 1): ruptura con H = 1, P = 2, Q = 1. La semilla n = 1 escapa. Su
    primera entrada es k0 = 2 (y: 4 → 6 → 9), no k0 = 0, y hay otra entrada en k = 6 (27). -/
theorem no_vacuo_entrada :
    RetornoEn (2 * (2 : Nat) + 3 * (1 : Nat) - 1) 1 ∧
    Q (2 * (2 : Nat) + 3 * (1 : Nat) - 1) 1 % 2 = 1 ∧
    P (2 * (2 : Nat) + 3 * (1 : Nat) - 1) 1 = 2 ∧
    TiendeInf (fun k => git 2 1 k 1) ∧
    (List.range 7).map (Y 2 1 1) = [4, 6, 9, 8, 12, 18, 27] ∧
    PrimeraEntrada 2 1 1 1 2 ∧ Entrada 1 (Y 2 1 1 6) := by
  obtain ⟨hR, hQ, hP, _⟩ := puro1 6 2 (by decide) (by decide)
  refine ⟨hR, by show Q 6 1 % 2 = 1; rw [hQ]; decide, hP,
    ((cuenca_s7 1 (by decide)).2 (by decide)).1, by decide,
    ⟨⟨3, by decide, by decide, by decide⟩, fun k hk => ?_⟩, ⟨9, by decide, by decide, by decide⟩⟩
  rintro ⟨m, _, hm, e⟩
  have : k = 0 ∨ k = 1 := by omega
  rcases this with h | h <;> subst h
  · have e' : (4 : Int) = 3 ^ 1 * m := e
    omega
  · have e' : (6 : Int) = 3 ^ 1 * m := e
    omega

/-- La cota aplicada a esa semilla: desde w_0 = 9 y para todo t,
    2^6·3^t·9^3 ≤ 3^6·2^t·y_t^3. -/
theorem ejemplo_cota (t : Nat) :
    2 ^ 6 * (3 ^ t * 9 ^ 3) ≤ 3 ^ 6 * (2 ^ t * Y 2 1 1 (t + 2) ^ 3) := by
  obtain ⟨hR, hQ, hP, _, _, he, _⟩ := no_vacuo_entrada
  have h := cota_desde_entrada 2 1 1 1 2 hR hQ he.1 t
  rw [hP] at h
  exact h

end GABR6

namespace GABR7
open GAB4 GAB5 GAB6 GAB8 GABR6

/-! ## 1. Pasos acelerados de R1 §5 -/

/-- Entrada impar de R1: y + c_v, con v = ν₂(y). Es el valor que examina el paso 3. -/
def W (S y : Int) : Int := y + c S (v2 y.natAbs)

/-- Paso acelerado de R1: F(y) = h(y + c_v). -/
def F (S y : Int) : Int := h S (W S y)

/-- Órbita acelerada: ac S k y = F^k(y). -/
def ac (S : Int) : Nat → Int → Int
  | 0, y => y
  | k + 1, y => F S (ac S k y)

/-- y está en la subclase b: y ≡ r + 2^H·3^k·b (mod 2^H·3^(k+H)). -/
def EnSub (H k : Nat) (r : Int) (b : Nat) (y : Int) : Prop :=
  ∃ t : Int, y = r + 2 ^ H * 3 ^ k * b + 2 ^ H * 3 ^ (k + H) * t

/-- La clase r módulo 2^H·3^k no toca el objetivo (múltiplos de 2^H) en los
    instantes acelerados 0, ..., k. -/
def FueraHasta (S : Int) (H k : Nat) (r : Int) : Prop :=
  ∀ i, i ≤ k → ¬ (2 : Int) ^ H ∣ ac S i r

/-! ## 2. El índice v no cambia al sumar múltiplos de 2^H -/

theorem v2_unico (x u : Int) (v : Nat) (h : x = 2 ^ v * u) (hu : u % 2 = 1) :
    v2 x.natAbs = v := by
  have h2 : ∀ n : Nat, (0 : Int) < 2 ^ n := fun n => Int.pow_pos (by decide)
  have hx : x ≠ 0 := by
    rw [h]; exact Int.mul_ne_zero (Int.ne_of_gt (h2 v)) (by omega)
  obtain ⟨u', h', hu'⟩ := v2_int x hx
  generalize v2 x.natAbs = w at h' ⊢
  rcases Nat.lt_trichotomy w v with hl | e | hl
  · obtain ⟨d, rfl⟩ : ∃ d, v = w + (d + 1) := ⟨v - w - 1, by omega⟩
    have e : (2 : Int) ^ w * u' = 2 ^ w * (2 ^ (d + 1) * u) := by
      rw [← h', h, Int.pow_add]; ac_rfl
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (h2 w)) e
    have := pow2_par d u
    omega
  · exact e
  · obtain ⟨d, rfl⟩ : ∃ d, w = v + (d + 1) := ⟨w - v - 1, by omega⟩
    have e : (2 : Int) ^ v * u = 2 ^ v * (2 ^ (d + 1) * u') := by
      rw [← h, h', Int.pow_add]; ac_rfl
    have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (h2 v)) e
    have := pow2_par d u'
    omega

theorem factor (H : Nat) (y : Int) (hnd : ¬ (2 : Int) ^ H ∣ y) :
    ∃ v u, v < H ∧ y = 2 ^ v * u ∧ u % 2 = 1 := by
  have hy : y ≠ 0 := fun e => hnd (by rw [e]; exact Int.dvd_zero _)
  obtain ⟨u, hu, ho⟩ := v2_int y hy
  refine ⟨_, u, Nat.not_le.mp fun hle => ?_, hu, ho⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  apply hnd
  rw [hu, hd]
  exact Int.dvd_trans (pow_div H d) (Int.dvd_mul_right _ _)

theorem impar_mas (H v : Nat) (hv : v < H) (u x : Int) (ho : u % 2 = 1) :
    ∃ u', 2 ^ v * u + 2 ^ H * x = 2 ^ v * u' ∧ u' % 2 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, H = v + (d + 1) := ⟨H - v - 1, by omega⟩
  refine ⟨u + 2 ^ (d + 1) * x, by rw [Int.mul_add, Int.pow_add]; ac_rfl, ?_⟩
  have := pow2_par d x
  omega

theorem W_mas (S : Int) (H : Nat) (y x : Int) (hnd : ¬ (2 : Int) ^ H ∣ y) :
    W S (y + 2 ^ H * x) = W S y + 2 ^ H * x := by
  obtain ⟨v, u, hv, hy, ho⟩ := factor H y hnd
  obtain ⟨u', h', ho'⟩ := impar_mas H v hv u x ho
  have e1 := v2_unico y u v hy ho
  have e2 := v2_unico (y + 2 ^ H * x) u' v (by rw [← h', hy]) ho'
  unfold W
  rw [e1, e2]
  omega

/-! ## 3. Paso 2 de R1: la diferencia a los i pasos es 2^H·2^i·3^(k−i)·x -/

theorem paso2 (S : Int) (H : Nat) (r : Int) (i : Nat) : ∀ (d : Nat) (x : Int),
    (∀ j, j < i → ¬ (2 : Int) ^ H ∣ ac S j r) →
    ac S i (r + 2 ^ H * 3 ^ (i + d) * x) = ac S i r + 2 ^ H * (2 ^ i * (3 ^ d * x)) := by
  induction i with
  | zero => intro d x _; simp only [ac, Nat.zero_add, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  | succ i ih =>
    intro d x hno
    have h := ih (d + 1) x (fun j hj => hno j (by omega))
    rw [show i + (d + 1) = i + 1 + d by omega] at h
    show F S (ac S i _) = F S (ac S i r) + _
    rw [h]
    unfold F
    rw [W_mas S H _ _ (hno i (by omega))]
    have e1 : (2 : Int) ^ H * (2 ^ i * (3 ^ (d + 1) * x)) = 3 * (2 ^ H * (2 ^ i * (3 ^ d * x))) := by
      rw [Int.pow_succ]; ac_rfl
    have e2 : (2 : Int) ^ H * (2 ^ (i + 1) * (3 ^ d * x)) = 2 * (2 ^ H * (2 ^ i * (3 ^ d * x))) := by
      rw [Int.pow_succ]; ac_rfl
    rw [e1, e2]
    unfold GAB4.h
    omega

/-- Valor examinado en el instante k: progresión de paso 2^H·2^k. -/
theorem valor_examinado (S : Int) (H k : Nat) (r x : Int) (hno : FueraHasta S H k r) :
    W S (ac S k (r + 2 ^ H * 3 ^ k * x)) = W S (ac S k r) + 2 ^ (H + k) * x := by
  have h := paso2 S H r k 0 x (fun j hj => hno j (by omega))
  rw [Nat.add_zero, Int.pow_zero, Int.one_mul] at h
  rw [h, W_mas S H _ _ (hno k (Nat.le_refl _)), Int.pow_add, Int.mul_assoc]

/-! ## 4. El paso 2^(H+k) es invertible módulo 3^H -/

theorem quita_dos (m n : Nat) : ∀ x : Int, (3 : Int) ^ m ∣ 2 ^ n * x → (3 : Int) ^ m ∣ x := by
  induction n with
  | zero => intro x h; rwa [Int.pow_zero, Int.one_mul] at h
  | succ n ih =>
    intro x h
    have e : (2 : Int) ^ (n + 1) * x = 2 ^ n * (2 * x) := by rw [Int.pow_succ]; ac_rfl
    rw [e] at h
    obtain ⟨z, hz⟩ := ih _ h
    have h3 := pow3_mod2 m
    have hz2 : z % 2 = 0 := by
      rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h0 | h1
      · exact h0
      · have : ((3 : Int) ^ m * z) % 2 = 1 := by rw [Int.mul_emod, h3, h1]; decide
        omega
    refine ⟨z / 2, ?_⟩
    have e2 : (3 : Int) ^ m * z = 2 * (3 ^ m * (z / 2)) := by
      have : z = 2 * (z / 2) := by omega
      calc (3 : Int) ^ m * z = 3 ^ m * (2 * (z / 2)) := by rw [← this]
        _ = _ := by ac_rfl
    omega

theorem mismo_resto (q b b' : Nat) (hb : b < q) (hb' : b' < q)
    (h : (q : Int) ∣ (b : Int) - b') : b = b' := by
  obtain ⟨z, hz⟩ := h
  rcases Int.lt_trichotomy z 0 with h0 | h0 | h0
  · have := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg q)
    omega
  · subst h0; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.natCast_nonneg q)
    omega

/-! ## 5. La clase se parte en 3^H subclases -/

/-- Cada elemento de la clase r módulo 2^H·3^k está en una y solo una subclase. -/
theorem particion (H k : Nat) (r x : Int) :
    ∃ b, b < 3 ^ H ∧ EnSub H k r b (r + 2 ^ H * 3 ^ k * x) ∧
      ∀ b', b' < 3 ^ H → EnSub H k r b' (r + 2 ^ H * 3 ^ k * x) → b' = b := by
  have h3 : (0 : Int) < 3 ^ H := Int.pow_pos (by decide)
  have hc : ((3 ^ H : Nat) : Int) = 3 ^ H := Int.natCast_pow 3 H
  have h1 := Int.emod_nonneg x (Int.ne_of_gt h3)
  have h2 := Int.emod_lt_of_pos x h3
  have ht : (((x % 3 ^ H).toNat : Nat) : Int) = x % 3 ^ H := Int.toNat_of_nonneg h1
  have hlt : (x % 3 ^ H).toNat < 3 ^ H := by omega
  refine ⟨(x % 3 ^ H).toNat, hlt, ⟨x / 3 ^ H, ?_⟩, ?_⟩
  · have e := Int.emod_add_mul_ediv x (3 ^ H)
    rw [ht, Int.pow_add]
    calc r + 2 ^ H * 3 ^ k * x = r + 2 ^ H * 3 ^ k * (x % 3 ^ H + 3 ^ H * (x / 3 ^ H)) := by rw [e]
      _ = _ := by rw [Int.mul_add, ← Int.add_assoc]; congr 1; ac_rfl
  · rintro b' hb' ⟨t, e⟩
    have hA : (0 : Int) < 2 ^ H * 3 ^ k :=
      Int.mul_pos (Int.pow_pos (by decide)) (Int.pow_pos (by decide))
    have e2 : (2 : Int) ^ H * 3 ^ k * x = 2 ^ H * 3 ^ k * (b' + 3 ^ H * t) := by
      have : (2 : Int) ^ H * 3 ^ (k + H) * t = 2 ^ H * 3 ^ k * (3 ^ H * t) := by
        rw [Int.pow_add]; ac_rfl
      rw [Int.mul_add, ← this]; omega
    have e3 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hA) e2
    apply mismo_resto (3 ^ H) _ _ hb' hlt
    rw [ht, hc]
    refine ⟨x / 3 ^ H - t, ?_⟩
    have e4 := Int.emod_add_mul_ediv x (3 ^ H)
    rw [Int.mul_sub]
    omega

/-! ## 6. Fila 46 -/

/-- **R1 §6, paso 3.** Con retorno en H, sea r una clase módulo 2^H·3^k fuera del objetivo
    en los instantes 0, ..., k. Existe b0 < 3^H tal que, para toda subclase b < 3^H y todo y
    de ella, el valor examinado en el instante k es múltiplo de 3^H si y solo si b = b0. -/
theorem exactamente_una (S : Int) (H : Nat) (_hR : RetornoEn S H) (k : Nat) (r : Int)
    (hno : FueraHasta S H k r) :
    ∃ b0, b0 < 3 ^ H ∧ ∀ b, b < 3 ^ H → ∀ y, EnSub H k r b y →
      ((3 : Int) ^ H ∣ W S (ac S k y) ↔ b = b0) := by
  obtain ⟨b0, hb0, hd⟩ := resto_nulo 3 (2 ^ (H + k)) (resto3 (H + k)) (W S (ac S k r)) H
  have hc : ((3 : Nat) : Int) = 3 := rfl
  rw [hc] at hd
  refine ⟨b0, hb0, ?_⟩
  rintro b hb y ⟨t, rfl⟩
  have e : r + 2 ^ H * 3 ^ k * (b : Int) + 2 ^ H * 3 ^ (k + H) * t
      = r + 2 ^ H * 3 ^ k * (b + 3 ^ H * t) := by
    rw [Int.mul_add, ← Int.add_assoc, Int.pow_add]; congr 1; ac_rfl
  rw [e, valor_examinado S H k r _ hno]
  have e2 : W S (ac S k r) + 2 ^ (H + k) * ((b : Int) + 3 ^ H * t)
      = (W S (ac S k r) + 2 ^ (H + k) * b0) + 2 ^ (H + k) * ((b : Int) - b0)
        + 3 ^ H * (2 ^ (H + k) * t) := by
    have : (2 : Int) ^ (H + k) * (3 ^ H * t) = 3 ^ H * (2 ^ (H + k) * t) := by ac_rfl
    rw [Int.mul_add, Int.mul_sub, this]; omega
  rw [e2]
  constructor
  · intro h
    have h1 := (Int.dvd_add_left (Int.dvd_mul_right _ _)).mp h
    have h2 := (Int.dvd_add_right hd).mp h1
    have h3 := quita_dos H (H + k) _ h2
    exact mismo_resto (3 ^ H) b b0 hb hb0 (by rw [Int.natCast_pow]; exact h3)
  · rintro rfl
    rw [Int.sub_self, Int.mul_zero, Int.add_zero]
    exact Int.dvd_add hd (Int.dvd_mul_right _ _)

/-! ## 7. Ese valor es un punto de la órbita real, en el mismo paso para toda la clase -/

theorem un_tramo (S : Int) (H : Nat) (hR : RetornoEn S H) (y : Int)
    (hnd : ¬ (2 : Int) ^ H ∣ y) :
    ∃ n, ∀ x : Int, fit S n (y + 2 ^ H * x) = W S (y + 2 ^ H * x) ∧
      fit S (1 + n) (y + 2 ^ H * x) = F S (y + 2 ^ H * x) := by
  obtain ⟨v, u, hv, hy, ho⟩ := factor H y hnd
  obtain ⟨n, hn⟩ := copia S H hR.2.2 v hv
  have key : ∀ x : Int, fit S (n + v) (y + 2 ^ H * x) = W S (y + 2 ^ H * x) ∧
      W S (y + 2 ^ H * x) % 2 = 1 := by
    intro x
    obtain ⟨u', h', ho'⟩ := impar_mas H v hv u x ho
    rw [← hy] at h'
    have e := v2_unico _ u' v h' ho'
    unfold W
    rw [e]
    constructor
    · rw [fit_add, h', bajada, hn u' ho']; omega
    · rw [h']
      cases v with
      | zero =>
        have e0 : c S 0 = 0 := by rw [c]
        rw [e0, Int.pow_zero, Int.one_mul]; omega
      | succ v =>
        have := c_impar S H hR.2.2 (v + 1) (by omega) hv
        have := pow2_par v u'
        omega
  refine ⟨n + v, fun x => ⟨(key x).1, ?_⟩⟩
  rw [fit_add, (key x).1]
  show f S (W S _) = h S (W S _)
  unfold f
  rw [if_neg (by have := (key x).2; omega)]
  rfl

theorem hasta_k (S : Int) (H : Nat) (hR : RetornoEn S H) (r : Int) (i : Nat) : ∀ d : Nat,
    (∀ j, j < i → ¬ (2 : Int) ^ H ∣ ac S j r) →
    ∃ n, ∀ x : Int, fit S n (r + 2 ^ H * 3 ^ (i + d) * x)
      = ac S i (r + 2 ^ H * 3 ^ (i + d) * x) := by
  induction i with
  | zero => intro d _; exact ⟨0, fun x => rfl⟩
  | succ i ih =>
    intro d hno
    obtain ⟨n, hn⟩ := ih (d + 1) (fun j hj => hno j (by omega))
    obtain ⟨m, hm⟩ := un_tramo S H hR _ (hno i (by omega))
    refine ⟨1 + m + n, fun x => ?_⟩
    have h1 := hn x
    have h2 := paso2 S H r i (d + 1) x (fun j hj => hno j (by omega))
    rw [show i + (d + 1) = i + 1 + d by omega] at h1 h2
    rw [fit_add, h1]
    show _ = F S (ac S i _)
    rw [h2]
    exact (hm _).2

/-- Hay un número n de pasos reales, el mismo para toda la clase r módulo 2^H·3^k, tras el
    que la órbita real está en el valor examinado. -/
theorem en_la_orbita (S : Int) (H : Nat) (hR : RetornoEn S H) (k : Nat) (r : Int)
    (hno : FueraHasta S H k r) :
    ∃ n, ∀ x : Int, fit S n (r + 2 ^ H * 3 ^ k * x) = W S (ac S k (r + 2 ^ H * 3 ^ k * x)) := by
  obtain ⟨n, hn⟩ := hasta_k S H hR r k 0 (fun j hj => hno j (by omega))
  obtain ⟨m, hm⟩ := un_tramo S H hR _ (hno k (Nat.le_refl _))
  refine ⟨m + n, fun x => ?_⟩
  have h1 := hn x
  have h2 := paso2 S H r k 0 x (fun j hj => hno j (by omega))
  rw [Nat.add_zero] at h1 h2
  rw [fit_add, h1, h2]
  exact (hm _).1

/-- **La fila 46 en la familia g_{a,b}.** Hay un paso real j y un b0 < 3^H, los mismos para
    toda la clase, tales que una semilla n de la subclase b está en un múltiplo de 3^H en el
    paso j si y solo si b = b0. No dice nada de si las demás escapan o no más tarde. -/
theorem exactamente_una_familia (a b H : Nat) (hR : RetornoEn (2 * a + 3 * b - 1) H) (k : Nat)
    (r : Int) (hno : FueraHasta (2 * a + 3 * b - 1) H k r) :
    ∃ j b0, b0 < 3 ^ H ∧ ∀ e, e < 3 ^ H → ∀ n : Nat, EnSub H k r e (Y a b n 0) →
      ((3 : Int) ^ H ∣ Y a b n j ↔ e = b0) := by
  obtain ⟨b0, hb0, h⟩ := exactamente_una _ H hR k r hno
  obtain ⟨j, hj⟩ := en_la_orbita _ H hR k r hno
  refine ⟨j, b0, hb0, fun e he n hn => ?_⟩
  have h1 := h e he _ hn
  obtain ⟨t, ht⟩ := hn
  have e1 : Y a b n 0 = r + 2 ^ H * 3 ^ k * (e + 3 ^ H * t) := by
    rw [ht, Int.mul_add, ← Int.add_assoc, Int.pow_add]; congr 1; ac_rfl
  have h2 := hj (e + 3 ^ H * t)
  rw [← e1] at h2
  have e2 : Y a b n j = fit (2 * a + 3 * b - 1) j (Y a b n 0) := by
    unfold Y
    exact (puente_iter a b n j).symm
  rw [e2, h2]
  exact h1

/-! ## 8. No vacuidad, y por qué importa el instante -/

theorem c_s16 : c 15 0 = 0 ∧ c 15 1 = 5 := by
  have h0 : c 15 0 = 0 := by rw [c]
  refine ⟨h0, ?_⟩
  simp [c, h, v2]

theorem W_s16 (y u : Int) (v : Nat) (e : y = 2 ^ v * u) (ho : u % 2 = 1) (hv : v < 2) :
    W 15 y = y + 5 * v := by
  unfold W
  rw [v2_unico y u v e ho]
  rcases (show v = 0 ∨ v = 1 by omega) with h | h <;> subst h
  · rw [c_s16.1]; rfl
  · rw [c_s16.2]; rfl

theorem W_2 : W 15 2 = 7 := W_s16 2 1 1 (by decide) (by decide) (by decide)

theorem ac_s16 : ac 15 1 3 = 7 ∧ ac 15 2 3 = 9 ∧ W 15 (ac 15 2 3) = 9 := by
  have h1 : ac 15 1 3 = 7 := by
    show h 15 (W 15 3) = 7
    rw [W_s16 3 3 0 (by decide) (by decide) (by decide)]; decide
  have h2 : ac 15 2 3 = 9 := by
    show h 15 (W 15 (ac 15 1 3)) = 9
    rw [h1, W_s16 7 7 0 (by decide) (by decide) (by decide)]; decide
  exact ⟨h1, h2, by rw [h2, W_s16 9 9 0 (by decide) (by decide) (by decide)]; decide⟩

theorem retorno_s16 : RetornoEn 15 2 ∧ Q 15 2 = 2 := by
  have h1 : p 15 1 = 5 := by simp [p, h, c]
  have h2 : p 15 2 = 8 := by simp [p, h, c_s16.2]
  refine ⟨⟨by decide, by rw [h2]; decide, fun i h3 h4 => ?_⟩, by unfold Q; rw [h2]; decide⟩
  obtain rfl : i = 1 := by omega
  rw [h1]; decide

/-- s = 16, H = 2, q = 9. Clase r = 3 módulo 4·3^2 = 36, instante k = 2. Las hipótesis se
    cumplen y, de los nueve representantes r + 36b, solo b = 0 da un múltiplo de 9. -/
theorem no_vacuo_subclase :
    RetornoEn 15 2 ∧ FueraHasta 15 2 2 3 ∧
    (List.range 9).map (fun b : Nat => W 15 (ac 15 2 (3 + 36 * b)))
      = [9, 25, 41, 57, 73, 89, 105, 121, 137] ∧
    (List.range 9).filter (fun b : Nat => W 15 (ac 15 2 (3 + 36 * b)) % 9 = 0) = [0] := by
  have hF : FueraHasta 15 2 2 3 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with h | h | h <;> subst h
    · decide
    · rw [ac_s16.1]; decide
    · rw [ac_s16.2.1]; decide
  have val : (fun b : Nat => W 15 (ac 15 2 (3 + 36 * b))) = fun b : Nat => 9 + 16 * (b : Int) := by
    funext b
    have := valor_examinado 15 2 2 3 b hF
    rw [ac_s16.2.2] at this
    exact this
  have val2 : ∀ b : Nat, W 15 (ac 15 2 (3 + 36 * b)) = 9 + 16 * (b : Int) := congrFun val
  refine ⟨retorno_s16.1, hF, ?_, ?_⟩
  · rw [val]; decide
  · simp only [val2]; decide

/-- **El instante importa.** s = 16, H = 2, clase r = 2 módulo 4, k = 0. En el valor
    examinado solo acierta b = 5. Pero toda la subclase b = 1 (y = 6 + 36t) pasa por un
    múltiplo de 9 un paso real antes de su valor examinado, que no lo es. Por eso
    «exactamente una» es falso si se cuentan todos los pasos reales del tramo. -/
theorem lectura_amplia_falsa :
    RetornoEn 15 2 ∧ FueraHasta 15 2 0 2 ∧
    (∀ y, EnSub 2 0 2 5 y → (3 : Int) ^ 2 ∣ W 15 (ac 15 0 y)) ∧
    (∀ y, EnSub 2 0 2 1 y → (3 : Int) ^ 2 ∣ fit 15 1 y ∧ fit 15 2 y = W 15 (ac 15 0 y) ∧
      ¬ (3 : Int) ^ 2 ∣ W 15 (ac 15 0 y)) := by
  have hF : FueraHasta 15 2 0 2 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    decide
  have val : ∀ x : Int, W 15 (ac 15 0 (2 + 2 ^ 2 * 3 ^ 0 * x)) = 7 + 4 * x := by
    intro x
    rw [valor_examinado 15 2 0 2 x hF, show W 15 (ac 15 0 2) = 7 from W_2]
    rfl
  refine ⟨retorno_s16.1, hF, ?_, ?_⟩
  · rintro y ⟨t, rfl⟩
    have e : (2 : Int) + 2 ^ 2 * 3 ^ 0 * (5 : Nat) + 2 ^ 2 * 3 ^ (0 + 2) * t
        = 2 + 2 ^ 2 * 3 ^ 0 * (5 + 9 * t) := by
      show (2 : Int) + 4 * 5 + 36 * t = 2 + 4 * (5 + 9 * t); omega
    rw [e, val]
    exact ⟨3 + 4 * t, by show 7 + 4 * (5 + 9 * t) = 9 * (3 + 4 * t); omega⟩
  · rintro y ⟨t, rfl⟩
    have e : (2 : Int) + 2 ^ 2 * 3 ^ 0 * (1 : Nat) + 2 ^ 2 * 3 ^ (0 + 2) * t
        = 2 + 2 ^ 2 * 3 ^ 0 * (1 + 9 * t) := by
      show (2 : Int) + 4 * 1 + 36 * t = 2 + 4 * (1 + 9 * t); omega
    rw [e, val]
    have e0 : (2 : Int) + 2 ^ 2 * 3 ^ 0 * (1 + 9 * t) = 6 + 36 * t := by
      show (2 : Int) + 4 * (1 + 9 * t) = _; omega
    rw [e0]
    have f1 : fit 15 1 (6 + 36 * t) = 9 + 54 * t := by
      show f 15 (6 + 36 * t) = _
      unfold f; rw [if_pos (by omega)]; omega
    refine ⟨⟨1 + 6 * t, by rw [f1]; show _ = 9 * (1 + 6 * t); omega⟩, ?_, ?_⟩
    · show f 15 (fit 15 1 (6 + 36 * t)) = _
      rw [f1]; unfold f; rw [if_neg (by omega)]; omega
    · rintro ⟨z, hz⟩
      have : 7 + 4 * (1 + 9 * t) = 9 * z := hz
      omega

end GABR7

namespace GABR8
open GAB4 GAB6 GAB8 GABR7

/-! ## 1. Clases que sobreviven a b bloques de la criba (R1 §6, paso 3) -/

/-- La clase de r sobrevive a b bloques: no toca el objetivo (múltiplos de 2^H) en los
    instantes acelerados 0, ..., H·b, y en cada instante H·j con j < b su valor examinado
    y + c_v no es múltiplo de 3^H. -/
def Sobrevive (S : Int) (H b : Nat) (r : Int) : Prop :=
  (∀ i, i ≤ H * b → ¬ (2 : Int) ^ H ∣ ac S i r) ∧
  (∀ j, j < b → ¬ (3 : Int) ^ H ∣ W S (ac S (H * j) r))

theorem sobrevive_mono (S : Int) (H b : Nat) (r : Int) (h : Sobrevive S H (b + 1) r) :
    Sobrevive S H b r := by
  refine ⟨fun i hi => h.1 i ?_, fun j hj => h.2 j (by omega)⟩
  have : H * b ≤ H * (b + 1) := Nat.mul_le_mul_left H (by omega)
  omega

/-- Sobrevivir es una propiedad de la clase módulo 2^H·3^(H·b). -/
theorem sobrevive_mover (S : Int) (H b : Nat) (r t : Int) (hs : Sobrevive S H b r) :
    Sobrevive S H b (r + 2 ^ H * 3 ^ (H * b) * t) := by
  constructor
  · intro i hi hdv
    obtain ⟨d, hd⟩ : ∃ d, H * b = i + d := ⟨H * b - i, by omega⟩
    rw [hd, paso2 S H r i d t (fun j hj => hs.1 j (by omega))] at hdv
    exact hs.1 i hi ((Int.dvd_add_left (Int.dvd_mul_right _ _)).mp hdv)
  · intro j hj hdv
    obtain ⟨e, he⟩ : ∃ e, b = j + 1 + e := ⟨b - j - 1, by omega⟩
    have hb : H * b = H * j + (H + H * e) := by
      rw [he, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
    have hk : H * j ≤ H * b := by omega
    rw [hb, paso2 S H r (H * j) (H + H * e) t (fun i hi => hs.1 i (by omega)),
      W_mas S H _ _ (hs.1 (H * j) hk)] at hdv
    have h3 : (3 : Int) ^ H ∣ 2 ^ H * (2 ^ (H * j) * (3 ^ (H + H * e) * t)) :=
      ⟨2 ^ H * (2 ^ (H * j) * (3 ^ (H * e) * t)), by rw [Int.pow_add]; ac_rfl⟩
    exact hs.2 j hj ((Int.dvd_add_left h3).mp hdv)

theorem clase_bien_definida (S : Int) (H b : Nat) (r t : Int) :
    Sobrevive S H b (r + 2 ^ H * 3 ^ (H * b) * t) ↔ Sobrevive S H b r := by
  constructor
  · intro h
    have := sobrevive_mover S H b _ (-t) h
    rwa [Int.mul_neg, Int.add_neg_cancel_right] at this
  · exact sobrevive_mover S H b r t

/-! ## 2. Recuento -/

theorem suma_mul (u : Nat → Nat) (a n : Nat) : a * suma u n = suma (fun k => a * u k) n := by
  induction n with
  | zero => rfl
  | succ n ih => show a * (suma u n + u n) = suma _ n + a * u n; rw [Nat.mul_add, ih]

theorem cast_clase (H b v t : Nat) :
    ((v + 2 ^ H * 3 ^ (H * b) * t : Nat) : Int) = (v : Int) + 2 ^ H * 3 ^ (H * b) * (t : Int) := by
  push_cast; rfl

open Classical in
/-- **Un bloque.** Las supervivientes a b + 1 bloques módulo 2^H·3^(H(b+1)) son a lo sumo
    (3^H − 1) veces las supervivientes a b bloques módulo 2^H·3^(Hb). -/
theorem paso_criba (S : Int) (H b : Nat) :
    cuenta (fun r => Sobrevive S H (b + 1) (r : Int)) (2 ^ H * 3 ^ (H * (b + 1)))
      ≤ (3 ^ H - 1) * cuenta (fun r => Sobrevive S H b (r : Int)) (2 ^ H * 3 ^ (H * b)) := by
  have e : 2 ^ H * 3 ^ (H * (b + 1)) = 2 ^ H * 3 ^ (H * b) * 3 ^ H := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
  rw [e, cuenta_restos]
  unfold cuenta
  rw [suma_mul]
  apply suma_le
  intro v _
  by_cases hp : Sobrevive S H b (v : Int)
  · simp only [hp, if_true, Nat.mul_one]
    obtain ⟨u0, hu0, hd⟩ := resto_nulo 3 (2 ^ (H + H * b)) (resto3 (H + H * b))
      (W S (ac S (H * b) v)) H
    have hq : 0 < 3 ^ H := Nat.pow_pos (by decide)
    have h := (suma_con_cero (fun t => if Sobrevive S H (b + 1) ((v + 2 ^ H * 3 ^ (H * b) * t : Nat) : Int) then 1 else 0) 1 (3 ^ H) (fun t _ => by dsimp only; split <;> omega)).2 ⟨u0, hu0, ?_⟩
    · rw [Nat.mul_one] at h
      exact Nat.le_sub_of_add_le h
    · rw [if_neg]
      intro hs
      apply hs.2 b (by omega)
      rw [cast_clase, valor_examinado S H (H * b) v u0 hp.1]
      exact hd
  · simp only [hp, if_false, Nat.mul_zero]
    have := cuenta_nula (fun t => Sobrevive S H (b + 1) ((v + 2 ^ H * 3 ^ (H * b) * t : Nat) : Int))
      (3 ^ H) (fun t hs => hp ((clase_bien_definida S H b v t).mp (by
        rw [← cast_clase]; exact sobrevive_mono S H b _ hs)))
    unfold cuenta at this
    exact Nat.le_of_eq this

/-- **Fila 47.** Tras b bloques de la criba sobreviven a lo sumo 2^H·(3^H − 1)^b clases
    módulo 2^H·3^(H·b) = M·q^b. -/
theorem criba_clases (S : Int) (H b : Nat) :
    cuenta (fun r => Sobrevive S H b (r : Int)) (2 ^ H * 3 ^ (H * b)) ≤ 2 ^ H * (3 ^ H - 1) ^ b := by
  induction b with
  | zero =>
    have := cuenta_le (fun r => Sobrevive S H 0 (r : Int)) (2 ^ H * 3 ^ (H * 0))
    simpa using this
  | succ b ih =>
    refine Nat.le_trans (paso_criba S H b) ?_
    calc (3 ^ H - 1) * cuenta (fun r => Sobrevive S H b (r : Int)) (2 ^ H * 3 ^ (H * b))
        ≤ (3 ^ H - 1) * (2 ^ H * (3 ^ H - 1) ^ b) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ H * (3 ^ H - 1) ^ (b + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- La misma cota, con el módulo escrito como en el manuscrito, M·q^b. -/
theorem criba_clases_Mq (S : Int) (H b : Nat) :
    cuenta (fun r => Sobrevive S H b (r : Int)) (2 ^ H * (3 ^ H) ^ b) ≤ 2 ^ H * (3 ^ H - 1) ^ b := by
  rw [← Nat.pow_mul]; exact criba_clases S H b

/-! ## 3. No vacuidad -/

/-- s = 16, H = 2: la clase 3 sobrevive al primer bloque (instantes 3, 7, 9 fuera del
    objetivo y valor examinado 3 no múltiplo de 9), pero se retira en el segundo bloque
    porque su valor examinado en el instante 2 es 9. -/
theorem no_vacuo_criba :
    RetornoEn 15 2 ∧ Sobrevive 15 2 1 3 ∧ ¬ Sobrevive 15 2 2 3 ∧
    cuenta (fun r => Sobrevive 15 2 2 (r : Int)) (2 ^ 2 * (3 ^ 2) ^ 2) ≤ 2 ^ 2 * (3 ^ 2 - 1) ^ 2 := by
  refine ⟨retorno_s16.1, ⟨fun i hi => ?_, fun j hj => ?_⟩, fun h => ?_, criba_clases_Mq 15 2 2⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with h | h | h <;> subst h
    · decide
    · rw [ac_s16.1]; decide
    · rw [ac_s16.2.1]; decide
  · obtain rfl : j = 0 := by omega
    rw [show 2 * 0 = 0 from rfl, show ac 15 0 3 = 3 from rfl,
      W_s16 3 3 0 (by decide) (by decide) (by decide)]
    decide
  · apply h.2 1 (by decide)
    rw [show 2 * 1 = 2 from rfl, ac_s16.2.2]
    decide

end GABR8
