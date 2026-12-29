/-
  GAB · Núcleo Lean N5 · 25 de diciembre de 2026
  Clasificación del escape en la familia
      g_ab(n) = ⌊3n/2⌋ + a si n es impar,   ⌊2n/3⌋ + b si n es par.

  Teorema `clasificacion`. Para (a, b) ≠ (0, 0), alguna órbita de g_ab tiende a
  infinito si y solo si s = 2a + 3b tiene retorno con Q > 0.
  Teorema `todo_ciclos`. En los demás casos, toda órbita acaba en un ciclo.

  Piezas: dicotomía ciclo/infinito, acotación de los c_i sin retorno, finitud
  de ciclos sin retorno, y el caso Q = 0 (s = 2 y 3).

  La primera parte (namespace GAB4) es una copia literal de GAB_N4.lean. Lo
  nuevo está en el namespace GAB5. Sin Mathlib. Lean 4.30.0-rc2.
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
