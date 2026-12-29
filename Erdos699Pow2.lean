/-
Erdos #699 (index i = 3, powers of 2 plus 1 and plus 2):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Context: Arshad Shaik (2026) / FC#12809 proved that any counterexample
(n, 3, j) with 3 < j <= n/2 to Erdos #699 at i = 3 (no prime p >= 3
dividing gcd(choose n 3, choose n j)) must have 2^e | n, n-1, or n-2
with 16*(n-1)^3 <= 27*(2^e)^4.

Here we unconditionally eliminate the entire k = 1 infinite families
  n = 2^e + 1   (all e >= 3)
  n = 2^e + 2   (all e >= 3)
using pure elementary divisibility (zero Kummer/Lucas, zero Mathlib):
  - p^m | n     and p ∤ C(n, j)  ==>  p^m | j
  - p   | n - 1 and p ∤ C(n, j)  ==>  p | j * (j - 1)
  - p   | n - 2 and p ∤ C(n, j)  ==>  p | j * (j - 1) * (j - 2)
-/

namespace Erdos699Pow2

/-! ### Section 1: Elementary binomial coefficients & divisibility -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_self_eq_one (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b -> choose a b = 0 := by
      intro a b h
      induction a generalizing b with
      | zero =>
        cases b with
        | zero => omega
        | succ _ => rfl
      | succ a iha =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [choose]
          rw [iha b (by omega), iha (b + 1) (by omega)]
    simp only [choose, ih, hgt n (n + 1) (by omega)]

/-- Absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : choose (n + 1) 1 = n + 1 := by
        have := ih 0
        simpa [choose] using this
      calc
        (0 + 1) * choose (n + 1 + 1) (0 + 1)
            = choose (n + 1) 0 + choose (n + 1) 1 := by simp [choose]
        _ = 1 + (n + 1) := by rw [choose_zero_right, h1]
        _ = (n + 1 + 1) * choose (n + 1) 0 := by rw [choose_zero_right]; omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      calc
        (k + 2) * choose (n + 2) (k + 2)
            = (k + 2) * choose (n + 1) (k + 1) + (k + 2) * choose (n + 1) (k + 2) := by
              rw [choose, Nat.mul_add]
        _ = ((k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1)) +
            (n + 1) * choose n (k + 1) := by
              rw [Nat.succ_mul (k + 1), h2]
        _ = ((n + 1) * choose n k + choose (n + 1) (k + 1)) +
            (n + 1) * choose n (k + 1) := by
              rw [h1]
        _ = (n + 1) * (choose n k + choose n (k + 1)) + choose (n + 1) (k + 1) := by
              rw [Nat.mul_add]
              omega
        _ = (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
              rw [choose]
        _ = (n + 2) * choose (n + 1) (k + 1) := by
              rw [Nat.succ_mul (n + 1)]

/-- Exact formula `6 * choose n 3 = n * (n - 1) * (n - 2)` for `n >= 2`. -/
theorem six_mul_choose_three (n : Nat) (hn : 2 <= n) :
    6 * choose n 3 = n * (n - 1) * (n - 2) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      have h1 : 3 * choose (n + 2) 3 = (n + 2) * choose (n + 1) 2 := succ_mul_choose (n + 1) 2
      have h2 : 2 * choose (n + 1) 2 = (n + 1) * choose n 1 := succ_mul_choose n 1
      have h3 : 1 * choose n 1 = n := by
        cases n with
        | zero => rfl
        | succ m =>
          have := succ_mul_choose m 0
          simpa [choose] using this
      simp only [Nat.one_mul] at h3
      have h2' : 2 * choose (n + 1) 2 = (n + 1) * n := by rw [h2, h3]
      calc
        6 * choose (n + 2) 3 = 2 * (3 * choose (n + 2) 3) := by omega
        _ = 2 * ((n + 2) * choose (n + 1) 2) := by rw [h1]
        _ = (n + 2) * (2 * choose (n + 1) 2) := Nat.mul_left_comm _ _ _
        _ = (n + 2) * ((n + 1) * n) := by rw [h2']
        _ = (n + 2) * (n + 1) * n := by rw [Nat.mul_assoc]

/-! ### Section 2: Minimal prime theory (zero Mathlib) -/

def IsPrime (p : Nat) : Prop :=
  2 <= p ∧ ∀ d, d ∣ p -> d = 1 ∨ d = p

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 3 := Nat.le_of_dvd (by decide : 0 < 3) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

theorem dvd_prime_or_coprime {p a : Nat} (hp : IsPrime p) :
    p ∣ a ∨ Nat.gcd p a = 1 := by
  have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 _ hd with h1 | h2
  · exact Or.inr h1
  · exact Or.inl (h2 ▸ Nat.gcd_dvd_right p a)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases dvd_prime_or_coprime hp (a := a) with ha | hcop
  · exact Or.inl ha
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop h)

theorem prime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Helper: if `p` is prime and `p ∣ 2`, then `p = 2`. -/
theorem eq_two_of_prime_dvd_two {p : Nat} (hp : IsPrime p) (h : p ∣ 2) : p = 2 := by
  have hle : p <= 2 := Nat.le_of_dvd (by decide : 0 < 2) h
  have hge : 2 <= p := hp.1
  omega

/-- Helper: if `p ∣ a` and `p ∣ b` with `a >= b`, then `p ∣ a - b`. -/
theorem dvd_sub_of_dvd {p a b : Nat} (ha : p ∣ a) (hb : p ∣ b) : p ∣ a - b :=
  Nat.dvd_sub ha hb

/-- Every `n >= 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 <= n -> ∃ p, IsPrime p ∧ p ∣ n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hprim : ∀ d, d ∣ n -> d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, hprim⟩, Nat.dvd_refl n⟩
    · have hex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hno
        apply hprim
        intro d hd
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exact absurd ⟨d, hd, h1, h2⟩ hno
      rcases hex with ⟨d, hd, hne1, hnen⟩
      have hd_ge2 : 2 <= d := by
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
        omega
      have hd_lt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hnen
      rcases ih d hd_lt hd_ge2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hd⟩

/-- Direct absorption lemma (no Kummer/Lucas!):
    if `k >= 1`, `gcd q (choose n k) = 1`, and `q ∣ n`, then `q ∣ k`. -/
theorem dvd_k_of_coprime_choose {n k q : Nat} (hn : 1 <= n) (hk : 1 <= k)
    (hq : q ∣ n) (hcop : Nat.gcd q (choose n k) = 1) :
    q ∣ k := by
  have h1 : k * choose n k = n * choose (n - 1) (k - 1) := by
    have hn' : n = (n - 1) + 1 := by omega
    have hk' : k = (k - 1) + 1 := by omega
    rw [hn', hk']
    exact succ_mul_choose (n - 1) (k - 1)
  have hd : q ∣ k * choose n k := by
    rw [h1]
    exact Nat.dvd_trans hq (Nat.dvd_mul_right n _)
  exact Nat.Coprime.dvd_of_dvd_mul_right hcop hd

/-- Second absorption lemma: if `p` is prime, `p ∣ n - 1`, `p ∤ choose n j`, `2 <= j`,
    then `p ∣ j` or `p ∣ j - 1`. -/
theorem dvd_j_or_pred_of_dvd_n_sub1 {n j p : Nat} (hp : IsPrime p)
    (hn : 2 <= n) (hj : 2 <= j)
    (hpn : p ∣ n - 1) (hnd : ¬ p ∣ choose n j) :
    p ∣ j ∨ p ∣ j - 1 := by
  have h1 : j * choose n j = n * choose (n - 1) (j - 1) := by
    rw [show n = (n - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
    exact succ_mul_choose (n - 1) (j - 1)
  have h2 : (j - 1) * choose (n - 1) (j - 1) = (n - 1) * choose (n - 2) (j - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, show j - 1 = (j - 2) + 1 by omega]
    exact succ_mul_choose (n - 2) (j - 2)
  have hcomb : j * (j - 1) * choose n j = n * (n - 1) * choose (n - 2) (j - 2) := by
    calc
      j * (j - 1) * choose n j
          = (j - 1) * (j * choose n j) := by ac_rfl
      _ = (j - 1) * (n * choose (n - 1) (j - 1)) := by rw [h1]
      _ = n * ((j - 1) * choose (n - 1) (j - 1)) := Nat.mul_left_comm _ _ _
      _ = n * ((n - 1) * choose (n - 2) (j - 2)) := by rw [h2]
      _ = n * (n - 1) * choose (n - 2) (j - 2) := (Nat.mul_assoc _ _ _).symm
  have hd : p ∣ j * (j - 1) * choose n j := by
    rw [hcomb]
    exact Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _))
  rcases prime_dvd_mul hp hd with hjj | hc
  · exact prime_dvd_mul hp hjj
  · exact absurd hc hnd

/-- Third absorption lemma: if `p` is prime, `p ∣ n - 2`, `p ∤ choose n j`, `3 <= j`,
    then `p ∣ j`, `p ∣ j - 1`, or `p ∣ j - 2`. -/
theorem dvd_j_012_of_dvd_n_sub2 {n j p : Nat} (hp : IsPrime p)
    (hn : 3 <= n) (hj : 3 <= j)
    (hpn : p ∣ n - 2) (hnd : ¬ p ∣ choose n j) :
    p ∣ j ∨ p ∣ j - 1 ∨ p ∣ j - 2 := by
  have h1 : j * choose n j = n * choose (n - 1) (j - 1) := by
    rw [show n = (n - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
    exact succ_mul_choose (n - 1) (j - 1)
  have h2 : (j - 1) * choose (n - 1) (j - 1) = (n - 1) * choose (n - 2) (j - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, show j - 1 = (j - 2) + 1 by omega]
    exact succ_mul_choose (n - 2) (j - 2)
  have h3 : (j - 2) * choose (n - 2) (j - 2) = (n - 2) * choose (n - 3) (j - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, show j - 2 = (j - 3) + 1 by omega]
    exact succ_mul_choose (n - 3) (j - 3)
  have hcomb : j * (j - 1) * (j - 2) * choose n j =
      n * (n - 1) * (n - 2) * choose (n - 3) (j - 3) := by
    calc
      j * (j - 1) * (j - 2) * choose n j
          = (j - 2) * ((j - 1) * (j * choose n j)) := by ac_rfl
      _ = (j - 2) * ((j - 1) * (n * choose (n - 1) (j - 1))) := by rw [h1]
      _ = (j - 2) * (n * ((j - 1) * choose (n - 1) (j - 1))) := by rw [Nat.mul_left_comm (j - 1)]
      _ = (j - 2) * (n * ((n - 1) * choose (n - 2) (j - 2))) := by rw [h2]
      _ = n * (n - 1) * ((j - 2) * choose (n - 2) (j - 2)) := by ac_rfl
      _ = n * (n - 1) * ((n - 2) * choose (n - 3) (j - 3)) := by rw [h3]
      _ = n * (n - 1) * (n - 2) * choose (n - 3) (j - 3) := by ac_rfl
  have hd : p ∣ j * (j - 1) * (j - 2) * choose n j := by
    rw [hcomb]
    exact Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_left (n - 2) (n * (n - 1))) (Nat.dvd_mul_right _ _))
  rcases prime_dvd_mul hp hd with hjjj | hc
  · rcases prime_dvd_mul hp hjjj with hjj | h2
    · rcases prime_dvd_mul hp hjj with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · exact absurd hc hnd

/-- Any prime `p >= 5` dividing `n * (n - 1) * (n - 2)` divides `choose n 3`. -/
theorem prime_ge5_dvd_choose3 {n p : Nat} (hp : IsPrime p) (hp5 : 5 <= p)
    (hn : 2 <= n) (hd : p ∣ n * (n - 1) * (n - 2)) : p ∣ choose n 3 := by
  have h6 : p ∣ 6 * choose n 3 := by rw [six_mul_choose_three n hn]; exact hd
  rcases prime_dvd_mul hp h6 with hdiv6 | hc
  · have := Nat.le_of_dvd (by decide : 0 < 6) hdiv6
    have h6eq : p = 5 ∨ p = 6 := by omega
    rcases h6eq with rfl | rfl
    · omega
    · rcases hp.2 2 (by decide) with h | h <;> omega
  · exact hc

/-- Helper: if `9 ∣ n` and `n >= 2`, then `3 ∣ choose n 3`. -/
theorem three_dvd_choose3_of_nine_dvd {n : Nat} (hn : 2 <= n) (h9 : 9 ∣ n) :
    3 ∣ choose n 3 := by
  rcases h9 with ⟨q, rfl⟩
  have h6 : 6 * choose (9 * q) 3 = 9 * q * (9 * q - 1) * (9 * q - 2) :=
    six_mul_choose_three (9 * q) hn
  have h3_mul : 3 * (2 * choose (9 * q) 3) = 3 * (3 * q * (9 * q - 1) * (9 * q - 2)) := by
    calc
      3 * (2 * choose (9 * q) 3) = 6 * choose (9 * q) 3 := by omega
      _ = 9 * q * (9 * q - 1) * (9 * q - 2) := h6
      _ = 3 * (3 * q * (9 * q - 1) * (9 * q - 2)) := by
          rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
  have h2c : 2 * choose (9 * q) 3 = 3 * (q * (9 * q - 1) * (9 * q - 2)) := by
    have := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3_mul
    rw [this]; ac_rfl
  have hd : 3 ∣ 2 * choose (9 * q) 3 := ⟨q * (9 * q - 1) * (9 * q - 2), h2c⟩
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.gcd 3 2 = 1) hd

/-- Key helper: if `9 ∣ n` or `¬ (3 ∣ n)`, and `n` is odd, and NO odd prime `p >= 3`
    divides both `choose n 3` and `choose n j`, then `n ∣ j`. -/
theorem n_dvd_j_of_no_odd_gcd {n j : Nat} (hn : 2 <= n) (hj : 1 <= j)
    (hodd : n % 2 = 1) (h3cond : ¬ 3 ∣ n ∨ 9 ∣ n)
    (hno : ∀ p, IsPrime p -> 3 <= p -> ¬ (p ∣ choose n 3 ∧ p ∣ choose n j)) :
    n ∣ j := by
  have hcop : Nat.gcd n (choose n j) = 1 := by
    by_cases h1 : Nat.gcd n (choose n j) = 1
    · exact h1
    · have hge2 : 2 <= Nat.gcd n (choose n j) := by
        have hpos : 0 < Nat.gcd n (choose n j) := Nat.gcd_pos_of_pos_left (choose n j) (by omega)
        have : Nat.gcd n (choose n j) ≠ 1 := h1
        omega
      rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
      have hpn : p ∣ n := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpj : p ∣ choose n j := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp3 : 3 <= p := by
        by_cases h2 : p = 2
        · subst h2; rcases hpn with ⟨t, ht⟩; omega
        · have := hp.1; omega
      have hpc3 : p ∣ choose n 3 := by
        by_cases hp5 : 5 <= p
        · exact prime_ge5_dvd_choose3 hp hp5 hn
            (Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        · have hp_eq3 : p = 3 := by
            have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
            omega
          subst hp_eq3
          rcases h3cond with hnot3 | h9
          · exact absurd hpn hnot3
          · exact three_dvd_choose3_of_nine_dvd hn h9
      exact absurd ⟨hpc3, hpj⟩ (hno p hp hp3)
  exact dvd_k_of_coprime_choose (by omega) hj (Nat.dvd_refl n) hcop

/-- Similarly, if `n = 2 * m` with `m` odd, and `¬ 3 ∣ m ∨ 9 ∣ m`, and no odd prime
    divides `gcd(choose n 3, choose n j)`, then `m ∣ j`. -/
theorem half_dvd_j_of_no_odd_gcd {n j : Nat} (hn : 2 <= n) (hj : 1 <= j)
    (heven : n % 2 = 0) (hm_odd : (n / 2) % 2 = 1)
    (h3cond : ¬ 3 ∣ (n / 2) ∨ 9 ∣ (n / 2))
    (hno : ∀ p, IsPrime p -> 3 <= p -> ¬ (p ∣ choose n 3 ∧ p ∣ choose n j)) :
    (n / 2) ∣ j := by
  let m := n / 2
  have hm_dvd : m ∣ n := by
    have : n = 2 * m := by omega
    rw [this]; exact Nat.dvd_mul_left m 2
  have hcop : Nat.gcd m (choose n j) = 1 := by
    by_cases h1 : Nat.gcd m (choose n j) = 1
    · exact h1
    · have hge2 : 2 <= Nat.gcd m (choose n j) := by
        have hpos : 0 < Nat.gcd m (choose n j) := Nat.gcd_pos_of_pos_left (choose n j) (by omega)
        have : Nat.gcd m (choose n j) ≠ 1 := h1
        omega
      rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
      have hpm : p ∣ m := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpn : p ∣ n := Nat.dvd_trans hpm hm_dvd
      have hpj : p ∣ choose n j := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hp3 : 3 <= p := by
        by_cases h2 : p = 2
        · subst h2; rcases hpm with ⟨t, ht⟩; omega
        · have := hp.1; omega
      have hpc3 : p ∣ choose n 3 := by
        by_cases hp5 : 5 <= p
        · exact prime_ge5_dvd_choose3 hp hp5 hn
            (Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        · have hp_eq3 : p = 3 := by
            have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
            omega
          subst hp_eq3
          rcases h3cond with hnot3 | h9
          · exact absurd hpm hnot3
          · exact three_dvd_choose3_of_nine_dvd hn (Nat.dvd_trans h9 hm_dvd)
      exact absurd ⟨hpc3, hpj⟩ (hno p hp hp3)
  exact dvd_k_of_coprime_choose (by omega) hj hm_dvd hcop

/-- Helper: if `t ∣ 2^e` and `t >= 4`, then `4 ∣ t`. -/
theorem four_dvd_of_dvd_pow2 {e t : Nat} (ht : t ∣ 2 ^ e) (hge4 : 4 <= t) : 4 ∣ t := by
  by_cases h4 : 4 ∣ t
  · exact h4
  · have hodd_or2 : t % 2 = 1 ∨ (t % 2 = 0 ∧ (t / 2) % 2 = 1) := by omega
    rcases hodd_or2 with hodd | ⟨_, h2odd⟩
    · rcases exists_prime_dvd t (by omega) with ⟨p, hp, hpt⟩
      have hp2 : p = 2 := eq_two_of_prime_dvd_two hp (prime_dvd_pow hp (Nat.dvd_trans hpt ht))
      subst hp2; rcases hpt with ⟨u, hu⟩; omega
    · rcases exists_prime_dvd (t / 2) (by omega) with ⟨p, hp, hpt⟩
      have hpd : p ∣ 2 ^ e := Nat.dvd_trans hpt (Nat.dvd_trans ⟨2, by omega⟩ ht)
      have hp2 : p = 2 := eq_two_of_prime_dvd_two hp (prime_dvd_pow hp hpd)
      subst hp2; rcases hpt with ⟨u, hu⟩; omega

/-- Helper: `(x - 1) * (x + 1) = x * x - 1` for `x >= 1`. -/
theorem sq_sub_one_eq (x : Nat) (hx : 1 <= x) : (x - 1) * (x + 1) = x * x - 1 := by
  have hx2 : x <= x * x := by
    calc
      x = x * 1 := (Nat.mul_one x).symm
      _ <= x * x := Nat.mul_le_mul_left x hx
  calc
    (x - 1) * (x + 1)
        = (x - 1) * x + (x - 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = (x * x - x) + (x - 1) := by rw [Nat.sub_mul, Nat.one_mul]
    _ = x * x - 1 := by omega

/-- Helper: `2^e + 1` is never a pure power of `5` for `e >= 3`. -/
theorem pow2_add1_not_pow5 {e a : Nat} (he : 3 <= e) (h : 2 ^ e + 1 = 5 ^ a) : False := by
  have hmod8 : 2 ^ e % 8 = 0 := by
    have : 2 ^ e = 2 ^ 3 * 2 ^ (e - 3) := by
      rw [<- Nat.pow_add]; congr 1; omega
    omega
  have ha_even : a % 2 = 0 := by
    have hp : ∀ k : Nat, 5 ^ k % 8 = if k % 2 = 0 then 1 else 5 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · have hk' : (k + 1) % 2 ≠ 0 := by omega
          simp [hk, hk']
        · have hk' : (k + 1) % 2 = 0 := by omega
          simp [hk, hk']
    have := hp a
    rw [<- h] at this
    by_cases ha : a % 2 = 0
    · exact ha
    · simp [ha] at this; omega
  have hb : a = 2 * (a / 2) := by omega
  let b := a / 2
  rw [hb] at h
  have hsq : 5 ^ (2 * b) = 5 ^ b * 5 ^ b := by
    rw [<- Nat.pow_add]; congr 1; omega
  rw [hsq] at h
  have hdiff : (5 ^ b - 1) * (5 ^ b + 1) = 2 ^ e := by
    rw [sq_sub_one_eq (5 ^ b) (Nat.pow_pos (by decide : 0 < 5))]
    omega
  have hb_ge1 : 1 <= b := by
    by_cases h0 : b = 0
    · rw [h0] at h; simp at h
    · omega
  have h5b_ge5 : 5 <= 5 ^ b := by
    have : 5 ^ 1 <= 5 ^ b := Nat.pow_le_pow_right (by decide : 0 < 5) hb_ge1
    simpa using this
  have h4x : 4 ∣ (5 ^ b - 1) := four_dvd_of_dvd_pow2 ⟨5 ^ b + 1, hdiff.symm⟩ (by omega)
  have h4y : 4 ∣ (5 ^ b + 1) :=
    four_dvd_of_dvd_pow2 ⟨5 ^ b - 1, by rw [Nat.mul_comm]; exact hdiff.symm⟩ (by omega)
  omega

/-- Helper: `2^e + 1` is never a pure power of `3` for `e >= 4`. -/
theorem pow2_add1_not_pow3 {e a : Nat} (he : 4 <= e) (h : 2 ^ e + 1 = 3 ^ a) : False := by
  have hmod8 : 2 ^ e % 8 = 0 := by
    have : 2 ^ e = 2 ^ 3 * 2 ^ (e - 3) := by
      rw [<- Nat.pow_add]; congr 1; omega
    omega
  have ha_even : a % 2 = 0 := by
    have hp : ∀ k : Nat, 3 ^ k % 8 = if k % 2 = 0 then 1 else 3 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · have hk' : (k + 1) % 2 ≠ 0 := by omega
          simp [hk, hk']
        · have hk' : (k + 1) % 2 = 0 := by omega
          simp [hk, hk']
    have := hp a
    rw [<- h] at this
    by_cases ha : a % 2 = 0
    · exact ha
    · simp [ha] at this; omega
  have hb : a = 2 * (a / 2) := by omega
  let b := a / 2
  rw [hb] at h
  have hsq : 3 ^ (2 * b) = 3 ^ b * 3 ^ b := by
    rw [<- Nat.pow_add]; congr 1; omega
  rw [hsq] at h
  have hdiff : (3 ^ b - 1) * (3 ^ b + 1) = 2 ^ e := by
    rw [sq_sub_one_eq (3 ^ b) (Nat.pow_pos (by decide : 0 < 3))]
    omega
  have hb_ge2 : 2 <= b := by
    by_cases h0 : b = 0
    · rw [h0] at h; simp at h
    · by_cases h1 : b = 1
      · rw [h1] at h; simp at h
        have h16 : 2 ^ 4 <= 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
        omega
      · omega
  have h3b_ge9 : 9 <= 3 ^ b := by
    have : 3 ^ 2 <= 3 ^ b := Nat.pow_le_pow_right (by decide : 0 < 3) hb_ge2
    simpa using this
  have h4x : 4 ∣ (3 ^ b - 1) := four_dvd_of_dvd_pow2 ⟨3 ^ b + 1, hdiff.symm⟩ (by omega)
  have h4y : 4 ∣ (3 ^ b + 1) :=
    four_dvd_of_dvd_pow2 ⟨3 ^ b - 1, by rw [Nat.mul_comm]; exact hdiff.symm⟩ (by omega)
  omega

/-- Helper: if `p ∣ a` and `a = k * j - c` (i.e. `a + c = k * j`) and `p ∣ j`, then `p ∣ c`. -/
theorem dvd_const_of_mul_eq_add {p k j a c : Nat}
    (ha : p ∣ a) (hj : p ∣ j) (heq : k * j = a + c) : p ∣ c := by
  have hkj : p ∣ k * j := Nat.dvd_trans hj (Nat.dvd_mul_left j k)
  rw [heq] at hkj
  have := Nat.dvd_sub hkj ha
  simpa [Nat.add_sub_cancel_left] using this

/-- Helper: if `p ∣ a`, `p ∣ j - 1` (`1 <= j`), and `k * j = a + c` with `c <= k`, then `p ∣ k - c`. -/
theorem dvd_const_of_pred_eq_add {p k j a c : Nat}
    (hj1 : 1 <= j) (hck : c <= k)
    (ha : p ∣ a) (hj : p ∣ j - 1) (heq : k * j = a + c) : p ∣ k - c := by
  have hkjm : k * j = k * (j - 1) + k := by
    calc
      k * j = k * ((j - 1) + 1) := by rw [Nat.sub_add_cancel hj1]
      _ = k * (j - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
  have hsum : a + c = k * (j - 1) + k := by omega
  have hsub : k * (j - 1) + (k - c) = a := by omega
  have h1 : p ∣ k * (j - 1) := Nat.dvd_trans hj (Nat.dvd_mul_left (j - 1) k)
  have h2 : p ∣ k * (j - 1) + (k - c) := by rw [hsub]; exact ha
  have := Nat.dvd_sub h2 h1
  simpa [Nat.add_sub_cancel_left] using this

/-- Helper: if `p ∣ a`, `p ∣ j - 2` (`2 <= j`), and `k * j = a + c` with `c <= 2 * k`, then `p ∣ 2 * k - c`. -/
theorem dvd_const_of_sub2_eq_add {p k j a c : Nat}
    (hj2 : 2 <= j) (hck : c <= 2 * k)
    (ha : p ∣ a) (hj : p ∣ j - 2) (heq : k * j = a + c) : p ∣ 2 * k - c := by
  have hkjm : k * j = k * (j - 2) + 2 * k := by
    calc
      k * j = k * ((j - 2) + 2) := by rw [Nat.sub_add_cancel hj2]
      _ = k * (j - 2) + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
  have hsub : k * (j - 2) + (2 * k - c) = a := by omega
  have h1 : p ∣ k * (j - 2) := Nat.dvd_trans hj (Nat.dvd_mul_left (j - 2) k)
  have h2 : p ∣ k * (j - 2) + (2 * k - c) := by rw [hsub]; exact ha
  have := Nat.dvd_sub h2 h1
  simpa [Nat.add_sub_cancel_left] using this

/-- Helper: if `a * b <= a * c` with `1 <= a`, then `b <= c`. -/
theorem le_of_mul_le_mul_left' {a b c : Nat} (ha : 1 <= a) (h : a * b <= a * c) : b <= c :=
  Nat.le_of_mul_le_mul_left h (by omega)

/-! ### Section 3: Main Theorems (Erdos #699, `i = 3`, `n = 2^e + 1` and `n = 2^e + 2`) -/

/-- **Theorem 1 (Erdos #699, `i = 3`, `n = 2^e + 1`):**
    For ALL `e >= 3` and ALL `4 <= j <= (2^e + 1) / 2`, there exists a prime `p >= 3`
    dividing both `choose (2^e + 1) 3` and `choose (2^e + 1) j`. -/
theorem erdos699_three_pow2_add1 {e j : Nat} (he : 3 <= e)
    (hj_lo : 4 <= j) (hj_hi : j <= (2 ^ e + 1) / 2) :
    ∃ p, IsPrime p ∧ 3 <= p ∧ p ∣ choose (2 ^ e + 1) 3 ∧ p ∣ choose (2 ^ e + 1) j := by
  let n := 2 ^ e + 1
  have h2e_ge8 : 8 <= 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hn_ge9 : 9 <= n := by omega
  have hodd : n % 2 = 1 := by
    have : 2 ^ e = 2 * 2 ^ (e - 1) := by
      have : e = 1 + (e - 1) := by omega
      conv => lhs; rw [this, Nat.pow_add]; simp
    omega
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ p, IsPrime p -> 3 <= p -> ¬ (p ∣ choose n 3 ∧ p ∣ choose n j) :=
    fun p hp hp3 h => hno ⟨p, hp, hp3, h.1, h.2⟩
  by_cases h3cond : ¬ 3 ∣ n ∨ 9 ∣ n
  · have hdvd : n ∣ j := n_dvd_j_of_no_odd_gcd (by omega) (by omega) hodd h3cond hno'
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · -- Case `3 ∣ n` and `¬ 9 ∣ n`, i.e., `3 || n`!
    have h3n : 3 ∣ n := Classical.byContradiction (fun h => h3cond (Or.inl h))
    have hnot9 : ¬ 9 ∣ n := fun h => h3cond (Or.inr h)
    let m := n / 3
    have hm_eq : n = 3 * m := by rcases h3n with ⟨q, hq⟩; omega
    have hm_pos : 1 <= m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have hm_not3 : ¬ 3 ∣ m := by rintro ⟨q, hq⟩; apply hnot9; exact ⟨q, by omega⟩
    have hm_cop : Nat.gcd m (choose n j) = 1 := by
      by_cases h1 : Nat.gcd m (choose n j) = 1
      · exact h1
      · have hge2 : 2 <= Nat.gcd m (choose n j) := by
          have := Nat.gcd_pos_of_pos_left (choose n j) (by omega : 0 < m)
          have : Nat.gcd m (choose n j) ≠ 1 := h1
          omega
        rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
        have hpm := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hpj := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
        have hpn : p ∣ n := Nat.dvd_trans hpm ⟨3, by omega⟩
        have hp2 : p ≠ 2 := by rintro rfl; rcases hpm with ⟨u, hu⟩; omega
        have hp3 : p ≠ 3 := by rintro rfl; exact hm_not3 hpm
        have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
        have hp5 : 5 <= p := by have := hp.1; omega
        have hpc3 := prime_ge5_dvd_choose3 hp hp5 (by omega)
          (Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        exact absurd ⟨hpc3, hpj⟩ (hno' p hp (by omega))
    have hm_dvd_j : m ∣ j :=
      dvd_k_of_coprime_choose (by omega) (by omega) ⟨3, by omega⟩ hm_cop
    have hj_eq : j = m := by
      rcases hm_dvd_j with ⟨c, hc⟩
      have hc_pos : 1 <= c := by
        by_cases h0 : c = 0
        · rw [h0] at hc; simp at hc; omega
        · omega
      have h2c_le3 : 2 * c <= 3 := le_of_mul_le_mul_left' hm_pos (by
        calc
          m * (2 * c) = 2 * (m * c) := by ac_rfl
          _ = 2 * j := by rw [hc]
          _ <= 3 * m := by omega
          _ = m * 3 := Nat.mul_comm 3 m)
      have hc_le1 : c <= 1 := by omega
      have : c = 1 := by omega
      rw [this] at hc; omega
    -- Pick any prime p dividing n - 2 = 2^e - 1 (must be >= 5 since odd and coprime to 3!).
    have hn2_ge7 : 7 <= n - 2 := by omega
    have hn2_odd : (n - 2) % 2 = 1 := by omega
    have hn2_not3 : ¬ 3 ∣ (n - 2) := by rintro ⟨q, hq⟩; omega
    rcases exists_prime_dvd (n - 2) (by omega) with ⟨p, hp, hpn2⟩
    have hp2 : p ≠ 2 := by rintro rfl; rcases hpn2 with ⟨u, hu⟩; omega
    have hp3 : p ≠ 3 := by rintro rfl; exact hn2_not3 hpn2
    have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
    have hp5 : 5 <= p := by have := hp.1; omega
    have hpc3 := prime_ge5_dvd_choose3 hp hp5 (by omega)
      (Nat.dvd_trans hpn2 (Nat.dvd_mul_left (n - 2) (n * (n - 1))))
    have hpnd : ¬ p ∣ choose n j := fun hc => hno' p hp (by omega) ⟨hpc3, hc⟩
    have h012 := dvd_j_012_of_dvd_n_sub2 hp (by omega) (by omega) hpn2 hpnd
    -- Since 3*j = n = (n - 2) + 2, combining with j mod p in {0, 1, 2} forces p | 2, 1, or 4!
    have h3j_eq : 3 * j = (n - 2) + 2 := by omega
    rcases h012 with h0 | h1 | h2
    · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_mul_eq_add hpn2 h0 h3j_eq); omega
    · have := Nat.le_of_dvd (by decide : 0 < 1)
        (dvd_const_of_pred_eq_add (by omega) (by decide) hpn2 h1 h3j_eq); omega
    · have := Nat.le_of_dvd (by decide : 0 < 4)
        (dvd_const_of_sub2_eq_add (by omega) (by decide) hpn2 h2 h3j_eq); omega

/-- **Theorem 2 (Erdos #699, `i = 3`, `n = 2^e + 2`):**
    For ALL `e >= 3` and ALL `4 <= j <= (2^e + 2) / 2`, there exists a prime `p >= 3`
    dividing both `choose (2^e + 2) 3` and `choose (2^e + 2) j`. -/
theorem erdos699_three_pow2_add2 {e j : Nat} (he : 3 <= e)
    (hj_lo : 4 <= j) (hj_hi : j <= (2 ^ e + 2) / 2) :
    ∃ p, IsPrime p ∧ 3 <= p ∧ p ∣ choose (2 ^ e + 2) 3 ∧ p ∣ choose (2 ^ e + 2) j := by
  -- Handle the single small case e = 3 (n = 10, j in {4, 5}) explicitly!
  by_cases he3 : e = 3
  · subst he3
    have hj45 : j = 4 ∨ j = 5 := by omega
    rcases hj45 with rfl | rfl
    · exact ⟨3, isPrime_three, by decide, by decide, by decide⟩
    · exact ⟨3, isPrime_three, by decide, by decide, by decide⟩
  have he4 : 4 <= e := by omega
  let n := 2 ^ e + 2
  have h2e_ge16 : 16 <= 2 ^ e := Nat.pow_le_pow_right (by decide : 0 < 2) he4
  have hn_ge18 : 18 <= n := by omega
  have heven : n % 2 = 0 := by
    have : 2 ^ e = 2 * 2 ^ (e - 1) := by
      have : e = 1 + (e - 1) := by omega
      conv => lhs; rw [this, Nat.pow_add]; simp
    omega
  have hm_odd : (n / 2) % 2 = 1 := by
    have : 2 ^ e = 4 * 2 ^ (e - 2) := by
      have : e = 2 + (e - 2) := by omega
      conv => lhs; rw [this, Nat.pow_add]; simp
    omega
  have hn1_odd : (n - 1) % 2 = 1 := by omega
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ p, IsPrime p -> 3 <= p -> ¬ (p ∣ choose n 3 ∧ p ∣ choose n j) :=
    fun p hp hp3 h => hno ⟨p, hp, hp3, h.1, h.2⟩
  by_cases h3cond : ¬ 3 ∣ (n / 2) ∨ 9 ∣ (n / 2)
  · have hdvd : (n / 2) ∣ j := half_dvd_j_of_no_odd_gcd (by omega) (by omega) heven hm_odd h3cond hno'
    have hj_eq : j = n / 2 := by
      rcases hdvd with ⟨c, hc⟩
      have hm_pos : 1 <= n / 2 := by omega
      have hc_pos : 1 <= c := by
        by_cases h0 : c = 0
        · rw [h0] at hc; simp at hc; omega
        · omega
      have hc_le1 : c <= 1 := le_of_mul_le_mul_left' hm_pos (by omega)
      have : c = 1 := by omega
      rw [this] at hc; omega
    -- Pick any prime p >= 5 dividing n - 1 = 2^e + 1 (exists since e >= 4 => not a pure power of 3).
    have h5p : ∃ p, IsPrime p ∧ 5 <= p ∧ p ∣ (n - 1) := by
      have hstrip3 : ∀ (k y : Nat), y <= k -> 1 <= y -> ∃ a z, y = 3 ^ a * z ∧ ¬ 3 ∣ z := by
        intro k; induction k with
        | zero => intro y _ hy; omega
        | succ k ih =>
          intro y hle hy
          by_cases h3 : 3 ∣ y
          · rcases h3 with ⟨t, rfl⟩
            rcases ih t (by omega) (by omega) with ⟨a, z, htz, hnd⟩
            exact ⟨a + 1, z, by rw [htz, Nat.pow_succ]; ac_rfl, hnd⟩
          · exact ⟨0, y, by simp, h3⟩
      rcases hstrip3 (n - 1) (n - 1) (Nat.le_refl _) (by omega) with ⟨a, z, heq, hz3⟩
      have hz_ge2 : 2 <= z := by
        by_cases h1 : z = 1
        · rw [h1] at heq; simp at heq
          exact False.elim (pow2_add1_not_pow3 he4 (a := a) (by omega))
        · by_cases h0 : z = 0
          · rw [h0] at heq; simp at heq; omega
          · omega
      rcases exists_prime_dvd z hz_ge2 with ⟨p, hp, hpz⟩
      have hpn1 : p ∣ (n - 1) := Nat.dvd_trans hpz (heq ▸ Nat.dvd_mul_left z (3 ^ a))
      have hp2 : p ≠ 2 := by rintro rfl; rcases hpn1 with ⟨u, hu⟩; omega
      have hp3 : p ≠ 3 := by rintro rfl; exact hz3 hpz
      have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
      exact ⟨p, hp, by have := hp.1; omega, hpn1⟩
    rcases h5p with ⟨p, hp, hp5, hpn1⟩
    have hpc3 := prime_ge5_dvd_choose3 hp hp5 (by omega)
      (Nat.dvd_trans hpn1 (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
    have hpnd : ¬ p ∣ choose n j := fun hc => hno' p hp (by omega) ⟨hpc3, hc⟩
    have h01 := dvd_j_or_pred_of_dvd_n_sub1 hp (by omega) (by omega) hpn1 hpnd
    -- 2 * j = n = (n - 1) + 1, so j mod p in {0, 1} forces p | 1!
    have h2j_eq : 2 * j = (n - 1) + 1 := by omega
    rcases h01 with h0 | h1
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_mul_eq_add hpn1 h0 h2j_eq); omega
    · have := Nat.le_of_dvd (by decide : 0 < 1)
        (dvd_const_of_pred_eq_add (by omega) (by decide) hpn1 h1 h2j_eq); omega
  · -- Case `3 || (n / 2)` (hence `3 || n`, and `3 ∤ (n - 1)`!).
    have h3m : 3 ∣ (n / 2) := Classical.byContradiction (fun h => h3cond (Or.inl h))
    have hnot9m : ¬ 9 ∣ (n / 2) := fun h => h3cond (Or.inr h)
    let m := n / 2
    let q := m / 3
    have hm_eq : m = 3 * q := by rcases h3m with ⟨t, ht⟩; omega
    have hq_pos : 1 <= q := by omega
    have hq_odd : q % 2 = 1 := by omega
    have hq_not3 : ¬ 3 ∣ q := by rintro ⟨t, ht⟩; apply hnot9m; exact ⟨t, by omega⟩
    have hq_dvd_n : q ∣ n := ⟨6, by omega⟩
    have hq_cop : Nat.gcd q (choose n j) = 1 := by
      by_cases h1 : Nat.gcd q (choose n j) = 1
      · exact h1
      · have hge2 : 2 <= Nat.gcd q (choose n j) := by
          have := Nat.gcd_pos_of_pos_left (choose n j) (by omega : 0 < q)
          have : Nat.gcd q (choose n j) ≠ 1 := h1
          omega
        rcases exists_prime_dvd _ hge2 with ⟨p, hp, hpg⟩
        have hpq := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
        have hpj := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
        have hpn := Nat.dvd_trans hpq hq_dvd_n
        have hp2 : p ≠ 2 := by rintro rfl; rcases hpq with ⟨u, hu⟩; omega
        have hp3 : p ≠ 3 := by rintro rfl; exact hq_not3 hpq
        have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
        have hp5 : 5 <= p := by have := hp.1; omega
        have hpc3 := prime_ge5_dvd_choose3 hp hp5 (by omega)
          (Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        exact absurd ⟨hpc3, hpj⟩ (hno' p hp (by omega))
    have hq_dvd_j : q ∣ j := dvd_k_of_coprime_choose (by omega) (by omega) hq_dvd_n hq_cop
    have hj_cases : j = q ∨ j = 2 * q ∨ j = 3 * q := by
      rcases hq_dvd_j with ⟨c, hc⟩
      have hc_pos : 1 <= c := by
        by_cases h0 : c = 0
        · rw [h0] at hc; simp at hc; omega
        · omega
      have hc_le3 : c <= 3 := le_of_mul_le_mul_left' hq_pos (by omega)
      have : c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    -- Since `3 ∣ n`, we have `¬ 3 ∣ (n - 1)`. Also `n - 1 = 2^e + 1` is not a power of 5 (`e >= 4`).
    -- Thus `n - 1` has a prime divisor `p >= 7`!
    have hn1_not3 : ¬ 3 ∣ (n - 1) := by rintro ⟨t, ht⟩; omega
    have h7p : ∃ p, IsPrime p ∧ 7 <= p ∧ p ∣ (n - 1) := by
      have hstrip5 : ∀ (k y : Nat), y <= k -> 1 <= y -> ∃ a z, y = 5 ^ a * z ∧ ¬ 5 ∣ z := by
        intro k; induction k with
        | zero => intro y _ hy; omega
        | succ k ih =>
          intro y hle hy
          by_cases h5 : 5 ∣ y
          · rcases h5 with ⟨t, rfl⟩
            rcases ih t (by omega) (by omega) with ⟨a, z, htz, hnd⟩
            exact ⟨a + 1, z, by rw [htz, Nat.pow_succ]; ac_rfl, hnd⟩
          · exact ⟨0, y, by simp, h5⟩
      rcases hstrip5 (n - 1) (n - 1) (Nat.le_refl _) (by omega) with ⟨a, z, heq, hz5⟩
      have hz_ge2 : 2 <= z := by
        by_cases h1 : z = 1
        · rw [h1] at heq; simp at heq
          exact False.elim (pow2_add1_not_pow5 he (a := a) (by omega))
        · by_cases h0 : z = 0
          · rw [h0] at heq; simp at heq; omega
          · omega
      rcases exists_prime_dvd z hz_ge2 with ⟨p, hp, hpz⟩
      have hpn1 : p ∣ (n - 1) := Nat.dvd_trans hpz (heq ▸ Nat.dvd_mul_left z (5 ^ a))
      have hp2 : p ≠ 2 := by rintro rfl; rcases hpn1 with ⟨u, hu⟩; omega
      have hp3 : p ≠ 3 := by rintro rfl; exact hn1_not3 hpn1
      have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
      have hp5 : p ≠ 5 := by rintro rfl; exact hz5 hpz
      have hp6 : p ≠ 6 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
      have := hp.1
      exact ⟨p, hp, by omega, hpn1⟩
    rcases h7p with ⟨p, hp, hp7, hpn1⟩
    have hpc3 := prime_ge5_dvd_choose3 hp (by omega) (by omega)
      (Nat.dvd_trans hpn1 (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
    have hpnd : ¬ p ∣ choose n j := fun hc => hno' p hp (by omega) ⟨hpc3, hc⟩
    have h01 := dvd_j_or_pred_of_dvd_n_sub1 hp (by omega) (by omega) hpn1 hpnd
    -- In all three cases `j = q, 2q, 3q`, `k * j = (n - 1) + 1` with `k in {6, 3, 2}`.
    -- With `j mod p in {0, 1}`, this forces `p` to divide one of `{1, 2, 5}`, contradicting `p >= 7`!
    rcases hj_cases with hjq | hj2q | hj3q
    · have hkj : 6 * j = (n - 1) + 1 := by omega
      rcases h01 with h0 | h1
      · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_mul_eq_add hpn1 h0 hkj); omega
      · have := Nat.le_of_dvd (by decide : 0 < 5)
          (dvd_const_of_pred_eq_add (by omega) (by decide) hpn1 h1 hkj); omega
    · have hkj : 3 * j = (n - 1) + 1 := by omega
      rcases h01 with h0 | h1
      · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_mul_eq_add hpn1 h0 hkj); omega
      · have := Nat.le_of_dvd (by decide : 0 < 2)
          (dvd_const_of_pred_eq_add (by omega) (by decide) hpn1 h1 hkj); omega
    · have hkj : 2 * j = (n - 1) + 1 := by omega
      rcases h01 with h0 | h1
      · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_mul_eq_add hpn1 h0 hkj); omega
      · have := Nat.le_of_dvd (by decide : 0 < 1)
          (dvd_const_of_pred_eq_add (by omega) (by decide) hpn1 h1 hkj); omega

end Erdos699Pow2

/-! ### Axiom audit -/

#print axioms Erdos699Pow2.erdos699_three_pow2_add1
#print axioms Erdos699Pow2.erdos699_three_pow2_add2
