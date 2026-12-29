/-
Erdos #699 (index i = 3, ALL k = 3 odd prime-power families n = 3 * p^e + r):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Theorem (Erdos699K3.erdos699_three_k3_prime_pow):
  For ALL primes p >= 3, ALL e >= 1 with (5 <= p \/ 2 <= e),
  ALL r in {0, 1, 2}, and ALL 4 <= j <= (3 * p^e + r) / 2,
  there exists a prime q >= 3 dividing both
    choose (3 * p^e + r) 3  and  choose (3 * p^e + r) j.

Proof (pure elementary absorption, zero Kummer/Lucas, zero mod 8, zero Mathlib):
  1. If p \nmid choose n j, then by prime-power absorption p^e | j - t
     for some t <= r. Since 1 <= j - t <= (3 * p^e + r)/2 < 2 * p^e,
     we must have j = p^e + t (t in {0, 1, 2}, t <= r).
  2. Case r = 0 (n = 3 * p^e, j = p^e): n - 2 = 3 * p^e - 2 >= 13 is odd and
     coprime to 3, so any prime q | n - 2 has q >= 5; 3j = (n - 2) + 2 with
     q | j - u (u in {0, 1, 2}) forces q | 1, 2, or 4.
  3. Case r = 2 (n = 3 * p^e + 2, j = p^e + t, t in {0, 1, 2}): n >= 17 is odd
     and coprime to 3, so any prime q | n has q >= 5; 3j = n + (3t - 2) with
     q | j forces q | 1, 2, or 4.
  4. Case r = 1 (n = 3 * p^e + 1, j = p^e + t, t in {0, 1}): since n and n - 2
     differ by 2, exactly one of n/2 and (n - 2)/2 is odd, >= 7, and coprime to 3.
     - If (n/2) is odd, pick prime q >= 5 dividing n; q | j forces q | 1 or 2.
     - If ((n - 2)/2) is odd, either it has a prime q >= 7, or 25 | (n - 2)/2
       (hence 25 | n - 2). In both cases d | j - u (u in {0, 1, 2}) forces
       d | 1, 2, 4, or 5, impossible for d >= 7!
-/

namespace Erdos699K3

/-! ### Section 1: Binomial coefficients & absorption -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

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

theorem gcd_prime_pow_eq_one {p e a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd (p ^ e) a = 1 := by
  by_cases h1 : Nat.gcd (p ^ e) a = 1
  · exact h1
  · have hpos : 0 < Nat.gcd (p ^ e) a :=
      Nat.gcd_pos_of_pos_left a (Nat.pow_pos (by have := hp.1; omega : 0 < p))
    have hge2 : 2 <= Nat.gcd (p ^ e) a := by omega
    rcases exists_prime_dvd _ hge2 with ⟨q, hq, hqg⟩
    have hqp : q ∣ p := prime_dvd_pow hq (Nat.dvd_trans hqg (Nat.gcd_dvd_left _ _))
    have hqa : q ∣ a := Nat.dvd_trans hqg (Nat.gcd_dvd_right _ _)
    rcases hp.2 q hqp with hq1 | hqeq
    · have := hq.1; omega
    · rw [hqeq] at hqa; exact absurd hqa hnd

theorem prime_pow_dvd_of_dvd_mul_left {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ b) : p ^ e ∣ a :=
  Nat.Coprime.dvd_of_dvd_mul_right (gcd_prime_pow_eq_one hp hnd) h

theorem prime_pow_dvd_of_dvd_mul_right {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ a) : p ^ e ∣ b :=
  Nat.Coprime.dvd_of_dvd_mul_left (gcd_prime_pow_eq_one hp hnd) h

theorem not_dvd_sub1_of_dvd {p j : Nat} (hp : IsPrime p) (hj : 1 <= j) (h : p ∣ j) :
    ¬ p ∣ j - 1 := by
  intro h1
  have hdiff : p ∣ j - (j - 1) := Nat.dvd_sub h h1
  rw [show j - (j - 1) = 1 by omega] at hdiff
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiff
  have := hp.1
  omega

theorem not_dvd_sub2_of_dvd {p j : Nat} (hp3 : 3 <= p) (hj : 2 <= j) (h : p ∣ j) :
    ¬ p ∣ j - 2 := by
  intro h2
  have hdiff : p ∣ j - (j - 2) := Nat.dvd_sub h h2
  rw [show j - (j - 2) = 2 by omega] at hdiff
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiff
  omega

/-- Every odd integer `m >= 7` with `¬ 3 ∣ m` has either a prime divisor `q >= 7`, or `25 ∣ m`. -/
theorem odd_ge7_not3_prime_ge7_or_25 {m : Nat} (hm : 7 <= m)
    (hodd : m % 2 = 1) (hnot3 : ¬ 3 ∣ m) :
    (∃ q, IsPrime q ∧ 7 <= q ∧ q ∣ m) ∨ 25 ∣ m := by
  by_cases h25 : 25 ∣ m
  · exact Or.inr h25
  · left
    by_cases h5 : 5 ∣ m
    · rcases h5 with ⟨t, ht⟩
      have ht_ge2 : 2 <= t := by omega
      have ht_odd : t % 2 = 1 := by omega
      have ht_not3 : ¬ 3 ∣ t := by rintro ⟨u, hu⟩; apply hnot3; exact ⟨u, by omega⟩
      have ht_not5 : ¬ 5 ∣ t := by rintro ⟨u, hu⟩; apply h25; exact ⟨u, by omega⟩
      rcases exists_prime_dvd t ht_ge2 with ⟨q, hq, hqt⟩
      have hqm : q ∣ m := Nat.dvd_trans hqt ⟨5, by omega⟩
      have hq2 : q ≠ 2 := by rintro rfl; rcases hqt with ⟨u, hu⟩; omega
      have hq3 : q ≠ 3 := by rintro rfl; exact ht_not3 hqt
      have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have hq5 : q ≠ 5 := by rintro rfl; exact ht_not5 hqt
      have hq6 : q ≠ 6 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have := hq.1
      exact ⟨q, hq, by omega, hqm⟩
    · rcases exists_prime_dvd m (by omega) with ⟨q, hq, hqm⟩
      have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
      have hq3 : q ≠ 3 := by rintro rfl; exact hnot3 hqm
      have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have hq5 : q ≠ 5 := by rintro rfl; exact h5 hqm
      have hq6 : q ≠ 6 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have := hq.1
      exact ⟨q, hq, by omega, hqm⟩

/-! ### Section 3: Divisibility helpers for `choose n 3` and `choose n j` -/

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

theorem three_dvd_choose3_of_nine_dvd_prod {n : Nat} (hn : 2 <= n)
    (h9 : 9 ∣ n * (n - 1) * (n - 2)) : 3 ∣ choose n 3 := by
  rcases h9 with ⟨q, hq⟩
  have h6 : 6 * choose n 3 = n * (n - 1) * (n - 2) := six_mul_choose_three n hn
  have h3_mul : 3 * (2 * choose n 3) = 3 * (3 * q) := by
    calc
      3 * (2 * choose n 3) = 6 * choose n 3 := by omega
      _ = n * (n - 1) * (n - 2) := h6
      _ = 9 * q := hq
      _ = 3 * (3 * q) := by rw [show (9 : Nat) = 3 * 3 from rfl]; ac_rfl
  have h2c : 2 * choose n 3 = 3 * q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3_mul
  exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.gcd 3 2 = 1) ⟨q, h2c⟩

theorem prime_pow_dvd_j_of_dvd_n {n j p e : Nat} (hp : IsPrime p)
    (hn : 1 <= n) (hj : 1 <= j) (hpn : p ^ e ∣ n) (hnd : ¬ p ∣ choose n j) :
    p ^ e ∣ j := by
  have h1 : j * choose n j = n * choose (n - 1) (j - 1) := by
    rw [show n = (n - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
    exact succ_mul_choose (n - 1) (j - 1)
  have hd : p ^ e ∣ j * choose n j := by
    rw [h1]; exact Nat.dvd_trans hpn (Nat.dvd_mul_right n _)
  exact prime_pow_dvd_of_dvd_mul_left hp hd hnd

theorem prime_pow_dvd_j_01_of_dvd_n_sub1 {n j p e : Nat} (hp : IsPrime p)
    (hn : 2 <= n) (hj : 2 <= j) (hpn : p ^ e ∣ n - 1) (hnd : ¬ p ∣ choose n j) :
    p ^ e ∣ j ∨ p ^ e ∣ j - 1 := by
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
  have hd : p ^ e ∣ j * (j - 1) * choose n j := by
    rw [hcomb]
    exact Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _))
  have hjj : p ^ e ∣ j * (j - 1) := prime_pow_dvd_of_dvd_mul_left hp hd hnd
  by_cases hpj : p ∣ j
  · exact Or.inl (prime_pow_dvd_of_dvd_mul_left hp hjj (not_dvd_sub1_of_dvd hp (by omega) hpj))
  · exact Or.inr (prime_pow_dvd_of_dvd_mul_right hp hjj hpj)

theorem prime_pow_dvd_j_012_of_dvd_n_sub2 {n j p e : Nat} (hp : IsPrime p) (hp3 : 3 <= p)
    (hn : 3 <= n) (hj : 3 <= j) (hpn : p ^ e ∣ n - 2) (hnd : ¬ p ∣ choose n j) :
    p ^ e ∣ j ∨ p ^ e ∣ j - 1 ∨ p ^ e ∣ j - 2 := by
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
  have hd : p ^ e ∣ j * (j - 1) * (j - 2) * choose n j := by
    rw [hcomb]
    exact Nat.dvd_trans hpn (Nat.dvd_trans (Nat.dvd_mul_left (n - 2) (n * (n - 1))) (Nat.dvd_mul_right _ _))
  have hjjj : p ^ e ∣ j * (j - 1) * (j - 2) := prime_pow_dvd_of_dvd_mul_left hp hd hnd
  by_cases h0 : p ∣ j
  · have hn1 : ¬ p ∣ j - 1 := not_dvd_sub1_of_dvd hp (by omega) h0
    have hn2 : ¬ p ∣ j - 2 := not_dvd_sub2_of_dvd hp3 (by omega) h0
    have hjj : p ^ e ∣ j * (j - 1) := prime_pow_dvd_of_dvd_mul_left hp hjjj hn2
    exact Or.inl (prime_pow_dvd_of_dvd_mul_left hp hjj hn1)
  · have hjj : p ^ e ∣ (j - 1) * (j - 2) := by
      have h' : p ^ e ∣ j * ((j - 1) * (j - 2)) := by rw [<- Nat.mul_assoc]; exact hjjj
      exact prime_pow_dvd_of_dvd_mul_right hp h' h0
    by_cases h1 : p ∣ j - 1
    · have hn2 : ¬ p ∣ j - 2 := by
        have := not_dvd_sub1_of_dvd hp (by omega : 1 <= j - 1) h1
        simpa [Nat.sub_sub] using this
      exact Or.inr (Or.inl (prime_pow_dvd_of_dvd_mul_left hp hjj hn2))
    · exact Or.inr (Or.inr (prime_pow_dvd_of_dvd_mul_right hp hjj h1))

/-! ### Section 4: Linear congruence contradiction helpers -/

/-- If `d ∣ m`, `d ∣ x`, and `3 * x + c = m` (or `m + c = 3 * x`), then `d ∣ c`. -/
theorem dvd_const_of_3x_add_eq {d m x c : Nat} (hm : d ∣ m) (hx : d ∣ x) (h : 3 * x + c = m) :
    d ∣ c := by
  have h1 : d ∣ 3 * x := Nat.dvd_trans hx (Nat.dvd_mul_left x 3)
  have h2 : d ∣ 3 * x + c := by rw [h]; exact hm
  simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h2 h1

theorem dvd_const_of_eq_3x_add {d m x c : Nat} (hm : d ∣ m) (hx : d ∣ x) (h : m + c = 3 * x) :
    d ∣ c := by
  have h1 : d ∣ 3 * x := Nat.dvd_trans hx (Nat.dvd_mul_left x 3)
  rw [<- h] at h1
  simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h1 hm

/-- Key contradiction for `d >= 5`, `d ∣ m`, `d ∣ j - u` (`u in {0, 1, 2}`), `3 * j = m + 2`. -/
theorem contra_3j_eq_add2 {d m j : Nat} (hd5 : 5 <= d) (hj2 : 2 <= j)
    (hm : d ∣ m) (h012 : d ∣ j ∨ d ∣ j - 1 ∨ d ∣ j - 2) (heq : 3 * j = m + 2) : False := by
  rcases h012 with h0 | h1 | h2
  · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_eq_3x_add hm h0 (by omega)); omega
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_3x_add_eq hm h1 (by omega)); omega
  · have := Nat.le_of_dvd (by decide : 0 < 4) (dvd_const_of_3x_add_eq hm h2 (by omega)); omega

/-- Key contradiction for `d >= 7`, `d ∣ m`, `d ∣ j - u` (`u in {0, 1, 2}`), `3 * j = m + 1` or `m + 4`. -/
theorem contra_3j_eq_add1_or_add4 {d m j : Nat} (hd7 : 7 <= d) (hj2 : 2 <= j)
    (hm : d ∣ m) (h012 : d ∣ j ∨ d ∣ j - 1 ∨ d ∣ j - 2)
    (heq : 3 * j = m + 1 ∨ 3 * j = m + 4) : False := by
  rcases heq with h1eq | h4eq
  · rcases h012 with h0 | h1 | h2
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_eq_3x_add hm h0 (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_3x_add_eq hm h1 (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) (dvd_const_of_3x_add_eq hm h2 (by omega)); omega
  · rcases h012 with h0 | h1 | h2
    · have := Nat.le_of_dvd (by decide : 0 < 4) (dvd_const_of_eq_3x_add hm h0 (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_eq_3x_add hm h1 (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_3x_add_eq hm h2 (by omega)); omega

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 5 := Nat.le_of_dvd (by decide : 0 < 5) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Section 5: Main Theorem (Erdos #699, `i = 3`, ALL `k = 3` odd prime powers) -/

/-- **Main Theorem (Erdos #699, `i = 3`, `n = 3 * p^e + r`):**
    For ALL primes `p >= 3`, ALL `e >= 1` with `5 <= p ∨ 2 <= e`, ALL `r ∈ {0, 1, 2}`,
    and ALL `4 <= j <= (3 * p^e + r) / 2`, there exists a prime `q >= 3` dividing both
    `choose (3 * p^e + r) 3` and `choose (3 * p^e + r) j`. -/
theorem erdos699_three_k3_prime_pow {p e r j : Nat}
    (hp : IsPrime p) (hp3 : 3 <= p) (he : 1 <= e) (hpe : 5 <= p ∨ 2 <= e)
    (hr : r = 0 ∨ r = 1 ∨ r = 2)
    (hj_lo : 4 <= j) (hj_hi : j <= (3 * p ^ e + r) / 2) :
    ∃ q, IsPrime q ∧ 3 <= q ∧
      q ∣ choose (3 * p ^ e + r) 3 ∧ q ∣ choose (3 * p ^ e + r) j := by
  have hpe_ge5 : 5 <= p ^ e := by
    rcases hpe with hp5 | he2
    · have : p <= p ^ e := by
        calc p = p ^ 1 := (Nat.pow_one p).symm
        _ <= p ^ e := Nat.pow_le_pow_right (by omega) he
      omega
    · have hsq : p * p <= p ^ e := by
        have := Nat.pow_le_pow_right (by omega : 0 < p) he2
        simpa [Nat.pow_succ, Nat.pow_one] using this
      have : 9 <= p * p := Nat.mul_le_mul hp3 hp3
      omega
  let n := 3 * p ^ e + r
  have hpr_dvd_prod : p ^ e ∣ n * (n - 1) * (n - 2) := by
    rcases hr with rfl | rfl | rfl
    · have hdiv : p ^ e ∣ n := ⟨3, by omega⟩
      exact Nat.dvd_trans hdiv (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _))
    · have hdiv : p ^ e ∣ n - 1 := ⟨3, by omega⟩
      exact Nat.dvd_trans hdiv (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _))
    · have hdiv : p ^ e ∣ n - 2 := ⟨3, by omega⟩
      exact Nat.dvd_trans hdiv (Nat.dvd_mul_left (n - 2) (n * (n - 1)))
  have hpc3 : p ∣ choose n 3 := by
    rcases hpe with hp5 | he2
    · have hp_dvd : p ∣ p ^ e := by
        refine ⟨p ^ (e - 1), ?_⟩
        have : e = 1 + (e - 1) := by omega
        conv => lhs; rw [this, Nat.pow_add]; simp
      exact prime_ge5_dvd_choose3 hp hp5 (by omega) (Nat.dvd_trans hp_dvd hpr_dvd_prod)
    · by_cases hp5 : 5 <= p
      · have hp_dvd : p ∣ p ^ e := by
          refine ⟨p ^ (e - 1), ?_⟩
          have : e = 1 + (e - 1) := by omega
          conv => lhs; rw [this, Nat.pow_add]; simp
        exact prime_ge5_dvd_choose3 hp hp5 (by omega) (Nat.dvd_trans hp_dvd hpr_dvd_prod)
      · have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
        have hp_eq3 : p = 3 := by omega
        subst hp_eq3
        have h9_dvd : 9 ∣ 3 ^ e := by
          refine ⟨3 ^ (e - 2), ?_⟩
          have : e = 2 + (e - 2) := by omega
          conv => lhs; rw [this, Nat.pow_add]; simp
        exact three_dvd_choose3_of_nine_dvd_prod (by omega) (Nat.dvd_trans h9_dvd hpr_dvd_prod)
  by_cases hpj : p ∣ choose n j
  · exact ⟨p, hp, hp3, hpc3, hpj⟩
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ q, IsPrime q -> 3 <= q -> ¬ (q ∣ choose n 3 ∧ q ∣ choose n j) :=
    fun q hq hq3 h => hno ⟨q, hq, hq3, h.1, h.2⟩
  have hpe_odd : p ^ e % 2 = 1 := by
    have hp_odd : p % 2 = 1 := by
      have : p ≠ 2 := by omega
      by_cases hev : p % 2 = 0
      · rcases hp.2 2 ⟨p / 2, by omega⟩ with h | h <;> omega
      · omega
    have hpow_odd : ∀ k : Nat, p ^ k % 2 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih, hp_odd]
    exact hpow_odd e
  rcases hr with rfl | rfl | rfl
  · -- Case r = 0: n = 3 * p^e, forces j = p^e, use odd m = n - 2 = 3 * p^e - 2.
    have hdivj : p ^ e ∣ j := prime_pow_dvd_j_of_dvd_n (e := e) hp (by omega) (by omega) ⟨3, by omega⟩ hpj
    have hj_eq : j = p ^ e := by
      rcases hdivj with ⟨c, hc⟩
      have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
      have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
      have : c = 1 := by omega
      rw [this] at hc; omega
    have hm_ge13 : 13 <= n - 2 := by omega
    have hm_odd : (n - 2) % 2 = 1 := by omega
    have hm_not3 : ¬ 3 ∣ (n - 2) := by rintro ⟨t, ht⟩; omega
    rcases exists_prime_dvd (n - 2) (by omega) with ⟨q, hq, hqm⟩
    have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
    have hq3 : q ≠ 3 := by rintro rfl; exact hm_not3 hqm
    have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
    have hq5 : 5 <= q := by have := hq.1; omega
    have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
      (Nat.dvd_trans hqm (Nat.dvd_mul_left (n - 2) (n * (n - 1))))
    have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
    have h012 : q ∣ j ∨ q ∣ j - 1 ∨ q ∣ j - 2 := by
      simpa using prime_pow_dvd_j_012_of_dvd_n_sub2 (e := 1) hq (by omega) (by omega) (by omega)
        (by simpa using hqm) hqnd
    exact contra_3j_eq_add2 hq5 (by omega) hqm h012 (by omega)
  · -- Case r = 1: n = 3 * p^e + 1, forces j in {p^e, p^e + 1}.
    have h01 := prime_pow_dvd_j_01_of_dvd_n_sub1 (e := e) hp (by omega) (by omega) ⟨3, by omega⟩ hpj
    have hj_cases : j = p ^ e ∨ j = p ^ e + 1 := by
      rcases h01 with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        left; rw [this] at hc; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        right; rw [this] at hc; omega
    -- Exactly one of n/2 and (n - 2)/2 is odd, >= 7, and coprime to 3.
    by_cases hhalf_odd : (n / 2) % 2 = 1
    · have hh_ge8 : 8 <= n / 2 := by omega
      have hh_not3 : ¬ 3 ∣ (n / 2) := by rintro ⟨t, ht⟩; omega
      rcases exists_prime_dvd (n / 2) (by omega) with ⟨q, hq, hqh⟩
      have hqm : q ∣ n := Nat.dvd_trans hqh ⟨2, by omega⟩
      have hq2 : q ≠ 2 := by rintro rfl; rcases hqh with ⟨u, hu⟩; omega
      have hq3 : q ≠ 3 := by rintro rfl; exact hh_not3 hqh
      have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have hq5 : 5 <= q := by have := hq.1; omega
      have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
        (Nat.dvd_trans hqm (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
      have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
      have hqj : q ∣ j := by
        simpa using prime_pow_dvd_j_of_dvd_n (e := 1) hq (by omega) (by omega) (by simpa using hqm) hqnd
      rcases hj_cases with hj0 | hj1
      · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_3x_add_eq hqm hqj (by omega)); omega
      · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_eq_3x_add hqm hqj (by omega)); omega
    · have hh2_odd : ((n - 2) / 2) % 2 = 1 := by omega
      have hh2_ge7 : 7 <= (n - 2) / 2 := by omega
      have hh2_not3 : ¬ 3 ∣ ((n - 2) / 2) := by rintro ⟨t, ht⟩; omega
      have heq3j : 3 * j = (n - 2) + 1 ∨ 3 * j = (n - 2) + 4 := by
        rcases hj_cases with hj0 | hj1
        · left; omega
        · right; omega
      rcases odd_ge7_not3_prime_ge7_or_25 hh2_ge7 hh2_odd hh2_not3 with ⟨q, hq, hq7, hqh⟩ | h25h
      · have hqm : q ∣ n - 2 := Nat.dvd_trans hqh ⟨2, by omega⟩
        have hqc3 := prime_ge5_dvd_choose3 hq (by omega) (by omega)
          (Nat.dvd_trans hqm (Nat.dvd_mul_left (n - 2) (n * (n - 1))))
        have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
        have h012 : q ∣ j ∨ q ∣ j - 1 ∨ q ∣ j - 2 := by
          simpa using prime_pow_dvd_j_012_of_dvd_n_sub2 (e := 1) hq (by omega) (by omega) (by omega)
            (by simpa using hqm) hqnd
        exact contra_3j_eq_add1_or_add4 hq7 (by omega) hqm h012 heq3j
      · have h25m : 25 ∣ n - 2 := Nat.dvd_trans h25h ⟨2, by omega⟩
        have h5m : 5 ∣ n - 2 := Nat.dvd_trans ⟨5, by decide⟩ h25m
        have h5c3 := prime_ge5_dvd_choose3 isPrime_five (by decide) (by omega)
          (Nat.dvd_trans h5m (Nat.dvd_mul_left (n - 2) (n * (n - 1))))
        have h5nd : ¬ 5 ∣ choose n j := fun hc => hno' 5 isPrime_five (by decide) ⟨h5c3, hc⟩
        have h012 : 25 ∣ j ∨ 25 ∣ j - 1 ∨ 25 ∣ j - 2 := by
          simpa using prime_pow_dvd_j_012_of_dvd_n_sub2 (p := 5) (e := 2) isPrime_five (by decide)
            (by omega) (by omega) (by simpa using h25m) h5nd
        exact contra_3j_eq_add1_or_add4 (by decide) (by omega) h25m h012 heq3j
  · -- Case r = 2: n = 3 * p^e + 2, forces j in {p^e, p^e + 1, p^e + 2}, use odd n coprime to 3.
    have h012 := prime_pow_dvd_j_012_of_dvd_n_sub2 (e := e) hp hp3 (by omega) (by omega) ⟨3, by omega⟩ hpj
    have hj_cases : j = p ^ e ∨ j = p ^ e + 1 ∨ j = p ^ e + 2 := by
      rcases h012 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        left; rw [this] at hc; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        right; left; rw [this] at hc; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        right; right; rw [this] at hc; omega
    have hn_ge17 : 17 <= n := by omega
    have hn_odd : n % 2 = 1 := by omega
    have hn_not3 : ¬ 3 ∣ n := by rintro ⟨t, ht⟩; omega
    rcases exists_prime_dvd n (by omega) with ⟨q, hq, hqm⟩
    have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
    have hq3 : q ≠ 3 := by rintro rfl; exact hn_not3 hqm
    have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
    have hq5 : 5 <= q := by have := hq.1; omega
    have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
      (Nat.dvd_trans hqm (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
    have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
    have hqj : q ∣ j := by
      simpa using prime_pow_dvd_j_of_dvd_n (e := 1) hq (by omega) (by omega) (by simpa using hqm) hqnd
    rcases hj_cases with hj0 | hj1 | hj2
    · have := Nat.le_of_dvd (by decide : 0 < 2) (dvd_const_of_3x_add_eq hqm hqj (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_eq_3x_add hqm hqj (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 4) (dvd_const_of_eq_3x_add hqm hqj (by omega)); omega

end Erdos699K3

/-! ### Axiom audit -/

#print axioms Erdos699K3.erdos699_three_k3_prime_pow
