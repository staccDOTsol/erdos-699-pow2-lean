/-
Erdos #699 (index i = 3, ALL k = 4 odd prime-power families n = 4 * p^e + r):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Theorem (Erdos699K4.erdos699_three_k4_prime_pow):
  For ALL primes p >= 3, ALL e >= 1 with (5 <= p \/ 2 <= e),
  ALL r in {0, 1, 2}, and ALL 4 <= j <= (4 * p^e + r) / 2,
  there exists a prime q >= 3 dividing both
    choose (4 * p^e + r) 3  and  choose (4 * p^e + r) j.

Proof (pure elementary absorption, zero Kummer/Lucas, zero mod 8, zero Mathlib):
  1. If p \nmid choose n j, then by prime-power absorption p^e | j - t
     for some t <= r. Since 1 <= j - t <= 2 * p^e + r/2 < 3 * p^e, we must
     have j = c * p^e + t with c in {1, 2}.
  2. Branch c = 2 is identical to k = 2 (2j = n - 1, n, or n - 2).
  3. Branch c = 1 (j = p^e + t):
     - r = 0 (m = n - 1 = 4j - 1 >= 19): prime q >= 5 or 9 | m kills {1, 3}.
     - r = 1 (m = n = 4*p^e + 1 >= 21): prime q >= 5 or 9 | m kills {1, 3}.
     - r = 2 (m = n - 1 = 4*p^e + 1 >= 21):
       * m = 21 (n = 22, j in {5, 6, 7}): q = 11 by kernel decide.
       * m >= 29: t = 0 avoids {1, 5} via prime q >= 7 or 9 | m or 25 | m;
                  t = 1 avoids {1, 3} via prime q >= 5 or 9 | m;
                  t = 2 avoids {3, 7} via prime q >= 5 (q != 7) or 9 | m or 49 | m.
-/

namespace Erdos699K4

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

theorem isPrime_three : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 3 := Nat.le_of_dvd (by decide : 0 < 3) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> omega

theorem isPrime_five : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 5 := Nat.le_of_dvd (by decide : 0 < 5) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem isPrime_seven : IsPrime 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 7 := Nat.le_of_dvd (by decide : 0 < 7) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem isPrime_eleven : IsPrime 11 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d <= 11 := Nat.le_of_dvd (by decide : 0 < 11) hd
  rcases hd with ⟨k, hk⟩
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
      d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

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

/-- Every odd integer `m >= 9` has either a prime divisor `q >= 5`, or `9 ∣ m`. -/
theorem odd_ge9_prime_ge5_or_nine {m : Nat} (hm : 9 <= m) (hodd : m % 2 = 1) :
    (∃ q, IsPrime q ∧ 5 <= q ∧ q ∣ m) ∨ 9 ∣ m := by
  by_cases h9 : 9 ∣ m
  · exact Or.inr h9
  · left
    by_cases h3 : 3 ∣ m
    · rcases h3 with ⟨t, ht⟩
      have ht_not3 : ¬ 3 ∣ t := by rintro ⟨u, hu⟩; apply h9; exact ⟨u, by omega⟩
      rcases exists_prime_dvd t (by omega) with ⟨q, hq, hqt⟩
      have hqm : q ∣ m := Nat.dvd_trans hqt ⟨3, by omega⟩
      have hq2 : q ≠ 2 := by rintro rfl; rcases hqt with ⟨u, hu⟩; omega
      have hq3 : q ≠ 3 := by rintro rfl; exact ht_not3 hqt
      have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have := hq.1
      exact ⟨q, hq, by omega, hqm⟩
    · rcases exists_prime_dvd m (by omega) with ⟨q, hq, hqm⟩
      have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
      have hq3 : q ≠ 3 := by rintro rfl; exact h3 hqm
      have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
      have := hq.1
      exact ⟨q, hq, by omega, hqm⟩

/-- Every odd integer `m >= 29` has either `9 ∣ m`, `25 ∣ m`, or a prime `q >= 7` dividing `m`. -/
theorem odd_ge29_prime_ge7_or_9_or_25 {m : Nat} (hm : 29 <= m) (hodd : m % 2 = 1) :
    (∃ q, IsPrime q ∧ 7 <= q ∧ q ∣ m) ∨ 9 ∣ m ∨ 25 ∣ m := by
  by_cases h9 : 9 ∣ m
  · exact Or.inr (Or.inl h9)
  by_cases h25 : 25 ∣ m
  · exact Or.inr (Or.inr h25)
  left
  have hstrip : ∀ (k y : Nat), y <= k -> 1 <= y ->
      ∃ a b z, y = 3 ^ a * 5 ^ b * z ∧ ¬ 3 ∣ z ∧ ¬ 5 ∣ z := by
    intro k; induction k with
    | zero => intro y _ hy; omega
    | succ k ih =>
      intro y hle hy
      by_cases h3 : 3 ∣ y
      · rcases h3 with ⟨t, rfl⟩
        rcases ih t (by omega) (by omega) with ⟨a, b, z, ht, h3z, h5z⟩
        exact ⟨a + 1, b, z, by rw [ht, Nat.pow_succ]; ac_rfl, h3z, h5z⟩
      · by_cases h5 : 5 ∣ y
        · rcases h5 with ⟨t, rfl⟩
          rcases ih t (by omega) (by omega) with ⟨a, b, z, ht, h3z, h5z⟩
          exact ⟨a, b + 1, z, by rw [ht, Nat.pow_succ]; ac_rfl, h3z, h5z⟩
        · exact ⟨0, 0, y, by simp, h3, h5⟩
  rcases hstrip m m (Nat.le_refl _) (by omega) with ⟨a, b, z, hmz, h3z, h5z⟩
  have ha_le1 : a <= 1 := by
    by_cases ha : 2 <= a
    · exfalso; apply h9
      have h9a : 9 ∣ 3 ^ a := by
        refine ⟨3 ^ (a - 2), ?_⟩
        have : a = 2 + (a - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]; simp
      exact Nat.dvd_trans h9a (by rw [hmz]; exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · omega
  have hb_le1 : b <= 1 := by
    by_cases hb : 2 <= b
    · exfalso; apply h25
      have h25b : 25 ∣ 5 ^ b := by
        refine ⟨5 ^ (b - 2), ?_⟩
        have : b = 2 + (b - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]; simp
      exact Nat.dvd_trans h25b (by rw [hmz]; exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    · omega
  have hz_ge2 : 2 <= z := by
    have hprod_le15 : 3 ^ a * 5 ^ b <= 15 := by
      have : a = 0 ∨ a = 1 := by omega
      have : b = 0 ∨ b = 1 := by omega
      rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide
    by_cases h0 : z = 0
    · rw [h0] at hmz; simp at hmz; omega
    · by_cases h1 : z = 1
      · rw [h1] at hmz; simp at hmz; omega
      · omega
  rcases exists_prime_dvd z hz_ge2 with ⟨q, hq, hqz⟩
  have hqm : q ∣ m := Nat.dvd_trans hqz (hmz ▸ Nat.dvd_mul_left z _)
  have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
  have hq3 : q ≠ 3 := by rintro rfl; exact h3z hqz
  have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
  have hq5 : q ≠ 5 := by rintro rfl; exact h5z hqz
  have hq6 : q ≠ 6 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
  have := hq.1
  exact ⟨q, hq, by omega, hqm⟩

/-- Every odd integer `m >= 29` has either `9 ∣ m`, `49 ∣ m`, or a prime `q >= 5, q ≠ 7` dividing `m`. -/
theorem odd_ge29_prime_ne7_or_9_or_49 {m : Nat} (hm : 29 <= m) (hodd : m % 2 = 1) :
    (∃ q, IsPrime q ∧ 5 <= q ∧ q ≠ 7 ∧ q ∣ m) ∨ 9 ∣ m ∨ 49 ∣ m := by
  by_cases h9 : 9 ∣ m
  · exact Or.inr (Or.inl h9)
  by_cases h49 : 49 ∣ m
  · exact Or.inr (Or.inr h49)
  left
  have hstrip : ∀ (k y : Nat), y <= k -> 1 <= y ->
      ∃ a b z, y = 3 ^ a * 7 ^ b * z ∧ ¬ 3 ∣ z ∧ ¬ 7 ∣ z := by
    intro k; induction k with
    | zero => intro y _ hy; omega
    | succ k ih =>
      intro y hle hy
      by_cases h3 : 3 ∣ y
      · rcases h3 with ⟨t, rfl⟩
        rcases ih t (by omega) (by omega) with ⟨a, b, z, ht, h3z, h7z⟩
        exact ⟨a + 1, b, z, by rw [ht, Nat.pow_succ]; ac_rfl, h3z, h7z⟩
      · by_cases h7 : 7 ∣ y
        · rcases h7 with ⟨t, rfl⟩
          rcases ih t (by omega) (by omega) with ⟨a, b, z, ht, h3z, h7z⟩
          exact ⟨a, b + 1, z, by rw [ht, Nat.pow_succ]; ac_rfl, h3z, h7z⟩
        · exact ⟨0, 0, y, by simp, h3, h7⟩
  rcases hstrip m m (Nat.le_refl _) (by omega) with ⟨a, b, z, hmz, h3z, h7z⟩
  have ha_le1 : a <= 1 := by
    by_cases ha : 2 <= a
    · exfalso; apply h9
      have h9a : 9 ∣ 3 ^ a := by
        refine ⟨3 ^ (a - 2), ?_⟩
        have : a = 2 + (a - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]; simp
      exact Nat.dvd_trans h9a (by rw [hmz]; exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    · omega
  have hb_le1 : b <= 1 := by
    by_cases hb : 2 <= b
    · exfalso; apply h49
      have h49b : 49 ∣ 7 ^ b := by
        refine ⟨7 ^ (b - 2), ?_⟩
        have : b = 2 + (b - 2) := by omega
        conv => lhs; rw [this, Nat.pow_add]; simp
      exact Nat.dvd_trans h49b (by rw [hmz]; exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
    · omega
  have hz_ge2 : 2 <= z := by
    have hprod_le21 : 3 ^ a * 7 ^ b <= 21 := by
      have : a = 0 ∨ a = 1 := by omega
      have : b = 0 ∨ b = 1 := by omega
      rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide
    by_cases h0 : z = 0
    · rw [h0] at hmz; simp at hmz; omega
    · by_cases h1 : z = 1
      · rw [h1] at hmz; simp at hmz; omega
      · omega
  rcases exists_prime_dvd z hz_ge2 with ⟨q, hq, hqz⟩
  have hqm : q ∣ m := Nat.dvd_trans hqz (hmz ▸ Nat.dvd_mul_left z _)
  have hq2 : q ≠ 2 := by rintro rfl; rcases hqm with ⟨u, hu⟩; omega
  have hq3 : q ≠ 3 := by rintro rfl; exact h3z hqz
  have hq4 : q ≠ 4 := by rintro rfl; rcases hq.2 2 (by decide) with h | h <;> omega
  have hq7 : q ≠ 7 := by rintro rfl; exact h7z hqz
  have := hq.1
  exact ⟨q, hq, by omega, hq7, hqm⟩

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

/-! ### Section 4: Linear congruence helpers -/

theorem dvd_const_of_kx_add_eq {d k m x c : Nat} (hm : d ∣ m) (hx : d ∣ x) (h : k * x + c = m) :
    d ∣ c := by
  have h1 : d ∣ k * x := Nat.dvd_trans hx (Nat.dvd_mul_left x k)
  have h2 : d ∣ k * x + c := by rw [h]; exact hm
  simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h2 h1

theorem dvd_const_of_eq_kx_add {d k m x c : Nat} (hm : d ∣ m) (hx : d ∣ x) (h : m + c = k * x) :
    d ∣ c := by
  have h1 : d ∣ k * x := Nat.dvd_trans hx (Nat.dvd_mul_left x k)
  rw [<- h] at h1
  simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub h1 hm

theorem contra_2j_eq_n {d n j : Nat} (hd3 : 3 <= d) (hj1 : 1 <= j) (hn2j : n = 2 * j)
    (hm : d ∣ n - 1) (h01 : d ∣ j ∨ d ∣ j - 1) : False := by
  have heq : 2 * j = (n - 1) + 1 := by omega
  rcases h01 with h0 | h1
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_eq_kx_add (k := 2) hm h0 (by omega)); omega
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 2) hm h1 (by omega)); omega

theorem contra_4j_eq_add1 {d m j : Nat} (hd5 : 5 <= d) (hj1 : 1 <= j)
    (hm : d ∣ m) (h01 : d ∣ j ∨ d ∣ j - 1) (heq : 4 * j = m + 1) : False := by
  rcases h01 with h0 | h1
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_eq_kx_add (k := 4) hm h0 (by omega)); omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (dvd_const_of_kx_add_eq (k := 4) hm h1 (by omega)); omega

theorem contra_4j_eq_add3 {d m j : Nat} (hd5 : 5 <= d) (hj1 : 1 <= j)
    (hm : d ∣ m) (h01 : d ∣ j ∨ d ∣ j - 1) (heq : 4 * j = m + 3) : False := by
  rcases h01 with h0 | h1
  · have := Nat.le_of_dvd (by decide : 0 < 3) (dvd_const_of_eq_kx_add (k := 4) hm h0 (by omega)); omega
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 4) hm h1 (by omega)); omega

theorem contra_4j_add1_eq {d m j : Nat} (hd : 3 <= d) (hnd5 : d ≠ 5) (hj1 : 1 <= j)
    (hm : d ∣ m) (h01 : d ∣ j ∨ d ∣ j - 1) (heq : 4 * j + 1 = m) : False := by
  rcases h01 with h0 | h1
  · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 4) hm h0 (by omega)); omega
  · have hd5 : d ∣ 5 := dvd_const_of_kx_add_eq (k := 4) hm h1 (by omega)
    have hle := Nat.le_of_dvd (by decide : 0 < 5) hd5
    have : d = 3 ∨ d = 4 := by omega
    rcases this with rfl | rfl <;> omega

theorem contra_4j_eq_add7 {d m j : Nat} (hd : 5 <= d) (hnd7 : d ≠ 7) (hj1 : 1 <= j)
    (hm : d ∣ m) (h01 : d ∣ j ∨ d ∣ j - 1) (heq : 4 * j = m + 7) : False := by
  rcases h01 with h0 | h1
  · have hd7 : d ∣ 7 := dvd_const_of_eq_kx_add (k := 4) hm h0 (by omega)
    have hle := Nat.le_of_dvd (by decide : 0 < 7) hd7
    have : d = 5 ∨ d = 6 := by omega
    rcases this with rfl | rfl <;> omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) (dvd_const_of_eq_kx_add (k := 4) hm h1 (by omega)); omega

/-! ### Section 5: Main Theorem (Erdos #699, `i = 3`, ALL `k = 4` odd prime powers) -/

/-- **Main Theorem (Erdos #699, `i = 3`, `n = 4 * p^e + r`):**
    For ALL primes `p >= 3`, ALL `e >= 1` with `5 <= p ∨ 2 <= e`, ALL `r ∈ {0, 1, 2}`,
    and ALL `4 <= j <= (4 * p^e + r) / 2`, there exists a prime `q >= 3` dividing both
    `choose (4 * p^e + r) 3` and `choose (4 * p^e + r) j`. -/
theorem erdos699_three_k4_prime_pow {p e r j : Nat}
    (hp : IsPrime p) (hp3 : 3 <= p) (he : 1 <= e) (hpe : 5 <= p ∨ 2 <= e)
    (hr : r = 0 ∨ r = 1 ∨ r = 2)
    (hj_lo : 4 <= j) (hj_hi : j <= (4 * p ^ e + r) / 2) :
    ∃ q, IsPrime q ∧ 3 <= q ∧
      q ∣ choose (4 * p ^ e + r) 3 ∧ q ∣ choose (4 * p ^ e + r) j := by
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
  let n := 4 * p ^ e + r
  have hpr_dvd_prod : p ^ e ∣ n * (n - 1) * (n - 2) := by
    rcases hr with rfl | rfl | rfl
    · have hdiv : p ^ e ∣ n := ⟨4, by omega⟩
      exact Nat.dvd_trans hdiv (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _))
    · have hdiv : p ^ e ∣ n - 1 := ⟨4, by omega⟩
      exact Nat.dvd_trans hdiv (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _))
    · have hdiv : p ^ e ∣ n - 2 := ⟨4, by omega⟩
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
  -- Helper: any odd m >= 9 dividing n - 1 gives a divisor d >= 5 with d | n - 1 and (d | j \/ d | j - 1).
  have hdiv_n1 : ∀ m, m = n - 1 -> 9 <= m -> m % 2 = 1 ->
      ∃ d, 5 <= d ∧ d ∣ n - 1 ∧ (d ∣ j ∨ d ∣ j - 1) := by
    intro m hm hm9 hmodd
    rcases odd_ge9_prime_ge5_or_nine hm9 hmodd with ⟨q, hq, hq5, hqm⟩ | h9m
    · have hqm' : q ∣ n - 1 := hm ▸ hqm
      have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
        (Nat.dvd_trans hqm' (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
      have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
      have h01 : q ∣ j ∨ q ∣ j - 1 := by
        simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (e := 1) hq (by omega) (by omega)
          (by simpa using hqm') hqnd
      exact ⟨q, hq5, hqm', h01⟩
    · have h9m' : 9 ∣ n - 1 := hm ▸ h9m
      have h3c3 := three_dvd_choose3_of_nine_dvd_prod (by omega)
        (Nat.dvd_trans h9m' (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
      have h3nd : ¬ 3 ∣ choose n j := fun hc => hno' 3 isPrime_three (by decide) ⟨h3c3, hc⟩
      have h01 : 9 ∣ j ∨ 9 ∣ j - 1 := by
        simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (p := 3) (e := 2) isPrime_three (by omega) (by omega)
          (by simpa using h9m') h3nd
      exact ⟨9, by decide, h9m', h01⟩
  rcases hr with rfl | rfl | rfl
  · -- Case r = 0: n = 4 * p^e, forces j in {p^e, 2 * p^e}.
    have hdivj : p ^ e ∣ j := prime_pow_dvd_j_of_dvd_n (e := e) hp (by omega) (by omega) ⟨4, by omega⟩ hpj
    have hj_cases : j = p ^ e ∨ j = 2 * p ^ e := by
      rcases hdivj with ⟨c, hc⟩
      have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
      have hclt3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 3)
      have : c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl <;> omega
    rcases hdiv_n1 (n - 1) rfl (by omega) (by omega) with ⟨d, hd5, hdm, h01⟩
    rcases hj_cases with hj1 | hj2
    · exact contra_4j_eq_add1 hd5 (by omega) hdm h01 (by omega)
    · exact contra_2j_eq_n (by omega) (by omega) (by omega) hdm h01
  · -- Case r = 1: n = 4 * p^e + 1, forces j in {p^e, p^e + 1, 2 * p^e}.
    have h01 := prime_pow_dvd_j_01_of_dvd_n_sub1 (e := e) hp (by omega) (by omega) ⟨4, by omega⟩ hpj
    have hj_cases : j = p ^ e ∨ j = p ^ e + 1 ∨ j = 2 * p ^ e := by
      rcases h01 with ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 3)
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl
        · left; omega
        · right; right; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        right; left; rw [this] at hc; omega
    -- Odd n >= 21 gives d >= 5 with d | n and d | j.
    have hd_n : ∃ d, 5 <= d ∧ d ∣ n ∧ d ∣ j := by
      rcases odd_ge9_prime_ge5_or_nine (m := n) (by omega) (by omega) with ⟨q, hq, hq5, hqm⟩ | h9m
      · have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
          (Nat.dvd_trans hqm (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
        have hqj : q ∣ j := by
          simpa using prime_pow_dvd_j_of_dvd_n (e := 1) hq (by omega) (by omega) (by simpa using hqm) hqnd
        exact ⟨q, hq5, hqm, hqj⟩
      · have h3c3 := three_dvd_choose3_of_nine_dvd_prod (by omega)
          (Nat.dvd_trans h9m (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _)))
        have h3nd : ¬ 3 ∣ choose n j := fun hc => hno' 3 isPrime_three (by decide) ⟨h3c3, hc⟩
        have h9j : 9 ∣ j := by
          simpa using prime_pow_dvd_j_of_dvd_n (p := 3) (e := 2) isPrime_three (by omega) (by omega)
            (by simpa using h9m) h3nd
        exact ⟨9, by decide, h9m, h9j⟩
    rcases hd_n with ⟨d, hd5, hdm, hdj⟩
    rcases hj_cases with hj1 | hj2 | hj3
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 4) hdm hdj (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (dvd_const_of_eq_kx_add (k := 4) hdm hdj (by omega)); omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 2) hdm hdj (by omega)); omega
  · -- Case r = 2: n = 4 * p^e + 2, forces j in {p^e, p^e + 1, p^e + 2, 2 * p^e, 2 * p^e + 1}.
    have h012 := prime_pow_dvd_j_012_of_dvd_n_sub2 (e := e) hp hp3 (by omega) (by omega) ⟨4, by omega⟩ hpj
    have hj_cases : j = p ^ e ∨ j = p ^ e + 1 ∨ j = p ^ e + 2 ∨ j = 2 * p ^ e ∨ j = 2 * p ^ e + 1 := by
      rcases h012 with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 3)
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl
        · left; omega
        · right; right; right; left; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt3 : c < 3 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 3)
        have : c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl
        · right; left; omega
        · right; right; right; right; omega
      · have hc1 : 1 <= c := by by_cases h0 : c = 0; rw [h0] at hc; simp at hc; omega; omega
        have hclt2 : c < 2 := Nat.lt_of_mul_lt_mul_left (a := p ^ e) (by omega : p ^ e * c < p ^ e * 2)
        have : c = 1 := by omega
        right; right; left; rw [this] at hc; omega
    -- Handle the single small case p^e = 5 (n = 22, n - 1 = 21) explicitly!
    by_cases hpe5 : p ^ e = 5
    · have hn22 : n = 22 := by omega
      have hj_small : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 10 ∨ j = 11 := by omega
      rcases hj_small with hj | hj | hj | hj | hj
      · exact hno' 11 isPrime_eleven (by decide) (by rw [hn22, hj]; decide)
      · exact hno' 11 isPrime_eleven (by decide) (by rw [hn22, hj]; decide)
      · exact hno' 11 isPrime_eleven (by decide) (by rw [hn22, hj]; decide)
      · exact hno' 11 isPrime_eleven (by decide) (by rw [hn22, hj]; decide)
      · exact hno' 7 isPrime_seven (by decide) (by rw [hn22, hj]; decide)
    have hm_ge29 : 29 <= n - 1 := by
      have : p ^ e >= 7 := by
        have : p ^ e ≠ 6 := by
          intro h6
          have hd2 : 2 ∣ p ^ e := ⟨3, by omega⟩
          have hp2_dvd : 2 ∣ p := prime_dvd_pow (a := p) ⟨by decide, fun d hd => by
            have := Nat.le_of_dvd (by decide : 0 < 2) hd; rcases hd with ⟨k, hk⟩
            have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
            rcases this with rfl | rfl | rfl <;> omega⟩ hd2
          rcases hp.2 2 hp2_dvd with h | h <;> omega
        omega
      omega
    rcases hj_cases with hj1 | hj2 | hj3 | hj4 | hj5
    · -- t = 0: j = p^e, 4j + 1 = n - 1, avoid {1, 5} via prime q >= 7 or 9 | m or 25 | m.
      rcases odd_ge29_prime_ge7_or_9_or_25 hm_ge29 (by omega) with ⟨q, hq, hq7, hqm⟩ | h9m | h25m
      · have hqc3 := prime_ge5_dvd_choose3 hq (by omega) (by omega)
          (Nat.dvd_trans hqm (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
        have h01 : q ∣ j ∨ q ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (e := 1) hq (by omega) (by omega)
            (by simpa using hqm) hqnd
        exact contra_4j_add1_eq (by omega) (by omega) (by omega) hqm h01 (by omega)
      · have h3c3 := three_dvd_choose3_of_nine_dvd_prod (by omega)
          (Nat.dvd_trans h9m (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have h3nd : ¬ 3 ∣ choose n j := fun hc => hno' 3 isPrime_three (by decide) ⟨h3c3, hc⟩
        have h01 : 9 ∣ j ∨ 9 ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (p := 3) (e := 2) isPrime_three (by omega) (by omega)
            (by simpa using h9m) h3nd
        exact contra_4j_add1_eq (by decide) (by decide) (by omega) h9m h01 (by omega)
      · have h5m : 5 ∣ n - 1 := Nat.dvd_trans ⟨5, by decide⟩ h25m
        have h5c3 := prime_ge5_dvd_choose3 isPrime_five (by decide) (by omega)
          (Nat.dvd_trans h5m (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have h5nd : ¬ 5 ∣ choose n j := fun hc => hno' 5 isPrime_five (by decide) ⟨h5c3, hc⟩
        have h01 : 25 ∣ j ∨ 25 ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (p := 5) (e := 2) isPrime_five (by omega) (by omega)
            (by simpa using h25m) h5nd
        exact contra_4j_add1_eq (by decide) (by decide) (by omega) h25m h01 (by omega)
    · -- t = 1: j = p^e + 1, 4j = (n - 1) + 3.
      rcases hdiv_n1 (n - 1) rfl (by omega) (by omega) with ⟨d, hd5, hdm, h01⟩
      exact contra_4j_eq_add3 hd5 (by omega) hdm h01 (by omega)
    · -- t = 2: j = p^e + 2, 4j = (n - 1) + 7, avoid {3, 7} via q >= 5 (q != 7) or 9 | m or 49 | m.
      rcases odd_ge29_prime_ne7_or_9_or_49 hm_ge29 (by omega) with ⟨q, hq, hq5, hqne7, hqm⟩ | h9m | h49m
      · have hqc3 := prime_ge5_dvd_choose3 hq hq5 (by omega)
          (Nat.dvd_trans hqm (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have hqnd : ¬ q ∣ choose n j := fun hc => hno' q hq (by omega) ⟨hqc3, hc⟩
        have h01 : q ∣ j ∨ q ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (e := 1) hq (by omega) (by omega)
            (by simpa using hqm) hqnd
        exact contra_4j_eq_add7 hq5 hqne7 (by omega) hqm h01 (by omega)
      · have h3c3 := three_dvd_choose3_of_nine_dvd_prod (by omega)
          (Nat.dvd_trans h9m (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have h3nd : ¬ 3 ∣ choose n j := fun hc => hno' 3 isPrime_three (by decide) ⟨h3c3, hc⟩
        have h01 : 9 ∣ j ∨ 9 ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (p := 3) (e := 2) isPrime_three (by omega) (by omega)
            (by simpa using h9m) h3nd
        exact contra_4j_eq_add7 (by decide) (by decide) (by omega) h9m h01 (by omega)
      · have h7m : 7 ∣ n - 1 := Nat.dvd_trans ⟨7, by decide⟩ h49m
        have h7c3 := prime_ge5_dvd_choose3 isPrime_seven (by decide) (by omega)
          (Nat.dvd_trans h7m (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _)))
        have h7nd : ¬ 7 ∣ choose n j := fun hc => hno' 7 isPrime_seven (by decide) ⟨h7c3, hc⟩
        have h01 : 49 ∣ j ∨ 49 ∣ j - 1 := by
          simpa using prime_pow_dvd_j_01_of_dvd_n_sub1 (p := 7) (e := 2) isPrime_seven (by omega) (by omega)
            (by simpa using h49m) h7nd
        exact contra_4j_eq_add7 (by decide) (by decide) (by omega) h49m h01 (by omega)
    · -- c = 2, t = 0: j = 2 * p^e, 2j + 1 = n - 1.
      rcases hdiv_n1 (n - 1) rfl (by omega) (by omega) with ⟨d, hd5, hdm, h01⟩
      rcases h01 with h0 | h1
      · have := Nat.le_of_dvd (by decide : 0 < 1) (dvd_const_of_kx_add_eq (k := 2) hdm h0 (by omega)); omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) (dvd_const_of_kx_add_eq (k := 2) hdm h1 (by omega)); omega
    · -- c = 2, t = 1: j = 2 * p^e + 1, 2j = n.
      rcases hdiv_n1 (n - 1) rfl (by omega) (by omega) with ⟨d, hd5, hdm, h01⟩
      exact contra_2j_eq_n (by omega) (by omega) (by omega) hdm h01

end Erdos699K4

/-! ### Axiom audit -/

#print axioms Erdos699K4.erdos699_three_k4_prime_pow
