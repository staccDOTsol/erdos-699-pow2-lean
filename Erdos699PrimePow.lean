/-
Erdos #699 (index i = 3, general odd prime-power families):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Theorem: For ALL primes p >= 3, ALL e >= 1 with (p >= 5 \/ e >= 2),
ALL r in {0, 1, 2}, and ALL 4 <= j <= (p^e + r) / 2, there exists a
prime q >= 3 dividing both choose (p^e + r) 3 and choose (p^e + r) j.

Proof: Pure elementary absorption identities (zero Kummer/Lucas, zero Mathlib):
  - p^e | n     and p \nmid C(n, j)  ==>  p^e | j
  - p^e | n - 1 and p \nmid C(n, j)  ==>  p^e | j  \/  p^e | j - 1
  - p^e | n - 2 and p \nmid C(n, j)  ==>  p^e | j  \/  p^e | j - 1  \/  p^e | j - 2
For j <= (p^e + r) / 2 < p^e (since 4 <= j forces p^e >= 7), every branch
contradicts 2 <= t < p^e.
-/

namespace Erdos699PrimePow

/-! ### Section 1: Binomial coefficients & absorption identities -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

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

/-! ### Section 2: Minimal prime and coprimality theory (zero Mathlib) -/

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

/-- If `p` is prime and `p` does not divide `a`, then `gcd(p^e, a) = 1`. -/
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

/-- If `p` is prime, `p^e ∣ a * b`, and `¬ p ∣ a`, then `p^e ∣ b`. -/
theorem prime_pow_dvd_of_dvd_mul_right {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ a) : p ^ e ∣ b :=
  Nat.Coprime.dvd_of_dvd_mul_left (gcd_prime_pow_eq_one hp hnd) h

/-- If `p` is prime, `p^e ∣ a * b`, and `¬ p ∣ b`, then `p^e ∣ a`. -/
theorem prime_pow_dvd_of_dvd_mul_left {p e a b : Nat} (hp : IsPrime p)
    (h : p ^ e ∣ a * b) (hnd : ¬ p ∣ b) : p ^ e ∣ a :=
  Nat.Coprime.dvd_of_dvd_mul_right (gcd_prime_pow_eq_one hp hnd) h

/-- If `p` is odd prime and `p ∣ j`, then `¬ p ∣ j - 1` and `¬ p ∣ j - 2`. -/
theorem not_dvd_sub1_of_dvd {p j : Nat} (hp : IsPrime p) (hj : 1 <= j) (h : p ∣ j) :
    ¬ p ∣ j - 1 := by
  intro h1
  have hdiff : p ∣ j - (j - 1) := Nat.dvd_sub h h1
  have heq : j - (j - 1) = 1 := by omega
  rw [heq] at hdiff
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiff
  have := hp.1
  omega

theorem not_dvd_sub2_of_dvd {p j : Nat} (hp3 : 3 <= p)
    (hj : 2 <= j) (h : p ∣ j) : ¬ p ∣ j - 2 := by
  intro h2
  have hdiff : p ∣ j - (j - 2) := Nat.dvd_sub h h2
  have heq : j - (j - 2) = 2 := by omega
  rw [heq] at hdiff
  have := Nat.le_of_dvd (by decide : 0 < 2) hdiff
  omega

/-! ### Section 3: Prime-power absorption lemmas -/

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

/-- If `9 ∣ n * (n - 1) * (n - 2)` and `n >= 2`, then `3 ∣ choose n 3`. -/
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

/-- If `p` is prime, `p^e ∣ n`, and `¬ p ∣ choose n j`, then `p^e ∣ j`. -/
theorem prime_pow_dvd_j_of_dvd_n {n j p e : Nat} (hp : IsPrime p)
    (hn : 1 <= n) (hj : 1 <= j) (hpn : p ^ e ∣ n) (hnd : ¬ p ∣ choose n j) :
    p ^ e ∣ j := by
  have h1 : j * choose n j = n * choose (n - 1) (j - 1) := by
    rw [show n = (n - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
    exact succ_mul_choose (n - 1) (j - 1)
  have hd : p ^ e ∣ j * choose n j := by
    rw [h1]; exact Nat.dvd_trans hpn (Nat.dvd_mul_right n _)
  exact prime_pow_dvd_of_dvd_mul_left hp hd hnd

/-- If `p` is prime, `p^e ∣ n - 1`, and `¬ p ∣ choose n j`, then `p^e ∣ j` or `p^e ∣ j - 1`. -/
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

/-- If `p` is odd prime (`p >= 3`), `p^e ∣ n - 2`, and `¬ p ∣ choose n j`,
    then `p^e ∣ j`, `p^e ∣ j - 1`, or `p^e ∣ j - 2`. -/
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

/-! ### Section 4: Main Theorems (all odd prime powers `p^e`, `r in {0, 1, 2}`) -/

/-- **General Theorem (Erdos #699, `i = 3`, `k = 1` odd prime-power divisibility):**
    Let `p >= 3` be prime, `e >= 1` with `p >= 5 ∨ e >= 2`, and `r ∈ {0, 1, 2}`.
    If `p^e ∣ n - r` and `n < 2 * p^e`, then for ALL `4 <= j <= n / 2`,
    there exists a prime `q >= 3` dividing both `choose n 3` and `choose n j`. -/
theorem erdos699_three_prime_pow_dvd {n j p e r : Nat}
    (hp : IsPrime p) (hp3 : 3 <= p) (he : 1 <= e) (hpe : 5 <= p ∨ 2 <= e)
    (hr : r = 0 ∨ r = 1 ∨ r = 2) (hdiv : p ^ e ∣ n - r) (hlt : n < 2 * p ^ e)
    (hj_lo : 4 <= j) (hj_hi : j <= n / 2) :
    ∃ q, IsPrime q ∧ 3 <= q ∧ q ∣ choose n 3 ∧ q ∣ choose n j := by
  have hn_ge8 : 8 <= n := by omega
  have hpr_dvd_prod : p ^ e ∣ n * (n - 1) * (n - 2) := by
    rcases hr with rfl | rfl | rfl
    · have : p ^ e ∣ n := by simpa using hdiv
      exact Nat.dvd_trans this (Nat.dvd_trans (Nat.dvd_mul_right n (n - 1)) (Nat.dvd_mul_right _ _))
    · exact Nat.dvd_trans hdiv (Nat.dvd_trans (Nat.dvd_mul_left (n - 1) n) (Nat.dvd_mul_right _ _))
    · exact Nat.dvd_trans hdiv (Nat.dvd_mul_left (n - 2) (n * (n - 1)))
  have hp_dvd_prod : p ∣ n * (n - 1) * (n - 2) :=
    Nat.dvd_trans (by
      have : e = 1 + (e - 1) := by omega
      refine ⟨p ^ (e - 1), ?_⟩
      conv => lhs; rw [this, Nat.pow_add]; simp) hpr_dvd_prod
  have hpc3 : p ∣ choose n 3 := by
    rcases hpe with hp5 | he2
    · exact prime_ge5_dvd_choose3 hp hp5 (by omega) hp_dvd_prod
    · by_cases hp5 : 5 <= p
      · exact prime_ge5_dvd_choose3 hp hp5 (by omega) hp_dvd_prod
      · have hp4 : p ≠ 4 := by rintro rfl; rcases hp.2 2 (by decide) with h | h <;> omega
        have hp_eq3 : p = 3 := by omega
        subst hp_eq3
        have h9_dvd : 9 ∣ 3 ^ e := by
          have : e = 2 + (e - 2) := by omega
          refine ⟨3 ^ (e - 2), ?_⟩
          conv => lhs; rw [this, Nat.pow_add]; simp
        exact three_dvd_choose3_of_nine_dvd_prod (by omega) (Nat.dvd_trans h9_dvd hpr_dvd_prod)
  refine ⟨p, hp, hp3, hpc3, ?_⟩
  apply Classical.byContradiction
  intro hnd
  have hj_lt : j < p ^ e := by omega
  rcases hr with rfl | rfl | rfl
  · have hdivj : p ^ e ∣ j := prime_pow_dvd_j_of_dvd_n hp (by omega) (by omega) (by simpa using hdiv) hnd
    have := Nat.le_of_dvd (by omega) hdivj; omega
  · rcases prime_pow_dvd_j_01_of_dvd_n_sub1 hp (by omega) (by omega) hdiv hnd with h0 | h1
    · have := Nat.le_of_dvd (by omega) h0; omega
    · have := Nat.le_of_dvd (by omega) h1; omega
  · rcases prime_pow_dvd_j_012_of_dvd_n_sub2 hp hp3 (by omega) (by omega) hdiv hnd with h0 | h1 | h2
    · have := Nat.le_of_dvd (by omega) h0; omega
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega

/-- **Corollary (Erdos #699, `i = 3`, `n = p^e + r` for ALL odd prime powers `p^e`):**
    For ALL primes `p >= 3`, ALL `e >= 1` with `p >= 5 ∨ e >= 2`, ALL `r ∈ {0, 1, 2}`,
    and ALL `4 <= j <= (p^e + r) / 2`, there exists a prime `q >= 3` dividing both
    `choose (p^e + r) 3` and `choose (p^e + r) j`. -/
theorem erdos699_three_prime_pow_add {p e r j : Nat}
    (hp : IsPrime p) (hp3 : 3 <= p) (he : 1 <= e) (hpe : 5 <= p ∨ 2 <= e)
    (hr : r = 0 ∨ r = 1 ∨ r = 2)
    (hj_lo : 4 <= j) (hj_hi : j <= (p ^ e + r) / 2) :
    ∃ q, IsPrime q ∧ 3 <= q ∧ q ∣ choose (p ^ e + r) 3 ∧ q ∣ choose (p ^ e + r) j :=
  erdos699_three_prime_pow_dvd hp hp3 he hpe hr
    (by simp [Nat.add_sub_cancel])
    (by omega)
    hj_lo hj_hi

end Erdos699PrimePow

/-! ### Axiom audit -/

#print axioms Erdos699PrimePow.erdos699_three_prime_pow_dvd
#print axioms Erdos699PrimePow.erdos699_three_prime_pow_add
