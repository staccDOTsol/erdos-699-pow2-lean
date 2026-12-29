/-
Erdos Problem #699: Unconditional general theorems in standalone Lean 4.

Zero Mathlib (`import Init` only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Main theorems:
1. `erdos699_coprime_fact`:
   For ALL `n, i, j` with `1 <= i`, `i < j`, `j <= n / 2`, and `Nat.gcd n (fact i) = 1`,
   there exists a prime `p > i` dividing `Nat.gcd (Nat.choose n i) (Nat.choose n j)`.
   (This establishes the stronger Erdos-Szekeres `p > i` statement on every
   residue class coprime to `i!`, e.g. for `i = 3`, all `n = 1, 5 (mod 6)`;
   for `i = 4`, all `n = 1, 5 (mod 6)`; for `i = 5`, all `gcd(n, 30) = 1`.)

2. `erdos699_three_pow2_add3`:
   For ALL `e >= 3` and `3 < j <= (2^e + 3) / 2`, there exists a prime `p > 3`
   dividing `Nat.gcd (Nat.choose (2^e + 3) 3) (Nat.choose (2^e + 3) j)`.

3. `erdos699_three_pow2_sub1`:
   For ALL `e >= 3` and `3 < j <= (2^e - 1) / 2`, there exists a prime `p >= 3`
   dividing `Nat.gcd (Nat.choose (2^e - 1) 3) (Nat.choose (2^e - 1) j)`.

Together with `Erdos699Pow2.lean` (`n = 2^e + 1` and `n = 2^e + 2`), this closes
Erdos #699 (`i = 3`) for the infinite families `2^e - 1`, `2^e + 1`, `2^e + 2`,
and `2^e + 3` for all `e >= 3`, plus the general `p > i` theorem whenever
`gcd(n, i!) = 1`.

Author: @staccoverflow
-/

import Init

namespace Erdos699General

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Every `d` with `1 <= d <= n` divides `fact n`. -/
theorem dvd_fact_of_le {d n : Nat} (hd1 : 1 ≤ d) (hdn : d ≤ n) : d ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [fact]
      rcases Nat.lt_or_eq_of_le hdn with hlt | rfl
      · exact Nat.dvd_mul_left_of_dvd (ih (Nat.le_of_lt_succ hlt)) (n + 1)
      · exact Nat.dvd_mul_right (n + 1) (fact n)

/-- Every `m >= 2` has a prime divisor. -/
theorem exists_prime_dvd {m : Nat} (hm : 2 ≤ m) : ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  have aux : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro hn
        by_cases hpr : ∀ d : Nat, d ∣ n → d = 1 ∨ d = n
        · exact ⟨n, ⟨hn, hpr⟩, Nat.dvd_refl n⟩
        · have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
            by_cases h0 : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
            · exact h0
            · exfalso; apply hpr; intro d hd
              by_cases h1 : d = 1
              · exact Or.inl h1
              · by_cases h2 : d = n
                · exact Or.inr h2
                · exact False.elim (h0 ⟨d, hd, h1, h2⟩)
          obtain ⟨d, hdn, hd1, hdn_ne⟩ := hex
          have hd_pos : 0 < d := by
            rcases Nat.eq_zero_or_pos d with rfl | h
            · obtain ⟨c, hc⟩ := hdn; simp at hc; omega
            · exact h
          have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
          have hd2 : 2 ≤ d := by omega
          have hd_lt : d < n := by omega
          obtain ⟨p, hp, hpd⟩ := ih d hd_lt hd2
          exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
  exact aux m hm

/-- Coprimality of `a` and `b` implies `a` and `b` share no common prime divisor. -/
theorem not_dvd_of_coprime {a b p : Nat} (hcop : Nat.gcd a b = 1) (hp : IsPrime p)
    (hpa : p ∣ a) : ¬ p ∣ b := by
  intro hpb
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  rw [hcop] at hpg
  have hle := Nat.le_of_dvd Nat.one_pos hpg
  have hp2 := hp.1
  omega

/-- If `a` divides `b * c` and `gcd a b = 1`, then `a` divides `c`. -/
theorem dvd_of_dvd_mul_left_coprime {a b c : Nat} (hcop : Nat.gcd a b = 1)
    (hdvd : a ∣ b * c) : a ∣ c := by
  -- Use Bezout identity via Nat.dvd_of_dvd_mul_left? Use Nat.Coprime.dvd_of_dvd_mul_left!
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

/-- If every prime dividing `a` does not divide `b`, then `gcd a b = 1`. -/
theorem coprime_of_no_common_prime {a b : Nat}
    (h : ∀ p : Nat, IsPrime p → p ∣ a → ¬ p ∣ b) : Nat.gcd a b = 1 := by
  rcases Nat.lt_or_ge (Nat.gcd a b) 2 with hlt | hge
  · have hpos : 0 < Nat.gcd a b := by
      rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h0 | hp
      · exfalso
        have ⟨ha0, hb0⟩ := Nat.gcd_eq_zero_iff.mp h0
        subst ha0; subst hb0
        exact h 2 ⟨by decide, by
          intro d hd
          have hle := Nat.le_of_dvd (by decide) hd
          match d with
          | 0 => obtain ⟨c, hc⟩ := hd; simp at hc
          | 1 => exact Or.inl rfl
          | 2 => exact Or.inr rfl
          | _ + 3 => omega⟩ (Nat.dvd_zero 2) (Nat.dvd_zero 2)
      · exact hp
    omega
  · obtain ⟨p, hp, hpg⟩ := exists_prime_dvd hge
    exact False.elim (h p hp (Nat.dvd_trans hpg (Nat.gcd_dvd_left a b))
                           (Nat.dvd_trans hpg (Nat.gcd_dvd_right a b)))

/-- Binomial coefficient (standalone, zero Mathlib; agrees with `Nat.choose`). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [choose, choose_zero_right, ih]
      omega

theorem add_one_mul_choose_eq (n k : Nat) :
    (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k <;> simp [choose]
  | succ n ih =>
      cases k with
      | zero =>
          simp only [choose_zero_right, Nat.zero_add, choose_one_right, Nat.mul_one]
      | succ k =>
          have ih1 := ih k
          have ih2 := ih (k + 1)
          have hrhs : choose (n + 2) (k + 2) * (k + 2)
              = choose (n + 1) (k + 1) * (k + 2) + choose (n + 1) (k + 2) * (k + 2) := by
            simp only [choose, Nat.add_mul]
          have hsplit : choose (n + 1) (k + 1) * (k + 2)
              = choose (n + 1) (k + 1) * (k + 1) + choose (n + 1) (k + 1) := by
            rw [Nat.mul_succ]
          rw [hrhs, hsplit, ← ih1, ← ih2]
          have hcomb : (n + 1) * choose n k + (n + 1) * choose n (k + 1)
              = (n + 1) * choose (n + 1) (k + 1) := by
            rw [← Nat.mul_add]; rfl
          calc
            (n + 2) * choose (n + 1) (k + 1)
                = (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
                  rw [Nat.succ_mul]
            _ = (n + 1) * choose n k + (n + 1) * choose n (k + 1) + choose (n + 1) (k + 1) := by
                  rw [hcomb]
            _ = (n + 1) * choose n k + choose (n + 1) (k + 1) + (n + 1) * choose n (k + 1) := by
                  omega

/-- Absorption identity: `choose n j * j = n * choose (n - 1) (j - 1)` for `j >= 1, n >= 1`. -/
theorem choose_mul_eq (n j : Nat) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    choose n j * j = n * choose (n - 1) (j - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : 1 + n' = n' + 1 := by omega
  have h2 : 1 + j' = j' + 1 := by omega
  rw [h1, h2]
  exact (add_one_mul_choose_eq n' j').symm

/-- Iterated absorption: `choose n j * j * (j - 1) = n * (n - 1) * choose (n - 2) (j - 2)`. -/
theorem choose_mul_two_eq (n j : Nat) (hn : 2 ≤ n) (hj : 2 ≤ j) :
    choose n j * (j * (j - 1)) = n * (n - 1) * choose (n - 2) (j - 2) := by
  have h1 := choose_mul_eq n j (by omega) (by omega)
  have h2 := choose_mul_eq (n - 1) (j - 1) (by omega) (by omega)
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hsub2 : j - 1 - 1 = j - 2 := by omega
  rw [hsub1, hsub2] at h2
  calc
    choose n j * (j * (j - 1))
        = (choose n j * j) * (j - 1) := by rw [Nat.mul_assoc]
    _ = (n * choose (n - 1) (j - 1)) * (j - 1) := by rw [h1]
    _ = n * (choose (n - 1) (j - 1) * (j - 1)) := by rw [Nat.mul_assoc]
    _ = n * ((n - 1) * choose (n - 2) (j - 2)) := by rw [h2]
    _ = n * (n - 1) * choose (n - 2) (j - 2) := by rw [Nat.mul_assoc]

/-- `n` divides `choose n i * fact i` for `1 <= i <= n`. -/
theorem dvd_choose_mul_fact (n i : Nat) (hi : 1 ≤ i) (hin : i ≤ n) :
    n ∣ choose n i * fact i := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 := choose_mul_eq n (1 + i') (by omega) (by omega)
  have hfact : fact (1 + i') = (1 + i') * fact i' := by
    rw [show 1 + i' = i' + 1 by omega]; rfl
  rw [hfact, ← Nat.mul_assoc, h1]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right n _) (fact i')

/-- Theorem 1 (general Erdos-Szekeres strengthening for Erdos #699):
For ALL `n, i, j` with `1 <= i < j <= n / 2` and `gcd n (fact i) = 1`,
there exists a prime `p > i` dividing `gcd (choose n i) (choose n j)`. -/
theorem erdos699_coprime_fact (n i j : Nat)
    (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcop : Nat.gcd n (fact i) = 1) :
    ∃ p : Nat, IsPrime p ∧ i < p ∧ p ∣ Nat.gcd (choose n i) (choose n j) := by
  have hn2 : 2 ≤ n := by omega
  have hin : i ≤ n := by omega
  have hn_dvd_ci : n ∣ choose n i := by
    have hd := dvd_choose_mul_fact n i hi hin
    rw [Nat.mul_comm] at hd
    exact dvd_of_dvd_mul_left_coprime hcop hd
  -- Check if gcd n (choose n j) > 1
  have hnot_cop : Nat.gcd n (choose n j) ≠ 1 := by
    intro hc
    have hndvd_j : n ∣ j := by
      have habs : n ∣ choose n j * j := by
        rw [choose_mul_eq n j (by omega) (by omega)]
        exact Nat.dvd_mul_right n _
      exact dvd_of_dvd_mul_left_coprime hc habs
    have hle := Nat.le_of_dvd (by omega) hndvd_j
    omega
  have hg_ge2 : 2 ≤ Nat.gcd n (choose n j) := by
    rcases Nat.eq_zero_or_pos (Nat.gcd n (choose n j)) with h0 | hpos
    · have ⟨hn0, _⟩ := Nat.gcd_eq_zero_iff.mp h0; omega
    · omega
  obtain ⟨p, hp, hpg⟩ := exists_prime_dvd hg_ge2
  have hpn : p ∣ n := Nat.dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpcj : p ∣ choose n j := Nat.dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpci : p ∣ choose n i := Nat.dvd_trans hpn hn_dvd_ci
  -- Must have p > i because if p <= i then p | fact i, contradicting gcd n (fact i) = 1
  have hp_gt : i < p := by
    by_cases hle : p ≤ i
    · have hp_fact : p ∣ fact i := dvd_fact_of_le (by have := hp.1; omega) hle
      exact False.elim (not_dvd_of_coprime hcop hp hpn hp_fact)
    · omega
  exact ⟨p, hp, hp_gt, Nat.dvd_gcd hpci hpcj⟩

/-- Helper: `2^e` mod 6 is `2` for odd `e >= 1` and `4` for even `e >= 2`. -/
theorem pow2_mod6 (e : Nat) (he : 1 ≤ e) :
    (e % 2 = 1 → 2 ^ e % 6 = 2) ∧ (e % 2 = 0 → 2 ^ e % 6 = 4) := by
  induction e with
  | zero => omega
  | succ e ih =>
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · constructor <;> intro h <;> simp at h ⊢
      · have ⟨ih1, ih2⟩ := ih hpos
        constructor
        · intro hodd
          have hev : e % 2 = 0 := by omega
          have hm := ih2 hev
          rw [Nat.pow_succ]; omega
        · intro hev
          have hodd : e % 2 = 1 := by omega
          have hm := ih1 hodd
          rw [Nat.pow_succ]; omega

/-- Theorem 2: Erdos #699 (`i = 3`, stronger `p > 3`) for ALL `n = 2^e + 3`, `e >= 3`. -/
theorem erdos699_three_pow2_add3 (e j : Nat) (he : 3 ≤ e)
    (hj : 3 < j) (hjn : j ≤ (2 ^ e + 3) / 2) :
    ∃ p : Nat, IsPrime p ∧ 3 < p ∧
      p ∣ Nat.gcd (choose (2 ^ e + 3) 3) (choose (2 ^ e + 3) j) := by
  apply erdos699_coprime_fact (2 ^ e + 3) 3 j (by decide) hj hjn
  have ⟨h1, h2⟩ := pow2_mod6 e (by omega)
  have hmod : (2 ^ e + 3) % 6 = 5 ∨ (2 ^ e + 3) % 6 = 1 := by
    by_cases ho : e % 2 = 1
    · exact Or.inl (by have := h1 ho; omega)
    · exact Or.inr (by have := h2 (by omega); omega)
  have hf3 : fact 3 = 6 := by decide
  rw [hf3]
  have hgcd : Nat.gcd (2 ^ e + 3) 6 = Nat.gcd ((2 ^ e + 3) % 6) 6 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
  rw [hgcd]
  rcases hmod with hm | hm <;> rw [hm] <;> decide

/-- Exact identity: `choose n 3 * 6 = n * (n - 1) * (n - 2)` for `n >= 3`. -/
theorem choose_three_mul6 (n : Nat) (hn : 3 ≤ n) :
    choose n 3 * 6 = n * (n - 1) * (n - 2) := by
  have h1 := choose_mul_two_eq n 3 (by omega) (by decide)
  rw [show 3 * (3 - 1) = 6 by decide, show 3 - 2 = 1 by decide, choose_one_right] at h1
  exact h1

/-- Theorem 3: Erdos #699 (`i = 3`) for ALL `n = 2^e - 1`, `e >= 3`. -/
theorem erdos699_three_pow2_sub1 (e j : Nat) (he : 3 ≤ e)
    (hj : 3 < j) (hjn : j ≤ (2 ^ e - 1) / 2) :
    ∃ p : Nat, IsPrime p ∧ 3 ≤ p ∧
      p ∣ Nat.gcd (choose (2 ^ e - 1) 3) (choose (2 ^ e - 1) j) := by
  have ⟨h1, h2⟩ := pow2_mod6 e (by omega)
  by_cases ho : e % 2 = 1
  · -- Odd e: 2^e - 1 == 1 (mod 6), so gcd(n, 6) = 1 -> immediate from Theorem 1!
    have hm := h1 ho
    have hcop : Nat.gcd (2 ^ e - 1) (fact 3) = 1 := by
      have hf3 : fact 3 = 6 := by decide
      rw [hf3, Nat.gcd_comm, Nat.gcd_rec]
      have : (2 ^ e - 1) % 6 = 1 := by omega
      rw [this]; decide
    obtain ⟨p, hp, hgt, hdvd⟩ := erdos699_coprime_fact (2 ^ e - 1) 3 j (by decide) hj hjn hcop
    exact ⟨p, hp, by omega, hdvd⟩
  · -- Even e >= 4: n = 2^e - 1 is divisible by 3, B = 2^(e-1) - 1 == 1 (mod 6)
    have hev : e % 2 = 0 := by omega
    have he4 : 4 ≤ e := by omega
    have hm := h2 hev
    let n := 2 ^ e - 1
    let m := n / 3
    let B := 2 ^ (e - 1) - 1
    have h2e_ge16 : 16 ≤ 2 ^ e := by
      have h : 2 ^ 4 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he4
      omega
    have h2e1_eq : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv => lhs; rw [show e = (e - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hB_ge7 : 7 ≤ B := by dsimp [B]; omega
    have hn_eq_3m : n = 3 * m := by
      dsimp [m, n]; omega
    have hB_eq : n - 1 = 2 * B := by
      dsimp [n, B]; omega
    -- n/3 = m divides choose n 3, and B divides choose n 3
    have hc3_eq : choose n 3 = m * B * (n - 2) := by
      have h6 := choose_three_mul6 n (by dsimp [n]; omega)
      have hr : n * (n - 1) * (n - 2) = m * B * (n - 2) * 6 := by
        rw [hB_eq, hn_eq_3m]
        calc
          3 * m * (2 * B) * (3 * m - 2) = (3 * 2) * (m * B * (3 * m - 2)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = m * B * (3 * m - 2) * 6 := by rw [Nat.mul_comm]
      rw [hr] at h6
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 6) h6
    have hm_dvd_c3 : m ∣ choose n 3 := by
      rw [hc3_eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right m B) (n - 2)
    have hB_dvd_c3 : B ∣ choose n 3 := by
      rw [hc3_eq]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left B m) (n - 2)
    -- B is odd and B == 1 (mod 3), so gcd(B, 6) = 1
    have hB_mod6 : B % 6 = 1 := by
      have ⟨ho1, _⟩ := pow2_mod6 (e - 1) (by omega)
      have h := ho1 (by omega)
      dsimp [B]; omega
    have hB_odd : B % 2 = 1 := by omega
    have hm_odd : m % 2 = 1 := by
      have : n % 2 = 1 := by dsimp [n]; omega
      omega
    -- Proof by contradiction: suppose NO prime p >= 3 divides gcd(C(n,3), C(n,j))
    by_cases hex : ∃ p : Nat, IsPrime p ∧ 3 ≤ p ∧ p ∣ Nat.gcd (choose n 3) (choose n j)
    · exact hex
    · exfalso
      -- Helper: every prime dividing an odd integer is >= 3
      have hge3_of_odd : ∀ x p : Nat, x % 2 = 1 → IsPrime p → p ∣ x → 3 ≤ p := by
        intro x p hodd hp hpx
        have hp2 : 2 ≤ p := hp.1
        by_cases h2p : p = 2
        · subst p; obtain ⟨c, hc⟩ := hpx; omega
        · omega
      -- Step 1: gcd(m, choose n j) = 1 (since m is odd and m | choose n 3)
      have hm_cop : Nat.gcd m (choose n j) = 1 := by
        apply coprime_of_no_common_prime
        intro p hp hpm hpcj
        have hp3 := hge3_of_odd m p hm_odd hp hpm
        exact hex ⟨p, hp, hp3, Nat.dvd_gcd (Nat.dvd_trans hpm hm_dvd_c3) hpcj⟩
      -- Step 2: m | j (since m | n and choose n j * j = n * choose (n-1) (j-1))
      have hm_dvd_j : m ∣ j := by
        have habs : m ∣ choose n j * j := by
          rw [choose_mul_eq n j (by dsimp [n]; omega) (by omega), hn_eq_3m]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left m 3) _
        exact dvd_of_dvd_mul_left_coprime hm_cop habs
      -- Step 3: Since 4 <= j <= n/2 = 3m/2 < 2m, we must have j = m
      have hj_eq_m : j = m := by
        obtain ⟨t, ht⟩ := hm_dvd_j
        have ht1 : 1 ≤ t := by
          rcases Nat.eq_zero_or_pos t with rfl | h
          · simp at ht; omega
          · exact h
        have ht_le1 : t ≤ 1 := by
          by_cases h2t : 2 ≤ t
          · have : 2 * m ≤ m * t := by
              rw [Nat.mul_comm 2 m]
              exact Nat.mul_le_mul_left m h2t
            omega
          · omega
        have ht_eq1 : t = 1 := by omega
        rw [ht, ht_eq1, Nat.mul_one]
      -- Step 4: gcd(B, choose n j) = 1 (since B is odd and B | choose n 3)
      have hB_cop : Nat.gcd B (choose n j) = 1 := by
        apply coprime_of_no_common_prime
        intro p hp hpB hpcj
        have hp3 := hge3_of_odd B p hB_odd hp hpB
        exact hex ⟨p, hp, hp3, Nat.dvd_gcd (Nat.dvd_trans hpB hB_dvd_c3) hpcj⟩
      -- Step 5: B | j * (j - 1) (since B | n - 1 and choose n j * j * (j-1) = n*(n-1)*choose(n-2)(j-2))
      have hB_dvd_jj : B ∣ j * (j - 1) := by
        have habs : B ∣ choose n j * (j * (j - 1)) := by
          rw [choose_mul_two_eq n j (by dsimp [n]; omega) (by omega), hB_eq]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left B 2) n) _
        exact dvd_of_dvd_mul_left_coprime hB_cop habs
      -- Step 6: Since j = m and 9 * m * (m - 1) = n * (n - 3), B | n * (n - 3)
      have hB_dvd_nn3 : B ∣ n * (n - 3) := by
        have heq9 : n * (n - 3) = 9 * (m * (m - 1)) := by
          have : n - 3 = 3 * (m - 1) := by omega
          rw [this, hn_eq_3m]
          calc
            3 * m * (3 * (m - 1)) = (3 * 3) * (m * (m - 1)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = 9 * (m * (m - 1)) := by rfl
        rw [heq9, ← hj_eq_m]
        exact Nat.dvd_mul_left_of_dvd hB_dvd_jj 9
      -- Step 7: gcd(B, n) = 1 (n = 2*B + 1) and gcd(B, n - 3) = 1 (n - 3 = 2*(B - 1), B odd)
      have hcop_Bn : Nat.gcd B n = 1 := by
        have hn_B : n = 2 * B + 1 := by omega
        rw [hn_B, Nat.gcd_rec]
        have : (2 * B + 1) % B = 1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [this]; exact Nat.gcd_one_left _
      have hcop_Bn3 : Nat.gcd B (n - 3) = 1 := by
        have hn3_B : n - 3 = 2 * (B - 1) := by omega
        rw [hn3_B]
        have hcop_2 : Nat.gcd B 2 = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec, hB_odd]
          decide
        have hcop_Bm1 : Nat.gcd B (B - 1) = 1 := by
          have hB_eq1 : B = (B - 1) + 1 := by omega
          rw [Nat.gcd_comm, Nat.gcd_rec]
          have : B % (B - 1) = 1 := by
            conv => lhs; arg 1; rw [hB_eq1]
            rw [Nat.add_comm, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [this]; exact Nat.gcd_one_left _
        exact Nat.Coprime.mul_right hcop_2 hcop_Bm1
      have hB_dvd_1 : B ∣ 1 := by
        have h1 := dvd_of_dvd_mul_left_coprime hcop_Bn hB_dvd_nn3
        have := Nat.dvd_gcd (Nat.dvd_refl B) h1
        rwa [hcop_Bn3] at this
      have := Nat.le_of_dvd Nat.one_pos hB_dvd_1
      omega

#print axioms erdos699_coprime_fact
#print axioms erdos699_three_pow2_add3
#print axioms erdos699_three_pow2_sub1

end Erdos699General
