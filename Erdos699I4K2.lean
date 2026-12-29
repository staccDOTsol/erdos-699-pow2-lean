/-
Erdos Problem #699 (i = 4, ALL k = 2 prime-power families n = 2*p^e + r):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorem:
`erdos699_four_k2_prime_pow`:
  For ALL primes `p >= 5`, `e >= 1`, ALL `r <= 3`, and ALL `5 <= j <= (2 * p^e + r) / 2`,
  there exists a prime `q >= 5` dividing `Nat.gcd (choose (2 * p^e + r) 4) (choose (2 * p^e + r) j)`.

This unconditionally closes 100% of the `k = 2` prime-power families
`n = 2 * p^e + r` (`p >= 5`, `e >= 1`, `r in {0, 1, 2, 3}`) at `i = 4`,
with zero Kummer/Lucas theorems, zero Mathlib, zero `Std` imports,
zero `sorry`, zero `native_decide`, and standard axioms only.

Proof outline:
1. Since `p >= 5` is prime, `gcd(p, 24) = 1`, so `p | choose n 4`.
2. If `not (p | choose n j)`, iterated absorption forces `p^e | j - t` for some `t <= r`.
   With `5 <= j <= (2 * p^e + r) / 2` and `r <= 3`, this forces:
   - `j = p^e` for `r = 0, 1`
   - `j in {p^e, p^e + 1}` for `r = 2, 3`
3. At each such `(r, j)`, an explicit factor `s >= 5` coprime to `6` divides
   both `choose n 4` and `choose n j`, chosen from consecutive odd factors so
   that `3` is avoided with zero casework:
   - `r = 0, j = p^e`: `s = n - 1` if `3 ∤ (n - 1)`, else `s = n - 3`.
   - `r = 1, j = p^e`: `s = n` if `3 ∤ n`, else `s = n - 2`.
   - `r = 2, j = p^e + 1`: `s = n - 1` if `3 ∤ (n - 1)`, else `s = n - 3`.
   - `r = 2, j = p^e`: `s = n - 1` if `3 ∤ (n - 1)`, else `s = (n - 3) / gcd(n - 3, 5)`.
     (When `5 | n - 3 = 2*p^e - 1`, writing `p^e = 5*u + 3` gives `s = 2*u + 1`
     and `p^e - 3 = 5*u`, so `gcd(s, u) = 1` in one line.)
   - `r = 3, j in {p^e, p^e + 1}`: `s = n = 2*p^e + 3` (never divisible by `3` since `p >= 5`).

Author: @staccoverflow
-/

import Init

namespace Erdos699I4K2

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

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

/-- Absorption identity: `choose n j * j = n * choose (n - 1) (j - 1)`. -/
theorem choose_mul_eq (n j : Nat) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    choose n j * j = n * choose (n - 1) (j - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + n' = n' + 1 by omega, show 1 + j' = j' + 1 by omega]
  exact (add_one_mul_choose_eq n' j').symm

theorem choose_mul_two_eq (n j : Nat) (hn : 2 ≤ n) (hj : 2 ≤ j) :
    choose n j * (j * (j - 1)) = n * (n - 1) * choose (n - 2) (j - 2) := by
  have h1 := choose_mul_eq n j (by omega) (by omega)
  have h2 := choose_mul_eq (n - 1) (j - 1) (by omega) (by omega)
  rw [show n - 1 - 1 = n - 2 by omega, show j - 1 - 1 = j - 2 by omega] at h2
  calc
    choose n j * (j * (j - 1))
        = (choose n j * j) * (j - 1) := by rw [Nat.mul_assoc]
    _ = (n * choose (n - 1) (j - 1)) * (j - 1) := by rw [h1]
    _ = n * (choose (n - 1) (j - 1) * (j - 1)) := by rw [Nat.mul_assoc]
    _ = n * ((n - 1) * choose (n - 2) (j - 2)) := by rw [h2]
    _ = n * (n - 1) * choose (n - 2) (j - 2) := by rw [Nat.mul_assoc]

theorem choose_mul_three_eq (n j : Nat) (hn : 3 ≤ n) (hj : 3 ≤ j) :
    choose n j * (j * (j - 1) * (j - 2)) =
      n * (n - 1) * (n - 2) * choose (n - 3) (j - 3) := by
  have h1 := choose_mul_two_eq n j (by omega) (by omega)
  have h2 := choose_mul_eq (n - 2) (j - 2) (by omega) (by omega)
  rw [show n - 2 - 1 = n - 3 by omega, show j - 2 - 1 = j - 3 by omega] at h2
  calc
    choose n j * (j * (j - 1) * (j - 2))
        = (choose n j * (j * (j - 1))) * (j - 2) := by rw [← Nat.mul_assoc]
    _ = (n * (n - 1) * choose (n - 2) (j - 2)) * (j - 2) := by rw [h1]
    _ = n * (n - 1) * (choose (n - 2) (j - 2) * (j - 2)) := by rw [Nat.mul_assoc]
    _ = n * (n - 1) * ((n - 2) * choose (n - 3) (j - 3)) := by rw [h2]
    _ = n * (n - 1) * (n - 2) * choose (n - 3) (j - 3) := by rw [← Nat.mul_assoc]

theorem choose_mul_four_eq (n j : Nat) (hn : 4 ≤ n) (hj : 4 ≤ j) :
    choose n j * (j * (j - 1) * (j - 2) * (j - 3)) =
      n * (n - 1) * (n - 2) * (n - 3) * choose (n - 4) (j - 4) := by
  have h1 := choose_mul_three_eq n j (by omega) (by omega)
  have h2 := choose_mul_eq (n - 3) (j - 3) (by omega) (by omega)
  rw [show n - 3 - 1 = n - 4 by omega, show j - 3 - 1 = j - 4 by omega] at h2
  calc
    choose n j * (j * (j - 1) * (j - 2) * (j - 3))
        = (choose n j * (j * (j - 1) * (j - 2))) * (j - 3) := by rw [← Nat.mul_assoc]
    _ = (n * (n - 1) * (n - 2) * choose (n - 3) (j - 3)) * (j - 3) := by rw [h1]
    _ = n * (n - 1) * (n - 2) * (choose (n - 3) (j - 3) * (j - 3)) := by rw [Nat.mul_assoc]
    _ = n * (n - 1) * (n - 2) * ((n - 3) * choose (n - 4) (j - 4)) := by rw [h2]
    _ = n * (n - 1) * (n - 2) * (n - 3) * choose (n - 4) (j - 4) := by rw [← Nat.mul_assoc]

theorem choose_four_mul24 (n : Nat) (hn : 4 ≤ n) :
    choose n 4 * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := choose_mul_three_eq n 4 (by omega) (by decide)
  rw [show 4 * (4 - 1) * (4 - 2) = 24 by decide, show 4 - 3 = 1 by decide, choose_one_right] at h
  exact h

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
          obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
          exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
  exact aux m hm

/-- Every integer `x >= 5` coprime to `6` has a prime divisor `q >= 5`. -/
theorem exists_prime_ge5_dvd {x : Nat} (hx5 : 5 ≤ x) (hcop6 : Nat.gcd x 6 = 1) :
    ∃ q : Nat, IsPrime q ∧ 5 ≤ q ∧ q ∣ x := by
  obtain ⟨q, hq, hqx⟩ := exists_prime_dvd (by omega : 2 ≤ x)
  have hq_not_dvd_6 : ¬ q ∣ 6 := by
    intro hd6
    have hpg : q ∣ Nat.gcd x 6 := Nat.dvd_gcd hqx hd6
    rw [hcop6] at hpg
    have := Nat.le_of_dvd Nat.one_pos hpg
    have := hq.1; omega
  have hq2 : 2 ≤ q := hq.1
  have hne2 : q ≠ 2 := fun h => hq_not_dvd_6 (by rw [h]; decide)
  have hne3 : q ≠ 3 := fun h => hq_not_dvd_6 (by rw [h]; decide)
  have hne4 : q ≠ 4 := fun h => by
    subst h; rcases hq.2 2 (by decide) with h1 | h2 <;> omega
  exact ⟨q, hq, by omega, hqx⟩

theorem gcd_pow_eq_one {p e a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd (p ^ e) a = 1 := by
  have hgp : Nat.gcd p a = 1 := by
    rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
    · exact h1
    · exfalso; apply hnd; rw [← heq]; exact Nat.gcd_dvd_right p a
  exact Nat.Coprime.pow_left e hgp

theorem dvd_of_cop_left {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem dvd_of_cop_right {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ c * b) : a ∣ c := by
  rw [Nat.mul_comm] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · have hcop : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
      · exact h1
      · exfalso; apply ha; rw [← heq]; exact Nat.gcd_dvd_right p a
    exact Or.inr (dvd_of_cop_left hcop hd)

theorem dvd_pow_of_pos (p e : Nat) (he : 1 ≤ e) : p ∣ p ^ e := by
  cases e with
  | zero => omega
  | succ e' =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left p _

theorem gcd_six_eq_one {x : Nat} (hodd : x % 2 = 1) (hn3 : x % 3 ≠ 0) :
    Nat.gcd x 6 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have hm : x % 6 = 1 ∨ x % 6 = 5 := by omega
  rcases hm with h | h <;> rw [h] <;> decide

theorem gcd_24_eq_one_of_prime_ge5 {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) :
    Nat.gcd p 24 = 1 := by
  have hodd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
    · omega
  have hn3 : p % 3 ≠ 0 := by
    intro h3
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
  have hcop6 : Nat.gcd p 6 = 1 := gcd_six_eq_one hodd hn3
  have hcop2 : Nat.gcd p 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, hodd]; decide
  have hcop4 : Nat.gcd p 4 = 1 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]; exact Nat.Coprime.mul_right hcop2 hcop2
  have : (24 : Nat) = 4 * 6 := rfl
  rw [this]; exact Nat.Coprime.mul_right hcop4 hcop6

theorem dvd_choose4_of_cop6 {n s : Nat} (hn : 4 ≤ n) (hcop6 : Nat.gcd s 6 = 1)
    (hs_dvd : s ∣ n * (n - 1) * (n - 2) * (n - 3)) :
    s ∣ choose n 4 := by
  have hcop2 : Nat.gcd s 2 = 1 := by
    have hg : Nat.gcd s 2 ∣ Nat.gcd s 6 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left s 2) (Nat.dvd_trans (Nat.gcd_dvd_right s 2) (by decide : 2 ∣ 6))
    rw [hcop6] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hcop4 : Nat.gcd s 4 = 1 := by
    have : (4 : Nat) = 2 * 2 := rfl
    rw [this]; exact Nat.Coprime.mul_right hcop2 hcop2
  have hcop24 : Nat.gcd s 24 = 1 := by
    have : (24 : Nat) = 4 * 6 := rfl
    rw [this]; exact Nat.Coprime.mul_right hcop4 hcop6
  rw [← choose_four_mul24 n hn] at hs_dvd
  exact dvd_of_cop_right hcop24 hs_dvd

/-- Helper: if `x` is coprime to `6`, `2 * k = x + d` with `d in {1, 3}`, then `gcd(x, k) = 1`. -/
theorem gcd_eq_one_of_two_mul_sub {x k d : Nat} (hodd : x % 2 = 1) (hn3 : x % 3 ≠ 0)
    (hd : d = 1 ∨ d = 3) (heq : 2 * k = x + d ∨ x = 2 * k + d) :
    Nat.gcd x k = 1 := by
  have hgd_dvd_d : Nat.gcd x k ∣ d := by
    have hgx : Nat.gcd x k ∣ x := Nat.gcd_dvd_left _ _
    have hgk : Nat.gcd x k ∣ k := Nat.gcd_dvd_right _ _
    have hg2k : Nat.gcd x k ∣ 2 * k := Nat.dvd_mul_left_of_dvd hgk 2
    rcases heq with h | h
    · have hsub := Nat.dvd_sub hg2k hgx
      have : 2 * k - x = d := by omega
      rwa [this] at hsub
    · have hsub := Nat.dvd_sub hgx hg2k
      have : x - 2 * k = d := by omega
      rwa [this] at hsub
  have hgx : Nat.gcd x k ∣ x := Nat.gcd_dvd_left _ _
  have hcop3 : Nat.gcd x 3 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    have : x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with hm | hm <;> rw [hm] <;> decide
  rcases hd with rfl | rfl
  · exact Nat.eq_one_of_dvd_one hgd_dvd_d
  · have := Nat.dvd_gcd hgx hgd_dvd_d
    rw [hcop3] at this
    exact Nat.eq_one_of_dvd_one this

/-- Helper: `gcd(2*k + 1, k) = 1`. -/
theorem gcd_two_mul_add_one_self (k : Nat) : Nat.gcd (2 * k + 1) k = 1 := by
  cases k with
  | zero => decide
  | succ k' =>
      cases k' with
      | zero => decide
      | succ k'' =>
          rw [Nat.gcd_comm, Nat.gcd_rec]
          have h1 : (2 * (k'' + 2) + 1) % (k'' + 2) = 1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]; exact Nat.gcd_one_left _

/-- Helper: if `x` is coprime to `6`, `s = x`, `x >= 5`, and `x` divides both
`n*(n-1)*(n-2)*(n-3)` and `choose n j`, we immediately get a prime `q >= 5`. -/
theorem finish_with_cop6 {n j x : Nat} (hn : 4 ≤ n) (hx5 : 5 ≤ x)
    (hodd : x % 2 = 1) (hn3 : x % 3 ≠ 0)
    (hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3))
    (hx_cj : x ∣ choose n j) :
    ∃ q : Nat, IsPrime q ∧ 5 ≤ q ∧ q ∣ Nat.gcd (choose n 4) (choose n j) := by
  have hcop6 := gcd_six_eq_one hodd hn3
  have hc4 := dvd_choose4_of_cop6 hn hcop6 hx_c4
  obtain ⟨q, hq, hq5, hqx⟩ := exists_prime_ge5_dvd hx5 hcop6
  exact ⟨q, hq, hq5, Nat.dvd_gcd (Nat.dvd_trans hqx hc4) (Nat.dvd_trans hqx hx_cj)⟩

/-- Helper: for `p >= 5`, `p ∣ j * (j - 1) * (j - 2) * (j - 3)` and `p^e ∣ prod`
forces `p^e ∣ j - t` for some `t <= 3`. -/
theorem pow_dvd_one_of_four {p e j : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hd : p ^ e ∣ j * (j - 1) * (j - 2) * (j - 3)) (hj4 : 4 ≤ j) :
    p ^ e ∣ j ∨ p ^ e ∣ j - 1 ∨ p ^ e ∣ j - 2 ∨ p ^ e ∣ j - 3 := by
  have hnot_diff : ∀ a b : Nat, b ≤ a → 1 ≤ a - b → a - b ≤ 3 → p ∣ a → ¬ p ∣ b := by
    intro a b hba hlo hhi ha hb
    have hsub : p ∣ a - b := Nat.dvd_sub ha hb
    have := Nat.le_of_dvd (by omega) hsub
    omega
  have hp_prod : p ∣ j * (j - 1) * (j - 2) * (j - 3) :=
    Nat.dvd_trans (dvd_pow_of_pos p e he) hd
  rcases prime_dvd_mul hp hp_prod with h012 | h3
  · rcases prime_dvd_mul hp h012 with h01 | h2
    · rcases prime_dvd_mul hp h01 with h0 | h1
      · have c1 := gcd_pow_eq_one (e := e) hp (hnot_diff j (j - 1) (by omega) (by omega) (by omega) h0)
        have c2 := gcd_pow_eq_one (e := e) hp (hnot_diff j (j - 2) (by omega) (by omega) (by omega) h0)
        have c3 := gcd_pow_eq_one (e := e) hp (hnot_diff j (j - 3) (by omega) (by omega) (by omega) h0)
        exact Or.inl (dvd_of_cop_right c1 (dvd_of_cop_right c2 (dvd_of_cop_right c3 hd)))
      · have c0 := gcd_pow_eq_one (e := e) hp (fun h0 => hnot_diff j (j - 1) (by omega) (by omega) (by omega) h0 h1)
        have c2 := gcd_pow_eq_one (e := e) hp (hnot_diff (j - 1) (j - 2) (by omega) (by omega) (by omega) h1)
        have c3 := gcd_pow_eq_one (e := e) hp (hnot_diff (j - 1) (j - 3) (by omega) (by omega) (by omega) h1)
        have h01' : p ^ e ∣ j * (j - 1) := dvd_of_cop_right c2 (dvd_of_cop_right c3 hd)
        exact Or.inr (Or.inl (dvd_of_cop_left c0 h01'))
    · have c0 := gcd_pow_eq_one (e := e) hp (fun h0 => hnot_diff j (j - 2) (by omega) (by omega) (by omega) h0 h2)
      have c1 := gcd_pow_eq_one (e := e) hp (fun h1 => hnot_diff (j - 1) (j - 2) (by omega) (by omega) (by omega) h1 h2)
      have c3 := gcd_pow_eq_one (e := e) hp (hnot_diff (j - 2) (j - 3) (by omega) (by omega) (by omega) h2)
      have h012' : p ^ e ∣ j * (j - 1) * (j - 2) := dvd_of_cop_right c3 hd
      have h12' : p ^ e ∣ (j - 1) * (j - 2) := by
        rw [Nat.mul_assoc] at h012'
        exact dvd_of_cop_left c0 h012'
      exact Or.inr (Or.inr (Or.inl (dvd_of_cop_left c1 h12')))
  · have c0 := gcd_pow_eq_one (e := e) hp (fun h0 => hnot_diff j (j - 3) (by omega) (by omega) (by omega) h0 h3)
    have c1 := gcd_pow_eq_one (e := e) hp (fun h1 => hnot_diff (j - 1) (j - 3) (by omega) (by omega) (by omega) h1 h3)
    have c2 := gcd_pow_eq_one (e := e) hp (fun h2 => hnot_diff (j - 2) (j - 3) (by omega) (by omega) (by omega) h2 h3)
    have h123 : p ^ e ∣ (j - 1) * (j - 2) * (j - 3) := by
      have : j * (j - 1) * (j - 2) * (j - 3) = j * ((j - 1) * (j - 2) * (j - 3)) := by
        simp only [Nat.mul_assoc]
      rw [this] at hd
      exact dvd_of_cop_left c0 hd
    have h23 : p ^ e ∣ (j - 2) * (j - 3) := by
      have : (j - 1) * (j - 2) * (j - 3) = (j - 1) * ((j - 2) * (j - 3)) := by rw [Nat.mul_assoc]
      rw [this] at h123
      exact dvd_of_cop_left c1 h123
    exact Or.inr (Or.inr (Or.inr (dvd_of_cop_left c2 h23)))

/-- Main theorem: Erdos #699 (`i = 4`, ALL `k = 2` prime-power families `n = 2 * p^e + r`). -/
theorem erdos699_four_k2_prime_pow (p e r j : Nat)
    (hp : IsPrime p) (hp5 : 5 ≤ p) (he : 1 ≤ e) (hr : r ≤ 3)
    (hj5 : 5 ≤ j) (hjn : j ≤ (2 * p ^ e + r) / 2) :
    ∃ q : Nat, IsPrime q ∧ 5 ≤ q ∧
      q ∣ Nat.gcd (choose (2 * p ^ e + r) 4) (choose (2 * p ^ e + r) j) := by
  let pe := p ^ e
  let n := 2 * pe + r
  have hpe5 : 5 ≤ pe := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    rw [Nat.pow_one] at h1
    exact Nat.le_trans hp5 h1
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  -- Step 1: p | choose n 4 (since gcd(p, 24) = 1 and p | n - r).
  have hp_c4 : p ∣ choose n 4 := by
    have hcop24 := gcd_24_eq_one_of_prime_ge5 hp hp5
    have hp_nr : p ∣ n - r := by
      rw [show n - r = 2 * pe by dsimp [n]; omega]
      exact Nat.dvd_mul_left_of_dvd (dvd_pow_of_pos p e he) 2
    have hp_rhs : p ∣ n * (n - 1) * (n - 2) * (n - 3) := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · simp at hp_nr
        exact Nat.dvd_mul_right_of_dvd
          (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hp_nr (n - 1)) (n - 2)) (n - 3)
      · exact Nat.dvd_mul_right_of_dvd
          (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hp_nr n) (n - 2)) (n - 3)
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hp_nr (n * (n - 1))) (n - 3)
      · exact Nat.dvd_mul_left_of_dvd hp_nr (n * (n - 1) * (n - 2))
    rw [← choose_four_mul24 n hn4] at hp_rhs
    exact dvd_of_cop_right hcop24 hp_rhs
  -- Step 2: if p | choose n j, done immediately with q = p.
  by_cases hpcj : p ∣ choose n j
  · exact ⟨p, hp, hp5, Nat.dvd_gcd hp_c4 hpcj⟩
  · -- Step 3: absorption forces j = pe (r = 0, 1) or j in {pe, pe + 1} (r = 2, 3).
    have hcop_pe : Nat.gcd pe (choose n j) = 1 := gcd_pow_eq_one hp hpcj
    have hpe_bound : ∀ t : Nat, t ≤ r → pe ∣ j - t → j - t = pe := by
      intro t ht hdt
      obtain ⟨c, hc⟩ := hdt
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        · simp at hc; omega
        · exact h
      have hc_le1 : c ≤ 1 := by
        by_cases h2 : 2 ≤ c
        · have hmul : 2 * pe ≤ pe * c := by
            rw [Nat.mul_comm 2 pe]; exact Nat.mul_le_mul_left pe h2
          dsimp only [pe] at hmul hc
          omega
        · omega
      rw [hc, show c = 1 by omega, Nat.mul_one]
    have hj_cases : (r = 0 ∧ j = pe) ∨ (r = 1 ∧ j = pe) ∨
        (r = 2 ∧ (j = pe ∨ j = pe + 1)) ∨ (r = 3 ∧ (j = pe ∨ j = pe + 1)) := by
      have habs : pe ∣ choose n j * (j * (j - 1) * (j - 2) * (j - 3)) := by
        rw [choose_mul_four_eq n j hn4 (by omega)]
        have hp_nr : pe ∣ n - r := by
          rw [show n - r = 2 * pe by dsimp [n]; omega]; exact Nat.dvd_mul_left pe 2
        have hnr_rhs : pe ∣ n * (n - 1) * (n - 2) * (n - 3) := by
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
          · simp at hp_nr
            exact Nat.dvd_mul_right_of_dvd
              (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd hp_nr (n - 1)) (n - 2)) (n - 3)
          · exact Nat.dvd_mul_right_of_dvd
              (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hp_nr n) (n - 2)) (n - 3)
          · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hp_nr (n * (n - 1))) (n - 3)
          · exact Nat.dvd_mul_left_of_dvd hp_nr (n * (n - 1) * (n - 2))
        exact Nat.dvd_mul_right_of_dvd hnr_rhs _
      have hpe_four := pow_dvd_one_of_four hp hp5 he (dvd_of_cop_left hcop_pe habs) (by omega)
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · -- r = 0: directly use 1-step absorption
        have habs1 : pe ∣ choose n j * j := by
          rw [choose_mul_eq n j (by omega) (by omega), show n = 2 * pe by dsimp [n]]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left pe 2) _
        have := hpe_bound 0 (by decide) (by simpa using dvd_of_cop_left hcop_pe habs1)
        exact Or.inl ⟨rfl, by omega⟩
      · -- r = 1: 2-step absorption
        have habs2 : pe ∣ choose n j * (j * (j - 1)) := by
          rw [choose_mul_two_eq n j (by omega) (by omega), show n - 1 = 2 * pe by dsimp [n]]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left pe 2) n) _
        have hd2 : pe ∣ j * (j - 1) := dvd_of_cop_left hcop_pe habs2
        have hp_dvd2 : p ∣ j * (j - 1) := Nat.dvd_trans (dvd_pow_of_pos p e he) hd2
        rcases prime_dvd_mul hp hp_dvd2 with h0 | h1
        · have hnd1 : ¬ p ∣ j - 1 := fun hd1 => by
            have := Nat.le_of_dvd Nat.one_pos (by have := Nat.dvd_sub h0 hd1; rwa [show j - (j - 1) = 1 by omega] at this)
            omega
          have := hpe_bound 0 (by decide) (by simpa using dvd_of_cop_right (gcd_pow_eq_one hp hnd1) hd2)
          exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · have hnd0 : ¬ p ∣ j := fun hd0 => by
            have := Nat.le_of_dvd Nat.one_pos (by have := Nat.dvd_sub hd0 h1; rwa [show j - (j - 1) = 1 by omega] at this)
            omega
          have := hpe_bound 1 (by decide) (dvd_of_cop_left (gcd_pow_eq_one hp hnd0) hd2)
          omega
      · -- r = 2: 3-step absorption
        have habs3 : pe ∣ choose n j * (j * (j - 1) * (j - 2)) := by
          rw [choose_mul_three_eq n j (by omega) (by omega), show n - 2 = 2 * pe by dsimp [n]; omega]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left pe 2) (n * (n - 1))) _
        have hd3 : pe ∣ j * (j - 1) * (j - 2) := dvd_of_cop_left hcop_pe habs3
        have hp_dvd3 : p ∣ j * (j - 1) * (j - 2) := Nat.dvd_trans (dvd_pow_of_pos p e he) hd3
        have hnd : ∀ a b : Nat, b ≤ a → 1 ≤ a - b → a - b ≤ 2 → p ∣ a → ¬ p ∣ b := by
          intro a b hba hlo hhi ha hb
          have := Nat.le_of_dvd (by omega) (Nat.dvd_sub ha hb); omega
        rcases prime_dvd_mul hp hp_dvd3 with h01 | h2
        · rcases prime_dvd_mul hp h01 with h0 | h1
          · have c1 := gcd_pow_eq_one (e := e) hp (hnd j (j - 1) (by omega) (by omega) (by omega) h0)
            have c2 := gcd_pow_eq_one (e := e) hp (hnd j (j - 2) (by omega) (by omega) (by omega) h0)
            have := hpe_bound 0 (by decide) (by simpa using dvd_of_cop_right c1 (dvd_of_cop_right c2 hd3))
            exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl (by omega)⟩))
          · have c0 := gcd_pow_eq_one (e := e) hp (fun h0 => hnd j (j - 1) (by omega) (by omega) (by omega) h0 h1)
            have c2 := gcd_pow_eq_one (e := e) hp (hnd (j - 1) (j - 2) (by omega) (by omega) (by omega) h1)
            have := hpe_bound 1 (by decide) (dvd_of_cop_left c0 (dvd_of_cop_right c2 hd3))
            exact Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩))
        · have c0 := gcd_pow_eq_one (e := e) hp (fun h0 => hnd j (j - 2) (by omega) (by omega) (by omega) h0 h2)
          have c1 := gcd_pow_eq_one (e := e) hp (fun h1 => hnd (j - 1) (j - 2) (by omega) (by omega) (by omega) h1 h2)
          have h12 : pe ∣ (j - 1) * (j - 2) := by
            rw [Nat.mul_assoc] at hd3; exact dvd_of_cop_left c0 hd3
          have := hpe_bound 2 (by decide) (dvd_of_cop_left c1 h12)
          omega
      · -- r = 3: 4-step absorption already computed in hpe_four
        rcases hpe_four with hd0 | hd1 | hd2 | hd3
        · have := hpe_bound 0 (by decide) (by simpa using hd0)
          exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl (by omega)⟩))
        · have := hpe_bound 1 (by decide) hd1
          exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩))
        · have := hpe_bound 2 (by decide) hd2; omega
        · have := hpe_bound 3 (by decide) hd3; omega
    -- Step 4: verify each concrete (r, j) case with consecutive-odd 3-avoidance.
    rcases hj_cases with ⟨rfl, hj_eq⟩ | ⟨rfl, hj_eq⟩ | ⟨rfl, hj_or⟩ | ⟨rfl, hj_or⟩
    · -- Case r = 0, n = 2*pe, j = pe
      by_cases h3 : (n - 1) % 3 ≠ 0
      · let x := n - 1
        have hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x n) (n - 2)) (n - 3)
        have habs : x ∣ choose n pe * (pe * (pe - 1)) := by
          rw [hj_eq] at *
          rw [choose_mul_two_eq n pe (by omega) (by omega)]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x n) _
        have hc0 : Nat.gcd x pe = 1 :=
          gcd_eq_one_of_two_mul_sub (by dsimp [x, n]; omega) h3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
        have hc1 : Nat.gcd x (pe - 1) = 1 :=
          gcd_eq_one_of_two_mul_sub (by dsimp [x, n]; omega) h3 (Or.inl rfl) (Or.inr (by dsimp [x, n]; omega))
        have hx_cj : x ∣ choose n j := by
          rw [hj_eq]; exact dvd_of_cop_right (Nat.Coprime.mul_right hc0 hc1) habs
        exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) (by dsimp [x, n]; omega) h3 hx_c4 hx_cj
      · let x := n - 3
        have hx_n3 : x % 3 ≠ 0 := by dsimp [x] at *; omega
        have hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_left x (n * (n - 1) * (n - 2))
        have habs : x ∣ choose n pe * (pe * (pe - 1) * (pe - 2) * (pe - 3)) := by
          rw [choose_mul_four_eq n pe hn4 (by omega)]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x (n * (n - 1) * (n - 2))) _
        have hodd : x % 2 = 1 := by dsimp [x, n]; omega
        have hc0 : Nat.gcd x pe = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inr rfl) (Or.inl (by dsimp [x, n]; omega))
        have hc1 : Nat.gcd x (pe - 1) = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
        have hc2 : Nat.gcd x (pe - 2) = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inl rfl) (Or.inr (by dsimp [x, n]; omega))
        have hc3 : Nat.gcd x (pe - 3) = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inr rfl) (Or.inr (by dsimp [x, n]; omega))
        have hcop_all := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right hc0 hc1) hc2) hc3
        have hx_cj : x ∣ choose n j := by
          rw [hj_eq]; exact dvd_of_cop_right hcop_all habs
        exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) hodd hx_n3 hx_c4 hx_cj
    · -- Case r = 1, n = 2*pe + 1, j = pe
      by_cases h3 : n % 3 ≠ 0
      · have hx_c4 : n ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right n (n - 1)) (n - 2)) (n - 3)
        have habs : n ∣ choose n pe * pe := by
          rw [choose_mul_eq n pe (by omega) (by omega)]
          exact Nat.dvd_mul_right n _
        have hc0 : Nat.gcd n pe = 1 :=
          gcd_eq_one_of_two_mul_sub (d := 1) (by dsimp [n]; omega) h3 (Or.inl rfl) (Or.inr (by dsimp [n]))
        have hx_cj : n ∣ choose n j := by rw [hj_eq]; exact dvd_of_cop_right hc0 habs
        exact finish_with_cop6 hn4 (by dsimp [n]; omega) (by dsimp [n]; omega) h3 hx_c4 hx_cj
      · let x := n - 2
        have hx_n3 : x % 3 ≠ 0 := by dsimp [x] at *; omega
        have hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x (n * (n - 1))) (n - 3)
        have habs : x ∣ choose n pe * (pe * (pe - 1) * (pe - 2)) := by
          rw [choose_mul_three_eq n pe (by omega) (by omega)]
          exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x (n * (n - 1))) _
        have hodd : x % 2 = 1 := by dsimp [x, n]; omega
        have hc0 : Nat.gcd x pe = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
        have hc1 : Nat.gcd x (pe - 1) = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inl rfl) (Or.inr (by dsimp [x, n]; omega))
        have hc2 : Nat.gcd x (pe - 2) = 1 :=
          gcd_eq_one_of_two_mul_sub hodd hx_n3 (Or.inr rfl) (Or.inr (by dsimp [x, n]; omega))
        have hcop_all := Nat.Coprime.mul_right (Nat.Coprime.mul_right hc0 hc1) hc2
        have hx_cj : x ∣ choose n j := by rw [hj_eq]; exact dvd_of_cop_right hcop_all habs
        exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) hodd hx_n3 hx_c4 hx_cj
    · -- Case r = 2, n = 2*pe + 2, j in {pe, pe + 1}
      by_cases h3 : (n - 1) % 3 ≠ 0
      · let x := n - 1
        have hodd : x % 2 = 1 := by dsimp [x, n]; omega
        have hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x n) (n - 2)) (n - 3)
        have hx_cj : x ∣ choose n j := by
          have habs : x ∣ choose n j * (j * (j - 1)) := by
            rw [choose_mul_two_eq n j (by omega) (by omega)]
            exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x n) _
          rcases hj_or with hj_eq | hj_eq
          · rw [hj_eq] at habs ⊢
            have hc0 := gcd_eq_one_of_two_mul_sub (k := pe) (d := 1) hodd h3 (Or.inl rfl) (Or.inr (by dsimp [x, n]))
            have hc1 := gcd_eq_one_of_two_mul_sub (k := pe - 1) (d := 3) hodd h3 (Or.inr rfl) (Or.inr (by dsimp [x, n]; omega))
            exact dvd_of_cop_right (Nat.Coprime.mul_right hc0 hc1) habs
          · rw [hj_eq] at habs ⊢
            have hc0 := gcd_eq_one_of_two_mul_sub (k := pe + 1) (d := 1) hodd h3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
            have hc1 := gcd_eq_one_of_two_mul_sub (k := pe) (d := 1) hodd h3 (Or.inl rfl) (Or.inr (by dsimp [x, n]))
            rw [show pe + 1 - 1 = pe by omega] at habs
            exact dvd_of_cop_right (Nat.Coprime.mul_right hc0 hc1) habs
        exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) hodd h3 hx_c4 hx_cj
      · -- Subcase 3 | (n - 1), so 3 ∤ x := n - 3 = 2*pe - 1
        let x := n - 3
        have hodd : x % 2 = 1 := by dsimp [x, n]; omega
        have hx_n3 : x % 3 ≠ 0 := by dsimp [x] at *; omega
        have hx_c4 : x ∣ n * (n - 1) * (n - 2) * (n - 3) :=
          Nat.dvd_mul_left x (n * (n - 1) * (n - 2))
        rcases hj_or with hj_eq | hj_eq
        · -- j = pe: divide x by 5 if 5 | x
          have habs : x ∣ choose n pe * (pe * (pe - 1) * (pe - 2) * (pe - 3)) := by
            rw [choose_mul_four_eq n pe hn4 (by omega)]
            exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x (n * (n - 1) * (n - 2))) _
          have hc0 := gcd_eq_one_of_two_mul_sub (k := pe) (d := 1) hodd hx_n3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
          have hc1 := gcd_eq_one_of_two_mul_sub (k := pe - 1) (d := 1) hodd hx_n3 (Or.inl rfl) (Or.inr (by dsimp [x, n]; omega))
          have hc2 := gcd_eq_one_of_two_mul_sub (k := pe - 2) (d := 3) hodd hx_n3 (Or.inr rfl) (Or.inr (by dsimp [x, n]; omega))
          have habs' : x ∣ choose n pe * (pe - 3) := by
            have hrearr : choose n pe * (pe * (pe - 1) * (pe - 2) * (pe - 3)) =
                (choose n pe * (pe - 3)) * (pe * (pe - 1) * (pe - 2)) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            rw [hrearr] at habs
            exact dvd_of_cop_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right hc0 hc1) hc2) habs
          by_cases h5x : x % 5 = 0
          · -- x = 2*pe - 1 = 5*(2*u + 1), pe - 3 = 5*u, s = 2*u + 1 >= 5
            let u := (pe - 3) / 5
            have hpe_ge13 : 13 ≤ pe := by
              have hne5 : pe ≠ 5 := by intro h; dsimp [x, n] at h3 h5x; omega
              have hne7 : pe ≠ 7 := by intro h; dsimp [x, n] at h3 h5x; omega
              have hne11 : pe ≠ 11 := by intro h; dsimp [x, n] at h3 h5x; omega
              dsimp [x, n] at h3 h5x; omega
            have hpm3 : pe - 3 = 5 * u := by dsimp [u, x, n] at h5x ⊢; omega
            have hx_eq : x = 5 * (2 * u + 1) := by dsimp [u, x, n] at h5x ⊢; omega
            let s := 2 * u + 1
            have hs_ge5 : 5 ≤ s := by dsimp [s, u]; omega
            have hs_odd : s % 2 = 1 := by dsimp [s]; omega
            have hs_n3 : s % 3 ≠ 0 := by
              intro hs3
              have : x % 3 = 0 := by rw [hx_eq]; omega
              exact hx_n3 this
            have hs_c4 : s ∣ n * (n - 1) * (n - 2) * (n - 3) :=
              Nat.dvd_trans ⟨5, by rw [Nat.mul_comm]; exact hx_eq⟩ hx_c4
            have hs_cj : s ∣ choose n j := by
              rw [hj_eq]
              rw [hx_eq, hpm3] at habs'
              obtain ⟨c, hc⟩ := habs'
              have hmul : 5 * (choose n pe * u) = 5 * (s * c) := by
                calc
                  5 * (choose n pe * u) = choose n pe * (5 * u) := by simp only [Nat.mul_left_comm]
                  _ = 5 * s * c := hc
                  _ = 5 * (s * c) := by rw [Nat.mul_assoc]
              have hd_u : s ∣ choose n pe * u :=
                ⟨c, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hmul⟩
              have hcop_u : Nat.gcd s u = 1 := gcd_two_mul_add_one_self u
              exact dvd_of_cop_right hcop_u hd_u
            exact finish_with_cop6 hn4 hs_ge5 hs_odd hs_n3 hs_c4 hs_cj
          · -- 5 ∤ x: gcd(x, pe - 3) = 1 directly!
            have hcop5 : Nat.gcd x 5 = 1 := by
              rw [Nat.gcd_comm, Nat.gcd_rec]
              have : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
              rcases this with hm | hm | hm | hm <;> rw [hm] <;> decide
            have hcop_pm3 : Nat.gcd x (pe - 3) = 1 := by
              have hgd5 : Nat.gcd x (pe - 3) ∣ 5 := by
                have hgx : Nat.gcd x (pe - 3) ∣ x := Nat.gcd_dvd_left _ _
                have hg2p : Nat.gcd x (pe - 3) ∣ 2 * (pe - 3) :=
                  Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) 2
                have hsub := Nat.dvd_sub hgx hg2p
                rwa [show x - 2 * (pe - 3) = 5 by dsimp [x, n]; omega] at hsub
              have := Nat.dvd_gcd (Nat.gcd_dvd_left x (pe - 3)) hgd5
              rw [hcop5] at this
              exact Nat.eq_one_of_dvd_one this
            have hx_cj : x ∣ choose n j := by rw [hj_eq]; exact dvd_of_cop_right hcop_pm3 habs'
            exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) hodd hx_n3 hx_c4 hx_cj
        · -- j = pe + 1: x = n - 3 divides choose n (pe + 1) directly
          have habs : x ∣ choose n (pe + 1) * ((pe + 1) * pe * (pe - 1) * (pe - 2)) := by
            have h := choose_mul_four_eq n (pe + 1) hn4 (by omega)
            simp only [show pe + 1 - 1 = pe by omega, show pe + 1 - 2 = pe - 1 by omega,
              show pe + 1 - 3 = pe - 2 by omega] at h
            rw [h]
            exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left x (n * (n - 1) * (n - 2))) _
          have hc0 := gcd_eq_one_of_two_mul_sub (k := pe + 1) (d := 3) hodd hx_n3 (Or.inr rfl) (Or.inl (by dsimp [x, n]; omega))
          have hc1 := gcd_eq_one_of_two_mul_sub (k := pe) (d := 1) hodd hx_n3 (Or.inl rfl) (Or.inl (by dsimp [x, n]; omega))
          have hc2 := gcd_eq_one_of_two_mul_sub (k := pe - 1) (d := 1) hodd hx_n3 (Or.inl rfl) (Or.inr (by dsimp [x, n]; omega))
          have hc3 := gcd_eq_one_of_two_mul_sub (k := pe - 2) (d := 3) hodd hx_n3 (Or.inr rfl) (Or.inr (by dsimp [x, n]; omega))
          have hcop_all := Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right hc0 hc1) hc2) hc3
          have hx_cj : x ∣ choose n j := by rw [hj_eq]; exact dvd_of_cop_right hcop_all habs
          exact finish_with_cop6 hn4 (by dsimp [x, n]; omega) hodd hx_n3 hx_c4 hx_cj
    · -- Case r = 3, n = 2*pe + 3: NEVER divisible by 3 since p >= 5!
      have hodd : n % 2 = 1 := by dsimp [n]; omega
      have hn3 : n % 3 ≠ 0 := by
        intro h3
        have h3pe : 3 ∣ pe := by
          have : pe % 3 = 0 := by dsimp [n] at h3; omega
          exact Nat.dvd_of_mod_eq_zero this
        have h3p : 3 ∣ p := by
          have aux : ∀ k : Nat, 3 ∣ p ^ k → 3 ∣ p := by
            intro k hk
            induction k with
            | zero => simp at hk
            | succ k ih =>
                rw [Nat.pow_succ] at hk
                have hp3 : IsPrime 3 := ⟨by decide, by
                  intro d hd
                  have := Nat.le_of_dvd (by decide) hd
                  match d with
                  | 0 => obtain ⟨c, hc⟩ := hd; simp at hc
                  | 1 => exact Or.inl rfl
                  | 2 => omega
                  | 3 => exact Or.inr rfl
                  | _ + 4 => omega⟩
                rcases prime_dvd_mul hp3 hk with h1 | h2
                · exact ih h1
                · exact h2
          exact aux e h3pe
        rcases hp.2 3 h3p with h | h <;> omega
      have hx_c4 : n ∣ n * (n - 1) * (n - 2) * (n - 3) :=
        Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right n (n - 1)) (n - 2)) (n - 3)
      have hx_cj : n ∣ choose n j := by
        have habs : n ∣ choose n j * j := by
          rw [choose_mul_eq n j (by omega) (by omega)]
          exact Nat.dvd_mul_right n _
        rcases hj_or with hj_eq | hj_eq
        · rw [hj_eq] at habs ⊢
          have hc0 := gcd_eq_one_of_two_mul_sub (d := 3) hodd hn3 (Or.inr rfl) (Or.inr (by dsimp [n]))
          exact dvd_of_cop_right hc0 habs
        · rw [hj_eq] at habs ⊢
          have hc0 := gcd_eq_one_of_two_mul_sub (k := pe + 1) (d := 1) hodd hn3 (Or.inl rfl) (Or.inr (by dsimp [n]; omega))
          exact dvd_of_cop_right hc0 habs
      exact finish_with_cop6 hn4 (by dsimp [n]; omega) hodd hn3 hx_c4 hx_cj

#print axioms erdos699_four_k2_prime_pow

end Erdos699I4K2
