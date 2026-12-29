/-
Erdos Problem #699 (UNIFYING ALL i >= 2, ALL m >= 1 prime-power reduction):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorem:
1. `erdos699_gen_i_gen_m_reduction`:
   For ALL `i >= 2`, ALL `m >= 1`, ALL primes `p > i`, ALL `e >= 1`, ALL `r < i`,
   and ALL `i < j <= (m * p^e + r) / 2`:
     `p | choose (m * p^e + r) i`
     AND
     `(p | choose (m * p^e + r) j
       OR exists c t, 1 <= c /\ 2 * c <= m /\ t <= r /\ j = c * p^e + t)`.

   Notice this single theorem unifies ALL `m >= 1` (`k = 1, 2, 3, 4, ...`) AND ALL `i >= 2`:
   - For `m = 1`: `1 <= c` and `2 * c <= 1` is impossible, so `p | gcd(C(n,i), C(n,j))`
     unconditionally! (Immediate corollary `erdos699_gen_i_m1_cor`.)
   - For `m = 2`: forces `c = 1`, i.e., `j = p^e + t` (`t <= r / 2`).
   - For `m = 3`: forces `c = 1`, i.e., `j = p^e + t` (`t <= r`).
   - For general `m`: reduces checking all `n / 2` values of `j` to at most
     `floor(m / 2) * (r + 1)` exact points `j = c * p^e + t`.

2. `erdos699_gen_i_m1_cor`:
   Unconditional corollary for `m = 1` (`n = p^e + r`, `p > i`, `r < i`, `i < j <= n / 2`).

3. `erdos699_gen_i_gen_m_witness`:
   Exact witness-based closing theorem: for ANY `(i, m, p, e, r, j)` in range,
   if `j = c * p^e + t` (`1 <= c, 2 * c <= m, t <= r`) and there exists a prime
   `q > i` and `s < i` with `q | n - s` and `q ∤ (c * p^e + t - u)` for all `u <= s`,
   then `exists q, IsPrime q /\ i < q /\ q | gcd(choose n i, choose n j)`.

Zero Kummer/Lucas, zero Mathlib, zero `Std` imports, zero `sorry`,
zero `native_decide`, standard axioms only.

Author: @staccoverflow
-/

import Init

namespace Erdos699GenIGenM

/-- Primality predicate (standalone, zero Mathlib). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Descending factorial: `descFact n m = n * (n - 1) * ... * (n - m + 1)`. -/
def descFact : Nat → Nat → Nat
  | _, 0 => 1
  | n, m + 1 => n * descFact (n - 1) m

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

theorem choose_mul_eq (n j : Nat) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    choose n j * j = n * choose (n - 1) (j - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + n' = n' + 1 by omega, show 1 + j' = j' + 1 by omega]
  exact (add_one_mul_choose_eq n' j').symm

/-- Iterated descending-factorial absorption identity. -/
theorem choose_mul_descFact (n k m : Nat) (hmn : m ≤ n) (hmk : m ≤ k) :
    choose n k * descFact k m = descFact n m * choose (n - m) (k - m) := by
  induction m generalizing n k with
  | zero =>
      simp [descFact]
  | succ m ih =>
      have h1 := choose_mul_eq n k (by omega) (by omega)
      have h2 := ih (n - 1) (k - 1) (by omega) (by omega)
      simp only [descFact]
      calc
        choose n k * (k * descFact (k - 1) m)
            = (choose n k * k) * descFact (k - 1) m := by rw [Nat.mul_assoc]
        _ = (n * choose (n - 1) (k - 1)) * descFact (k - 1) m := by rw [h1]
        _ = n * (choose (n - 1) (k - 1) * descFact (k - 1) m) := by rw [Nat.mul_assoc]
        _ = n * (descFact (n - 1) m * choose (n - 1 - m) (k - 1 - m)) := by rw [h2]
        _ = n * descFact (n - 1) m * choose (n - (m + 1)) (k - (m + 1)) := by
            rw [Nat.mul_assoc, show n - 1 - m = n - (m + 1) by omega,
              show k - 1 - m = k - (m + 1) by omega]

theorem descFact_self (n : Nat) : descFact n n = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [descFact, fact, Nat.add_sub_cancel, ih]

theorem dvd_of_cop_left {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ b * c) : a ∣ c :=
  Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem dvd_of_cop_right {a b c : Nat} (hc : Nat.gcd a b = 1) (hd : a ∣ c * b) : a ∣ c := by
  rw [Nat.mul_comm] at hd
  exact Nat.Coprime.dvd_of_dvd_mul_left hc hd

theorem gcd_prime_eq_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | heq
  · exact h1
  · exfalso; apply hnd; rw [← heq]; exact Nat.gcd_dvd_right p a

theorem gcd_pow_eq_one {p e a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.gcd (p ^ e) a = 1 :=
  Nat.Coprime.pow_left e (gcd_prime_eq_one hp hnd)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_of_cop_left (gcd_prime_eq_one hp ha) hd)

theorem dvd_pow_of_pos (p e : Nat) (he : 1 ≤ e) : p ∣ p ^ e := by
  cases e with
  | zero => omega
  | succ e' =>
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left p _

theorem gcd_fact_eq_one {p i : Nat} (hp : IsPrime p) (hpi : i < p) :
    Nat.gcd p (fact i) = 1 := by
  induction i with
  | zero => exact Nat.gcd_one_right p
  | succ i ih =>
      simp only [fact]
      have hnd : ¬ p ∣ i + 1 := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact Nat.Coprime.mul_right (gcd_prime_eq_one hp hnd) (ih (by omega))

theorem dvd_descFact_of_lt {n m t : Nat} (ht : t < m) (hmn : m ≤ n) :
    n - t ∣ descFact n m := by
  induction m generalizing n t with
  | zero => omega
  | succ m ih =>
      simp only [descFact]
      cases t with
      | zero =>
          simp only [Nat.sub_zero]
          exact Nat.dvd_mul_right n _
      | succ t' =>
          have h := ih (n := n - 1) (t := t') (by omega) (by omega)
          rw [show n - 1 - t' = n - (t' + 1) by omega] at h
          exact Nat.dvd_mul_left_of_dvd h n

theorem prime_dvd_choose_of_dvd_sub {n i s q : Nat} (hq : IsPrime q) (hqi : i < q)
    (hsi : s < i) (hin : i ≤ n) (hd : q ∣ n - s) :
    q ∣ choose n i := by
  have habs := choose_mul_descFact n i i hin (Nat.le_refl i)
  rw [descFact_self, Nat.sub_self, choose_zero_right, Nat.mul_one] at habs
  have hq_desc : q ∣ descFact n i := Nat.dvd_trans hd (dvd_descFact_of_lt hsi hin)
  rw [← habs] at hq_desc
  exact dvd_of_cop_right (gcd_fact_eq_one hq hqi) hq_desc

theorem exists_sub_dvd_of_dvd_descFact {q k m : Nat} (hq : IsPrime q)
    (hmk : m ≤ k) (hd : q ∣ descFact k m) :
    ∃ t : Nat, t < m ∧ q ∣ k - t := by
  induction m generalizing k with
  | zero =>
      simp [descFact] at hd
      have := hq.1; omega
  | succ m ih =>
      simp only [descFact] at hd
      rcases prime_dvd_mul hq hd with h0 | hrest
      · exact ⟨0, by omega, by simpa using h0⟩
      · obtain ⟨t, htm, hdt⟩ := ih (k := k - 1) (by omega) hrest
        exact ⟨t + 1, by omega, by rwa [show k - 1 - t = k - (t + 1) by omega] at hdt⟩

theorem gcd_descFact_eq_one {q k m : Nat}
    (h : ∀ t : Nat, t < m → Nat.gcd q (k - t) = 1) :
    Nat.gcd q (descFact k m) = 1 := by
  induction m generalizing k with
  | zero => exact Nat.gcd_one_right q
  | succ m ih =>
      simp only [descFact]
      have h0 : Nat.gcd q k = 1 := by simpa using h 0 (by omega)
      have hrest : Nat.gcd q (descFact (k - 1) m) = 1 := by
        apply ih
        intro t ht
        have := h (t + 1) (by omega)
        rwa [show k - 1 - t = k - (t + 1) by omega]
      exact Nat.Coprime.mul_right h0 hrest

theorem pow_dvd_sub_of_dvd_descFact {p e k m t0 : Nat} (hp : IsPrime p) (hpm : m ≤ p)
    (hmk : m ≤ k) (ht0 : t0 < m) (hp0 : p ∣ k - t0) (hd : p ^ e ∣ descFact k m) :
    p ^ e ∣ k - t0 := by
  induction m generalizing k t0 with
  | zero => omega
  | succ m ih =>
      simp only [descFact] at hd
      cases t0 with
      | zero =>
          simp only [Nat.sub_zero] at hp0 ⊢
          have hcop_rest : Nat.gcd (p ^ e) (descFact (k - 1) m) = 1 := by
            apply Nat.Coprime.pow_left e
            apply gcd_descFact_eq_one
            intro t ht
            apply gcd_prime_eq_one hp
            intro hpt
            have hsub : p ∣ k - (k - 1 - t) := Nat.dvd_sub hp0 hpt
            have hval : k - (k - 1 - t) = t + 1 := by omega
            rw [hval] at hsub
            have := Nat.le_of_dvd (by omega) hsub
            omega
          exact dvd_of_cop_right hcop_rest hd
      | succ t' =>
          have hnd0 : ¬ p ∣ k := by
            intro h0
            have hsub : p ∣ k - (k - (t' + 1)) := Nat.dvd_sub h0 hp0
            have hval : k - (k - (t' + 1)) = t' + 1 := by omega
            rw [hval] at hsub
            have := Nat.le_of_dvd (by omega) hsub
            omega
          have hcop0 := gcd_pow_eq_one (e := e) hp hnd0
          have hrest : p ^ e ∣ descFact (k - 1) m := dvd_of_cop_left hcop0 hd
          have hp0' : p ∣ (k - 1) - t' := by
            rwa [show k - 1 - t' = k - (t' + 1) by omega]
          have hres := ih (k := k - 1) (t0 := t') (by omega) (by omega) (by omega) hp0' hrest
          rwa [show k - 1 - t' = k - (t' + 1) by omega] at hres

/-- Theorem 1 (unifying ALL `i >= 2`, ALL `m >= 1` prime-power reduction):
For ALL `i >= 2`, `m >= 1`, primes `p > i`, `e >= 1`, `r < i`, and `i < j <= (m * p^e + r) / 2`:
`p | choose n i` AND (`p | choose n j` OR `exists c t, 1 <= c /\ 2 * c <= m /\ t <= r /\ j = c * p^e + t`). -/
theorem erdos699_gen_i_gen_m_reduction (i m p e r j : Nat)
    (_hi : 2 ≤ i) (hm : 1 ≤ m) (hp : IsPrime p) (hpi : i < p) (he : 1 ≤ e) (hr : r < i)
    (hij : i < j) (hjn : j ≤ (m * p ^ e + r) / 2) :
    p ∣ choose (m * p ^ e + r) i ∧
      (p ∣ choose (m * p ^ e + r) j ∨
        ∃ c t : Nat, 1 ≤ c ∧ 2 * c ≤ m ∧ t ≤ r ∧ j = c * p ^ e + t) := by
  let pe := p ^ e
  let n := m * pe + r
  have hpe_ge_p : p ≤ pe := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    rwa [Nat.pow_one] at h1
  have hm_pe : pe ≤ m * pe := by
    calc pe = 1 * pe := by rw [Nat.one_mul]
      _ ≤ m * pe := Nat.mul_le_mul_right pe hm
  have hin : i ≤ n := by dsimp [n]; omega
  -- Part 1: p | choose n i
  have hp_ci : p ∣ choose n i := by
    have hp_nr : p ∣ n - r := by
      rw [show n - r = m * pe by dsimp [n]; omega]
      exact Nat.dvd_mul_left_of_dvd (dvd_pow_of_pos p e he) m
    exact prime_dvd_choose_of_dvd_sub hp hpi hr hin hp_nr
  -- Part 2: either p | choose n j, or j = c * pe + t with 1 <= c, 2 * c <= m, t <= r
  refine ⟨hp_ci, ?_⟩
  by_cases hpcj : p ∣ choose n j
  · exact Or.inl hpcj
  · right
    have hcop_pe : Nat.gcd pe (choose n j) = 1 := gcd_pow_eq_one hp hpcj
    have habs := choose_mul_descFact n j (r + 1) (by omega) (by omega)
    have hpe_desc_n : pe ∣ descFact n (r + 1) := by
      have hpe_nr : pe ∣ n - r := by
        rw [show n - r = m * pe by dsimp [n]; omega]
        exact Nat.dvd_mul_left pe m
      exact Nat.dvd_trans hpe_nr (dvd_descFact_of_lt (by omega) (by omega))
    have hpe_desc_j : pe ∣ descFact j (r + 1) := by
      have hd : pe ∣ choose n j * descFact j (r + 1) := by
        rw [habs]; exact Nat.dvd_mul_right_of_dvd hpe_desc_n _
      exact dvd_of_cop_left hcop_pe hd
    have hp_desc_j : p ∣ descFact j (r + 1) :=
      Nat.dvd_trans (dvd_pow_of_pos p e he) hpe_desc_j
    obtain ⟨t, ht_lt, hpt⟩ := exists_sub_dvd_of_dvd_descFact hp (by omega) hp_desc_j
    have hpe_jt : pe ∣ j - t :=
      pow_dvd_sub_of_dvd_descFact hp (by omega) (by omega) ht_lt hpt hpe_desc_j
    obtain ⟨c, hc⟩ := hpe_jt
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hc; omega
      · exact h
    have h2c_le : 2 * c ≤ m := by
      by_cases hgt : m + 1 ≤ 2 * c
      · have h1 : (m + 1) * pe ≤ (2 * c) * pe := Nat.mul_le_mul_right pe hgt
        have h2 : (m + 1) * pe = m * pe + pe := Nat.succ_mul m pe
        have h3 : (2 * c) * pe = 2 * (pe * c) := by
          rw [Nat.mul_assoc, Nat.mul_comm c pe]
        rw [h2, h3, ← hc] at h1
        have h4 : 2 * (j - t) ≤ 2 * j := Nat.mul_le_mul_left 2 (by omega)
        dsimp only [pe] at h1 h4 hjn hpe_ge_p
        omega
      · omega
    exact ⟨c, t, hc1, h2c_le, by omega, by rw [Nat.mul_comm c pe, ← hc]; omega⟩

/-- Corollary 2 (unconditional `m = 1` for ALL `i >= 2`, `p > i`, `e >= 1`, `r < i`). -/
theorem erdos699_gen_i_m1_cor (i p e r j : Nat)
    (hi : 2 ≤ i) (hp : IsPrime p) (hpi : i < p) (he : 1 ≤ e) (hr : r < i)
    (hij : i < j) (hjn : j ≤ (p ^ e + r) / 2) :
    ∃ q : Nat, IsPrime q ∧ i < q ∧
      q ∣ Nat.gcd (choose (p ^ e + r) i) (choose (p ^ e + r) j) := by
  have h := erdos699_gen_i_gen_m_reduction i 1 p e r j hi (by decide) hp hpi he hr hij
    (by simpa [Nat.one_mul] using hjn)
  simp only [Nat.one_mul] at h
  rcases h.2 with hpcj | ⟨c, _, hc1, h2c, _, _⟩
  · exact ⟨p, hp, hpi, Nat.dvd_gcd h.1 hpcj⟩
  · omega

/-- Theorem 3 (exact witness-based closing theorem for ALL `i >= 2`, ALL `m >= 1`). -/
theorem erdos699_gen_i_gen_m_witness (n i j s q : Nat)
    (hin : i ≤ n) (_hjn : j ≤ n) (hsi : s < i) (hsj : s < j)
    (hq : IsPrime q) (hqi : i < q) (hq_ns : q ∣ n - s)
    (hnot : ∀ u : Nat, u ≤ s → ¬ q ∣ j - u) :
    q ∣ Nat.gcd (choose n i) (choose n j) := by
  have hq_ci : q ∣ choose n i := prime_dvd_choose_of_dvd_sub hq hqi hsi hin hq_ns
  have habs := choose_mul_descFact n j (s + 1) (by omega) (by omega)
  have hq_desc_n : q ∣ descFact n (s + 1) :=
    Nat.dvd_trans hq_ns (dvd_descFact_of_lt (by omega) (by omega))
  have hcop_desc_j : Nat.gcd q (descFact j (s + 1)) = 1 := by
    apply gcd_descFact_eq_one
    intro u hu
    exact gcd_prime_eq_one hq (hnot u (by omega))
  have hq_prod : q ∣ choose n j * descFact j (s + 1) := by
    rw [habs]; exact Nat.dvd_mul_right_of_dvd hq_desc_n _
  exact Nat.dvd_gcd hq_ci (dvd_of_cop_right hcop_desc_j hq_prod)

#print axioms erdos699_gen_i_gen_m_reduction
#print axioms erdos699_gen_i_m1_cor
#print axioms erdos699_gen_i_gen_m_witness

end Erdos699GenIGenM
