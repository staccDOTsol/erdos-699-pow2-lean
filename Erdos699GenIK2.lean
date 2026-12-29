/-
Erdos Problem #699 (ALL i >= 2, k = 2 prime-power families n = 2*p^e + r):
Standalone zero-Mathlib Lean 4.37.1 proof.

Main theorems:
1. `erdos699_gen_i_k2_reduction`:
   For ALL `i >= 2`, ALL primes `p > i`, ALL `e >= 1`, ALL `r < i`,
   and ALL `i < j <= (2 * p^e + r) / 2`:
   `p | choose (2 * p^e + r) i` AND
   `(p | choose (2 * p^e + r) j  OR  exists t <= r / 2, j = p^e + t)`.

2. `erdos699_gen_i_k2_r0`:
   For ALL `i >= 2`, ALL primes `p > i`, ALL `e >= 1`, ALL `i < j <= p^e`:
   if there exist odd `s` (`1 <= s < i`) and prime `q > i` dividing `2 * p^e - s`,
   then `exists q, IsPrime q /\ i < q /\ q | Nat.gcd (choose (2 * p^e) i) (choose (2 * p^e) j)`.

3. `erdos699_gen_i_k2_r1`:
   For ALL `i >= 2`, ALL primes `p > i`, ALL `e >= 1`, ALL `i < j <= p^e`:
   if there exist even `s` (`s < i`) and prime `q > i` dividing `2 * p^e + 1 - s`,
   then `exists q, IsPrime q /\ i < q /\ q | Nat.gcd (choose (2 * p^e + 1) i) (choose (2 * p^e + 1) j)`.

Proof method:
- Iterated descending-factorial absorption:
  `choose n k * descFact k m = descFact n m * choose (n - m) (k - m)`.
- For `p > i`, `p` divides at most one of `m <= i` consecutive integers,
  forcing `p^e | j - t` for some `t <= r`, hence `j = p^e + t` with `t <= r / 2`.
- At `j = p^e` (`r = 0` with odd `s < i`, or `r = 1` with even `s < i`),
  for any prime `q > i` dividing `2 * p^e + r - s` and any `0 <= t < s`,
  `2 * (p^e - t) - (2 * p^e + r - s) = s - r - 2 * t`, which is odd (nonzero!)
  and satisfies `|s - r - 2 * t| <= i < q`, so `gcd(q, p^e - t) = 1`.
  Thus `q | choose n p^e` and `q | choose n i`.

Zero Kummer/Lucas, zero Mathlib, zero `Std` imports, zero `sorry`,
zero `native_decide`, standard axioms only.

Author: @staccoverflow
-/

import Init

namespace Erdos699GenIK2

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

/-- Every prime `p > i` is coprime to `fact i`. -/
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

/-- For `t < m <= n`, `n - t` divides `descFact n m`. -/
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

/-- If `q` is prime, `q > i`, and `q | n - s` for some `s < i`, then `q | choose n i`. -/
theorem prime_dvd_choose_of_dvd_sub {n i s q : Nat} (hq : IsPrime q) (hqi : i < q)
    (hsi : s < i) (hin : i ≤ n) (hd : q ∣ n - s) :
    q ∣ choose n i := by
  have habs := choose_mul_descFact n i i hin (Nat.le_refl i)
  rw [descFact_self, Nat.sub_self, choose_zero_right, Nat.mul_one] at habs
  have hq_desc : q ∣ descFact n i := Nat.dvd_trans hd (dvd_descFact_of_lt hsi hin)
  rw [← habs] at hq_desc
  exact dvd_of_cop_right (gcd_fact_eq_one hq hqi) hq_desc

/-- If `q` is prime, `q | descFact k m`, then `exists t < m, q | k - t`. -/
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

/-- If `q` is prime and `gcd(q, k - t) = 1` for all `t < m`, then `gcd(q, descFact k m) = 1`. -/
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

/-- If `p` is prime, `p >= m`, `p | k - t0` (`t0 < m`), and `p^e | descFact k m`,
then `p^e | k - t0`. -/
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

/-- Theorem 1: Universal `k = 2` reduction for ALL `i >= 2`, `p > i`, `e >= 1`, `r < i`. -/
theorem erdos699_gen_i_k2_reduction (i p e r j : Nat)
    (hi : 2 ≤ i) (hp : IsPrime p) (hpi : i < p) (he : 1 ≤ e) (hr : r < i)
    (hij : i < j) (hjn : j ≤ (2 * p ^ e + r) / 2) :
    p ∣ choose (2 * p ^ e + r) i ∧
      (p ∣ choose (2 * p ^ e + r) j ∨ ∃ t : Nat, t ≤ r / 2 ∧ j = p ^ e + t) := by
  let pe := p ^ e
  let n := 2 * pe + r
  have hpe_ge_p : p ≤ pe := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    rwa [Nat.pow_one] at h1
  have hin : i ≤ n := by dsimp [n]; omega
  -- Part 1: p | choose n i
  have hp_ci : p ∣ choose n i := by
    have hp_nr : p ∣ n - r := by
      rw [show n - r = 2 * pe by dsimp [n]; omega]
      exact Nat.dvd_mul_left_of_dvd (dvd_pow_of_pos p e he) 2
    exact prime_dvd_choose_of_dvd_sub hp hpi hr hin hp_nr
  -- Part 2: either p | choose n j, or j = pe + t for some t <= r / 2
  refine ⟨hp_ci, ?_⟩
  by_cases hpcj : p ∣ choose n j
  · exact Or.inl hpcj
  · right
    have hcop_pe : Nat.gcd pe (choose n j) = 1 := gcd_pow_eq_one hp hpcj
    have habs := choose_mul_descFact n j (r + 1) (by dsimp [n]; omega) (by omega)
    have hpe_desc_n : pe ∣ descFact n (r + 1) := by
      have hpe_nr : pe ∣ n - r := by
        rw [show n - r = 2 * pe by dsimp [n]; omega]
        exact Nat.dvd_mul_left pe 2
      exact Nat.dvd_trans hpe_nr (dvd_descFact_of_lt (by omega) (by dsimp [n]; omega))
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
    have hc_le1 : c ≤ 1 := by
      by_cases h2 : 2 ≤ c
      · have hmul : 2 * pe ≤ pe * c := by
          rw [Nat.mul_comm 2 pe]; exact Nat.mul_le_mul_left pe h2
        dsimp only [pe] at hmul hc
        omega
      · omega
    have hjt_eq : j - t = pe := by rw [hc, show c = 1 by omega, Nat.mul_one]
    exact ⟨t, by omega, by omega⟩

/-- Helper: for `q` prime, `q > i`, `r in {0, 1}`, `s < i` with `s % 2 != r`,
and `q | 2 * pe + r - s`, we have `q | choose (2 * pe + r) pe`. -/
theorem prime_dvd_choose_mid_r01 {i pe r s q : Nat}
    (hq : IsPrime q) (hqi : i < q) (hr : r ≤ 1) (hsi : s < i)
    (hpar : s % 2 ≠ r) (hs_le : s ≤ 2 * pe + r) (hpe_ge : i ≤ pe)
    (hq_dvd : q ∣ 2 * pe + r - s) :
    q ∣ choose (2 * pe + r) pe := by
  let n := 2 * pe + r
  have habs := choose_mul_descFact n pe (s + 1) (by omega) (by omega)
  have hq_desc_n : q ∣ descFact n (s + 1) :=
    Nat.dvd_trans hq_dvd (dvd_descFact_of_lt (by omega) (by omega))
  have hcop_desc_pe : Nat.gcd q (descFact pe (s + 1)) = 1 := by
    apply gcd_descFact_eq_one
    intro t ht
    apply gcd_prime_eq_one hq
    intro hqt
    have hq_2pt : q ∣ 2 * (pe - t) := Nat.dvd_mul_left_of_dvd hqt 2
    -- Compare 2*(pe - t) and 2*pe + r - s: difference is s - r - 2*t (odd, |diff| <= i < q)
    by_cases hle : 2 * (pe - t) ≤ n - s
    · have hsub : q ∣ (n - s) - 2 * (pe - t) := Nat.dvd_sub hq_dvd hq_2pt
      have hpos : 0 < (n - s) - 2 * (pe - t) := by dsimp [n]; omega
      have hle_i : (n - s) - 2 * (pe - t) ≤ i := by dsimp [n]; omega
      have := Nat.le_of_dvd hpos hsub
      omega
    · have hsub : q ∣ 2 * (pe - t) - (n - s) := Nat.dvd_sub hq_2pt hq_dvd
      have hpos : 0 < 2 * (pe - t) - (n - s) := by dsimp [n]; omega
      have hle_i : 2 * (pe - t) - (n - s) ≤ i := by dsimp [n]; omega
      have := Nat.le_of_dvd hpos hsub
      omega
  have hq_prod : q ∣ choose n pe * descFact pe (s + 1) := by
    rw [habs]; exact Nat.dvd_mul_right_of_dvd hq_desc_n _
  exact dvd_of_cop_right hcop_desc_pe hq_prod

/-- Theorem 2: ALL `i >= 2`, `k = 2`, `r = 0` (`n = 2 * p^e`). -/
theorem erdos699_gen_i_k2_r0 (i p e j : Nat)
    (hi : 2 ≤ i) (hp : IsPrime p) (hpi : i < p) (he : 1 ≤ e)
    (hij : i < j) (hjn : j ≤ p ^ e)
    (hwit : ∃ s q : Nat, s < i ∧ s % 2 = 1 ∧ IsPrime q ∧ i < q ∧ q ∣ 2 * p ^ e - s) :
    ∃ q : Nat, IsPrime q ∧ i < q ∧
      q ∣ Nat.gcd (choose (2 * p ^ e) i) (choose (2 * p ^ e) j) := by
  have hpe_ge_p : p ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    rwa [Nat.pow_one] at h1
  have hred := erdos699_gen_i_k2_reduction i p e 0 j hi hp hpi he (by omega) hij (by omega)
  simp only [Nat.add_zero] at hred
  rcases hred.2 with hpcj | ⟨t, ht0, hj_eq⟩
  · exact ⟨p, hp, hpi, Nat.dvd_gcd hred.1 hpcj⟩
  · have hj_pe : j = p ^ e := by omega
    rw [hj_pe]
    obtain ⟨s, q, hsi, hsodd, hq, hqi, hqd⟩ := hwit
    have hq_ci : q ∣ choose (2 * p ^ e) i :=
      prime_dvd_choose_of_dvd_sub hq hqi hsi (by omega) hqd
    have hq_cj : q ∣ choose (2 * p ^ e) (p ^ e) := by
      have := prime_dvd_choose_mid_r01 (pe := p ^ e) (r := 0) hq hqi (by decide) hsi (by omega)
        (by omega) (by omega) (by simpa using hqd)
      simpa using this
    exact ⟨q, hq, hqi, Nat.dvd_gcd hq_ci hq_cj⟩

/-- Theorem 3: ALL `i >= 2`, `k = 2`, `r = 1` (`n = 2 * p^e + 1`). -/
theorem erdos699_gen_i_k2_r1 (i p e j : Nat)
    (hi : 2 ≤ i) (hp : IsPrime p) (hpi : i < p) (he : 1 ≤ e)
    (hij : i < j) (hjn : j ≤ p ^ e)
    (hwit : ∃ s q : Nat, s < i ∧ s % 2 = 0 ∧ IsPrime q ∧ i < q ∧ q ∣ 2 * p ^ e + 1 - s) :
    ∃ q : Nat, IsPrime q ∧ i < q ∧
      q ∣ Nat.gcd (choose (2 * p ^ e + 1) i) (choose (2 * p ^ e + 1) j) := by
  have hpe_ge_p : p ≤ p ^ e := by
    have h1 : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    rwa [Nat.pow_one] at h1
  have hred := erdos699_gen_i_k2_reduction i p e 1 j hi hp hpi he (by omega) hij (by omega)
  rcases hred.2 with hpcj | ⟨t, ht0, hj_eq⟩
  · exact ⟨p, hp, hpi, Nat.dvd_gcd hred.1 hpcj⟩
  · have hj_pe : j = p ^ e := by omega
    rw [hj_pe]
    obtain ⟨s, q, hsi, hsev, hq, hqi, hqd⟩ := hwit
    have hq_ci : q ∣ choose (2 * p ^ e + 1) i :=
      prime_dvd_choose_of_dvd_sub hq hqi hsi (by omega) hqd
    have hq_cj : q ∣ choose (2 * p ^ e + 1) (p ^ e) :=
      prime_dvd_choose_mid_r01 (r := 1) hq hqi (by decide) hsi (by omega)
        (by omega) (by omega) hqd
    exact ⟨q, hq, hqi, Nat.dvd_gcd hq_ci hq_cj⟩

#print axioms erdos699_gen_i_k2_reduction
#print axioms erdos699_gen_i_k2_r0
#print axioms erdos699_gen_i_k2_r1

end Erdos699GenIK2
