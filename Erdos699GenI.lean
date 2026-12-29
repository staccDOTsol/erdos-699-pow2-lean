/-
Erdos #699 (ALL indices i >= 1, ALL primes p >= i, ALL prime-power families):
Standalone Lean 4.37.1 formalization (zero Mathlib, zero Std import,
zero sorry, zero native_decide, zero warnings, std-3 axioms only,
compiled with -DautoImplicit=false).

Theorem (Erdos699GenI.erdos699_gen_i_prime_pow_dvd):
  For ALL i >= 1, ALL primes p >= i, ALL e >= 1 with (i < p \/ 2 <= e),
  ALL r < i, ALL n with p^e | n - r and n < 2 * p^e, and ALL i <= j <= n / 2:
    p | choose n i  /\  p | choose n j.

Corollary (Erdos699GenI.erdos699_gen_i_prime_pow_add):
  For n = p^e + r (r < i, p^e > r, i <= j <= (p^e + r) / 2):
    p | choose (p^e + r) i  /\  p | choose (p^e + r) j.

Proof (zero Kummer, zero Lucas, zero Mathlib):
  By iterated absorption, for any m <= k <= n:
    descFact k (m + 1) * choose n k = descFact n (m + 1) * choose (n - (m + 1)) (k - (m + 1)).
  Since r < i <= j and p^e | n - r, we have p^e | descFact n (r + 1).
  Because r < p, the factors j, j - 1, ..., j - r are pairwise distinct mod p,
  so at most one factor of descFact j (r + 1) is divisible by p.
  Hence if p \nmid choose n j, then p^e | j - t for some t <= r, contradicting
  1 <= j - t <= j <= n / 2 < p^e.
  The exact same argument gives p | choose n i (for i < p, p^e | i - t is impossible;
  for i = p and e >= 2, t = 0 gives p^2 | p, impossible, and t >= 1 gives p^2 | p - t < p).
-/

namespace Erdos699GenI

/-! ### Section 1: Binomial coefficients, descending factorials, and iterated absorption -/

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

/-- Descending factorial: `descFact n m = n * (n - 1) * ... * (n - m + 1)`. -/
def descFact : Nat -> Nat -> Nat
  | _, 0 => 1
  | n, m + 1 => n * descFact (n - 1) m

/-- For any `t < m <= n`, `n - t` divides `descFact n m`. -/
theorem sub_dvd_descFact {n m t : Nat} (ht : t < m) : n - t ∣ descFact n m := by
  induction m generalizing n t with
  | zero => omega
  | succ m ih =>
    simp only [descFact]
    cases t with
    | zero =>
      simp only [Nat.sub_zero]
      exact Nat.dvd_mul_right n _
    | succ t =>
      have hsub : n - (t + 1) = (n - 1) - t := by omega
      rw [hsub]
      exact Nat.dvd_trans (ih (n := n - 1) (t := t) (by omega)) (Nat.dvd_mul_left _ n)

/-- Iterated absorption identity:
    `descFact k m * choose n k = descFact n m * choose (n - m) (k - m)` for `m <= k <= n`. -/
theorem descFact_mul_choose {n k m : Nat} (hmk : m <= k) (hkn : k <= n) :
    descFact k m * choose n k = descFact n m * choose (n - m) (k - m) := by
  induction m generalizing n k with
  | zero => simp [descFact]
  | succ m ih =>
    have hk1 : k = (k - 1) + 1 := by omega
    have hn1 : n = (n - 1) + 1 := by omega
    have habs : k * choose n k = n * choose (n - 1) (k - 1) := by
      have := succ_mul_choose (n - 1) (k - 1)
      rwa [<- hk1, <- hn1] at this
    have hrec := ih (n := n - 1) (k := k - 1) (by omega) (by omega)
    calc
      descFact k (m + 1) * choose n k
          = (k * descFact (k - 1) m) * choose n k := rfl
      _ = descFact (k - 1) m * (k * choose n k) := by ac_rfl
      _ = descFact (k - 1) m * (n * choose (n - 1) (k - 1)) := by rw [habs]
      _ = n * (descFact (k - 1) m * choose (n - 1) (k - 1)) := by ac_rfl
      _ = n * (descFact (n - 1) m * choose (n - 1 - m) (k - 1 - m)) := by rw [hrec]
      _ = (n * descFact (n - 1) m) * choose (n - (m + 1)) (k - (m + 1)) := by
            rw [Nat.sub_sub, Nat.sub_sub]; ac_rfl
      _ = descFact n (m + 1) * choose (n - (m + 1)) (k - (m + 1)) := rfl

/-! ### Section 2: Minimal prime and prime-power divisibility (zero Mathlib) -/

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

/-- If `p ∣ k` and `0 < d < p`, then `¬ p ∣ k - d` (for `d <= k`). -/
theorem not_dvd_sub_small {p k d : Nat} (hdk : d <= k) (hd_pos : 0 < d) (hd_lt : d < p)
    (h : p ∣ k) : ¬ p ∣ k - d := by
  intro hs
  have hdiff : p ∣ k - (k - d) := Nat.dvd_sub h hs
  have heq : k - (k - d) = d := by omega
  rw [heq] at hdiff
  have := Nat.le_of_dvd hd_pos hdiff
  omega

/-- If `p` is prime, `e >= 1`, `m <= p`, `m <= k`, and `p^e ∣ descFact k m`,
    then there exists `t < m` with `p^e ∣ k - t`. -/
theorem prime_pow_dvd_descFact_exists_pos {p e k m : Nat}
    (hp : IsPrime p) (he : 1 <= e) (hm_le : m <= p) (hmk : m <= k)
    (hd : p ^ e ∣ descFact k m) :
    ∃ t, t < m ∧ p ^ e ∣ k - t := by
  induction m generalizing k with
  | zero =>
    simp [descFact] at hd
    have hge : p <= p ^ e := by
      calc
        p = p ^ 1 := (Nat.pow_one p).symm
        _ <= p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
    have := hp.1
    omega
  | succ m ih =>
    simp only [descFact] at hd
    by_cases hpk : p ∣ k
    · have hnd_rest : ¬ p ∣ descFact (k - 1) m := by
        intro hrest
        have hex : ∀ (a b : Nat), p ∣ descFact a b -> ∃ t, t < b ∧ p ∣ a - t := by
          intro a b
          induction b generalizing a with
          | zero =>
            simp [descFact]
            intro h1
            have := hp.1
            omega
          | succ b ihb =>
            simp only [descFact]
            intro hab
            rcases prime_dvd_mul hp hab with ha | hb
            · exact ⟨0, by omega, by simpa using ha⟩
            · rcases ihb (a - 1) hb with ⟨t, ht, hdt⟩
              refine ⟨t + 1, by omega, ?_⟩
              have : a - (t + 1) = (a - 1) - t := by omega
              rw [this]; exact hdt
        rcases hex (k - 1) m hrest with ⟨t, ht, hdt⟩
        have hsub : k - (t + 1) = (k - 1) - t := by omega
        rw [<- hsub] at hdt
        exact not_dvd_sub_small (by omega) (by omega) (by omega) hpk hdt
      exact ⟨0, by omega, by simpa using prime_pow_dvd_of_dvd_mul_left hp hd hnd_rest⟩
    · have hrest : p ^ e ∣ descFact (k - 1) m := prime_pow_dvd_of_dvd_mul_right hp hd hpk
      rcases ih (k := k - 1) (by omega) (by omega) hrest with ⟨t, ht, hdt⟩
      refine ⟨t + 1, by omega, ?_⟩
      have hsub : k - (t + 1) = (k - 1) - t := by omega
      rw [hsub]; exact hdt

/-- Key general absorption lemma:
    If `p` is prime, `e >= 1`, `r < k <= n`, `r < p`, `p^e ∣ n - r`, and `k < p^e`,
    then `p ∣ choose n k`! -/
theorem prime_dvd_choose_of_prime_pow_dvd {n k p e r : Nat}
    (hp : IsPrime p) (he : 1 <= e) (hrk : r < k) (hkn : k <= n) (hrp : r < p)
    (hdiv : p ^ e ∣ n - r) (hklt : k < p ^ e) :
    p ∣ choose n k := by
  apply Classical.byContradiction
  intro hnd
  have habs : descFact k (r + 1) * choose n k =
      descFact n (r + 1) * choose (n - (r + 1)) (k - (r + 1)) :=
    descFact_mul_choose (by omega) hkn
  have hd_prod : p ^ e ∣ descFact k (r + 1) * choose n k := by
    rw [habs]
    have h1 : p ^ e ∣ descFact n (r + 1) := Nat.dvd_trans hdiv (sub_dvd_descFact (by omega))
    exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ _)
  have hd_desc : p ^ e ∣ descFact k (r + 1) := prime_pow_dvd_of_dvd_mul_left hp hd_prod hnd
  rcases prime_pow_dvd_descFact_exists_pos hp he (by omega) (by omega) hd_desc with ⟨t, ht, hkt⟩
  have hle : p ^ e <= k - t := Nat.le_of_dvd (by omega) hkt
  omega

/-! ### Section 3: Main General Theorems (Erdos #699, ALL `i >= 1`, ALL `p >= i`) -/

/-- **Main Theorem (Erdos #699, ALL `i >= 1`, ALL primes `p >= i`, ALL `k = 1` prime powers):**
    Let `i >= 1`, `p >= i` be prime, `e >= 1` with `i < p ∨ 2 <= e`, `r < i`,
    `p^e ∣ n - r`, `n < 2 * p^e`, and `i <= j <= n / 2`.
    Then `p ∣ choose n i` AND `p ∣ choose n j`. -/
theorem erdos699_gen_i_prime_pow_dvd {n i j p e r : Nat}
    (hp : IsPrime p) (hi : 1 <= i) (hip : i <= p) (he : 1 <= e)
    (hie : i < p ∨ 2 <= e) (hr : r < i)
    (hdiv : p ^ e ∣ n - r) (hlt : n < 2 * p ^ e)
    (hij : i <= j) (hj_hi : j <= n / 2) :
    p ∣ choose n i ∧ p ∣ choose n j := by
  have hi_lt : i < p ^ e := by
    rcases hie with hltp | he2
    · have hge : p <= p ^ e := by
        calc
          p = p ^ 1 := (Nat.pow_one p).symm
          _ <= p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
      omega
    · have hsq : p * p <= p ^ e := by
        have := Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) he2
        simpa [Nat.pow_succ, Nat.pow_one] using this
      have hp2 : 2 <= p := hp.1
      have hgt : p < p * p := by
        calc
          p = p * 1 := (Nat.mul_one p).symm
          _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  have hj_lt : j < p ^ e := by omega
  have hpi : p ∣ choose n i :=
    prime_dvd_choose_of_prime_pow_dvd hp he hr (by omega) (by omega) hdiv hi_lt
  have hpj : p ∣ choose n j :=
    prime_dvd_choose_of_prime_pow_dvd hp he (by omega) (by omega) (by omega) hdiv hj_lt
  exact ⟨hpi, hpj⟩

/-- **Corollary (Erdos #699, ALL `i >= 1`, ALL `n = p^e + r` with `r < i`):**
    For ALL `i >= 1`, ALL primes `p >= i`, ALL `e >= 1` with `i < p ∨ 2 <= e`,
    ALL `r < i`, and ALL `i <= j <= (p^e + r) / 2`:
    `p ∣ choose (p^e + r) i` AND `p ∣ choose (p^e + r) j`. -/
theorem erdos699_gen_i_prime_pow_add {i j p e r : Nat}
    (hp : IsPrime p) (hi : 1 <= i) (hip : i <= p) (he : 1 <= e)
    (hie : i < p ∨ 2 <= e) (hr : r < i)
    (hij : i <= j) (hj_hi : j <= (p ^ e + r) / 2) :
    p ∣ choose (p ^ e + r) i ∧ p ∣ choose (p ^ e + r) j := by
  have hi_lt : i < p ^ e := by
    rcases hie with hltp | he2
    · have hge : p <= p ^ e := by
        calc
          p = p ^ 1 := (Nat.pow_one p).symm
          _ <= p ^ e := Nat.pow_le_pow_right (by have := hp.1; omega) he
      omega
    · have hsq : p * p <= p ^ e := by
        have := Nat.pow_le_pow_right (by have := hp.1; omega : 0 < p) he2
        simpa [Nat.pow_succ, Nat.pow_one] using this
      have hp2 : 2 <= p := hp.1
      have hgt : p < p * p := by
        calc
          p = p * 1 := (Nat.mul_one p).symm
          _ < p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
  exact erdos699_gen_i_prime_pow_dvd hp hi hip he hie hr
    (by simp [Nat.add_sub_cancel])
    (by omega)
    hij hj_hi

end Erdos699GenI

/-! ### Axiom audit -/

#print axioms Erdos699GenI.erdos699_gen_i_prime_pow_dvd
#print axioms Erdos699GenI.erdos699_gen_i_prime_pow_add
