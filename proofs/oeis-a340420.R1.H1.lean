import OMAReductions.R_oeis_a340420_R1

-- Step oeis-a340420.R1.H1: hypothesis H1 of reduction oeis-a340420.R1
-- Credit: @MMace31
-- H1 := ∀ n ≤ 100, 1 ≤ n → ∃ k, step^[k] n = 1
-- Every orbit with 1 ≤ n ≤ 100 reaches 1 within 36 steps (checked numerically). The kernel runs a
-- certified step stepC (a prime test or an explicit divisor for odd values), linked to step by stepC_spec.

namespace OMA.A340420H1

open OMA.S_oeis_a340420

/-- Trial division by d, d+1, ... while d * d ≤ p, with fuel f. -/
def tdiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else if p % d = 0 then false else tdiv p f (d + 1)

theorem tdiv_spec (p : ℕ) : ∀ f d, tdiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; simp [tdiv] at h
  | succ f ih =>
    intro d h m hdm hm hdiv
    unfold tdiv at h
    split_ifs at h with h1 h2
    · exact absurd (lt_of_lt_of_le h1 (Nat.mul_le_mul hdm hdm)) (not_lt.2 hm)
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h m hlt hm hdiv

/-- Primality test: trial division up to the square root. -/
def primeB (p : ℕ) : Bool := 2 ≤ p && tdiv p p 2

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  rw [sq] at hsq
  exact tdiv_spec p p 2 h.2 p.minFac hq.two_le hsq (Nat.minFac_dvd p)

/-- `m` is below 2 or has a divisor `2 ≤ d < m`. -/
def notPrimeB (m : ℕ) : Bool :=
  m < 2 || (List.range m).any (fun d => 2 ≤ d && m % d == 0)

theorem notPrimeB_spec {m : ℕ} (h : notPrimeB m = true) : ¬ m.Prime := by
  simp only [notPrimeB, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  intro hp
  rcases h with h | ⟨d, hd, h2, h0⟩
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega

/-- The step, with each primality decision certified; `none` if neither test settles it. -/
def stepC (m : ℕ) : Option ℕ :=
  if m % 2 = 0 then some (m / 2)
  else if primeB m then some (3 * m + 1)
  else if notPrimeB m then some (m - 1)
  else none

theorem stepC_spec {m y : ℕ} (h : stepC m = some y) : step m = y := by
  unfold stepC at h
  unfold step
  split_ifs at h with h1 h2 h3
  · simp only [h1, if_true]; exact Option.some_inj.1 h
  · rw [if_neg h1, if_pos (primeB_spec h2)]; exact Option.some_inj.1 h
  · rw [if_neg h1, if_neg (notPrimeB_spec h3)]; exact Option.some_inj.1 h

/-- Whether the certified orbit of `x` hits 1 within `t` steps. -/
def reach (x : ℕ) : ℕ → Bool
  | 0 => x == 1
  | t + 1 => x == 1 || match stepC x with
    | some y => reach y t
    | none => false

theorem reach_spec : ∀ t x, reach x t = true → ∃ k, step^[k] x = 1 := by
  intro t
  induction t with
  | zero =>
    intro x h
    exact ⟨0, by simpa [reach] using h⟩
  | succ t ih =>
    intro x h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · cases hs : stepC x with
      | none => rw [hs] at h; exact absurd h Bool.false_ne_true
      | some y =>
        rw [hs] at h
        obtain ⟨k, hk⟩ := ih y h
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, stepC_spec hs, hk]

theorem checked : ∀ n, n < 101 → 1 ≤ n → reach n 40 = true := by
  decide +kernel

end OMA.A340420H1

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  intro n hn h1
  exact OMA.A340420H1.reach_spec 40 n (OMA.A340420H1.checked n (by omega) h1)
