import OMAReductions.R_oeis_a088910_R1

-- Step oeis-a088910.R1.H1: hypothesis H1 of reduction oeis-a088910.R1
-- Credit: @MMace31
-- H1 := ∀ n ≤ 100, ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k
-- An explicit signed sum of at most four squares of distinct primes for each n ≤ 100
-- (found by computer search).

theorem OMA.solution : OMA.R_oeis_a088910_R1.H1 := by
  intro n hn
  simp only [OMA.S_oeis_a088910.Rep]
  interval_cases n
  · exact ⟨4, by norm_num, by norm_num, ![7, 11, 17, 19], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![5, 7, 17, 19], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨1, by norm_num, by norm_num, ![2], by decide, by intro i; fin_cases i <;> norm_num,
      ![1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 3], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 5, 7, 17, 19], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨1, by norm_num, by norm_num, ![3], by decide, by intro i; fin_cases i <;> norm_num,
      ![1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 3], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 5, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![5, 11, 19, 23], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨1, by norm_num, by norm_num, ![5], by decide, by intro i; fin_cases i <;> norm_num,
      ![1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![5, 7, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 5, 11, 19, 23], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 5], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 7, 11, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![5, 7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨1, by norm_num, by norm_num, ![7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![7, 11, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![2, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 5, 7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 3, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 7, 13, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 11, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 5, 7], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 7, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![3, 5, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![3, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![3, 7, 11, 17, 19], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨5, by norm_num, by norm_num, ![2, 3, 5, 7, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 3, 5, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 5, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![5, 7, 11, 17], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![5, 7, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num, ![5, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![-1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![5, 7, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![7, 11, 17, 19], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, 1, 1, -1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨4, by norm_num, by norm_num, ![2, 5, 7, 13], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by norm_num, ![2, 5, 11], by decide, by intro i; fin_cases i <;> norm_num,
      ![1, -1, 1], by decide, by norm_num [Fin.sum_univ_succ]⟩
