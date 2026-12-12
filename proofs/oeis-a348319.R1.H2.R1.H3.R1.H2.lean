import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1

/-! Step `oeis-a348319.R1.H2.R1.H3.R1.H2`: no `n^k` with `10 < n ≤ 60` and `21 ≤ k ≤ 40` is a
decimal palindrome. A finite check over 50 · 20 = 1000 cases: each power's base-10 digit list is computed and
compared with its reverse. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1_H3_R1.H2 := by
  intro n k hn hn60 hklo hkhi
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a348319.IsDecimalPalindrome; decide)
