import OMAReductions.R_Brocard_brocard_conjecture_R2

-- Step Brocard.brocard_conjecture.R2.H1
-- Original prime table and witnesses: @dogaozden.
-- Revised proof: uniform finite-set cardinality certificates.

private def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private lemma nth_prime (i : ℕ) (h : i < 41) :
    Nat.nth Nat.Prime i = P.getD i 0 := by
  have ht : ∀ j < 41, (P.getD j 0).Prime ∧ Nat.count Nat.Prime (P.getD j 0) = j := by
    decide +kernel
  obtain ⟨hp, hc⟩ := ht i h
  have he := Nat.nth_count hp
  rw [hc] at he
  exact he

private lemma four {a b : ℕ} (s : Finset ℕ)
    (h : s.card = 4 ∧ s ⊆ (Finset.Ioo a b).filter Nat.Prime := by
      norm_num [P, Finset.subset_iff]) :
    4 ≤ ((Finset.Ioo a b).filter Nat.Prime).card :=
  h.1 ▸ Finset.card_le_card h.2

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R2.H1 := by
  intro n h1 h2
  change 4 ≤ ((Finset.Ioo ((Nat.nth Nat.Prime n)^2)
    ((Nat.nth Nat.Prime (n+1))^2)).filter Nat.Prime).card
  rw [nth_prime n (by omega), nth_prime (n+1) (by omega)]
  interval_cases n
  exacts [four {11, 13, 17, 19},
    four {29, 31, 37, 41},
    four {53, 59, 61, 67},
    four {127, 131, 137, 139},
    four {173, 179, 181, 191},
    four {293, 307, 311, 313},
    four {367, 373, 379, 383},
    four {541, 547, 557, 563},
    four {853, 857, 859, 863},
    four {967, 971, 977, 983},
    four {1373, 1381, 1399, 1409},
    four {1693, 1697, 1699, 1709},
    four {1861, 1867, 1871, 1873},
    four {2213, 2221, 2237, 2239},
    four {2819, 2833, 2837, 2843},
    four {3491, 3499, 3511, 3517},
    four {3727, 3733, 3739, 3761},
    four {4493, 4507, 4513, 4517},
    four {5051, 5059, 5077, 5081},
    four {5333, 5347, 5351, 5381},
    four {6247, 6257, 6263, 6269},
    four {6899, 6907, 6911, 6917},
    four {7927, 7933, 7937, 7949},
    four {9413, 9419, 9421, 9431},
    four {10211, 10223, 10243, 10247},
    four {10613, 10627, 10631, 10639},
    four {11467, 11471, 11483, 11489},
    four {11887, 11897, 11903, 11909},
    four {12781, 12791, 12799, 12809},
    four {16139, 16141, 16183, 16187},
    four {17167, 17183, 17189, 17191},
    four {18773, 18787, 18793, 18797},
    four {19333, 19373, 19379, 19381},
    four {22229, 22247, 22259, 22271},
    four {22807, 22811, 22817, 22853},
    four {24659, 24671, 24677, 24683},
    four {26573, 26591, 26597, 26627},
    four {27893, 27901, 27917, 27919},
    four {29947, 29959, 29983, 29989}]
