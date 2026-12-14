import OMAReductions.R_mo_510979_R1_H1_R1
import Mathlib

-- Step mo-510979.R1.H1.R1.H3: hypothesis H3 of reduction mo-510979.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_510979


namespace OMA.AuxStep

abbrev Box := Fin 27

def arrivals : List (Box × Box) → (Box → Box) → ℕ
  | [], _ => 0
  | (a,b) :: w, s =>
    2 ^ (27*a.val + (s b).val) ||| 2 ^ (27*b.val + (s a).val) |||
      arrivals w (fun j => s (Equiv.swap a b j))

def trades : List (Box × Box) :=
  [(0, 16), (1, 17), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15),
   (9, 22), (10, 23), (11, 24), (12, 25), (13, 26), (14, 18), (15, 19), (16, 20), (17, 21),
   (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16), (8, 17),
   (9, 18), (10, 19), (11, 20), (12, 21), (13, 22), (14, 23), (15, 24), (16, 25), (17, 26),
   (18, 7), (19, 8), (20, 0), (21, 1), (22, 2), (23, 3), (24, 4), (25, 5), (26, 6),
   (0, 15), (1, 16), (2, 17), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14),
   (18, 5), (19, 6), (20, 7), (21, 8), (22, 0), (23, 1), (24, 2), (25, 3), (26, 4),
   (0, 14), (1, 15), (2, 16), (3, 17), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13),
   (9, 23), (10, 24), (11, 25), (12, 26), (13, 18), (14, 19), (15, 20), (16, 21), (17, 22),
   (18, 7), (19, 8), (20, 0), (21, 1), (22, 2), (23, 3), (24, 4), (25, 5), (26, 6),
   (18, 1), (19, 2), (20, 3), (21, 4), (22, 5), (23, 6), (24, 7), (25, 8), (26, 0),
   (18, 8), (19, 0), (20, 1), (21, 2), (22, 3), (23, 4), (24, 5), (25, 6), (26, 7),
   (0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17), (6, 9), (7, 10), (8, 11),
   (18, 2), (19, 3), (20, 4), (21, 5), (22, 6), (23, 7), (24, 8), (25, 0), (26, 1),
   (18, 0), (19, 1), (20, 2), (21, 3), (22, 4), (23, 5), (24, 6), (25, 7), (26, 8),
   (18, 1), (19, 2), (20, 3), (21, 4), (22, 5), (23, 6), (24, 7), (25, 8), (26, 0),
   (0, 14), (1, 15), (2, 16), (3, 17), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13),
   (18, 5), (19, 6), (20, 7), (21, 8), (22, 0), (23, 1), (24, 2), (25, 3), (26, 4),
   (18, 6), (19, 7), (20, 8), (21, 0), (22, 1), (23, 2), (24, 3), (25, 4), (26, 5),
   (9, 18), (10, 19), (11, 20), (12, 21), (13, 22), (14, 23), (15, 24), (16, 25), (17, 26),
   (9, 26), (10, 18), (11, 19), (12, 20), (13, 21), (14, 22), (15, 23), (16, 24), (17, 25),
   (0, 17), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16),
   (18, 6), (19, 7), (20, 8), (21, 0), (22, 1), (23, 2), (24, 3), (25, 4), (26, 5),
   (0, 10), (1, 11), (2, 12), (3, 13), (4, 14), (5, 15), (6, 16), (7, 17), (8, 9),
   (0, 14), (1, 15), (2, 16), (3, 17), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13),
   (9, 24), (10, 25), (11, 26), (12, 18), (13, 19), (14, 20), (15, 21), (16, 22), (17, 23),
   (0, 16), (1, 17), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15),
   (9, 25), (10, 26), (11, 18), (12, 19), (13, 20), (14, 21), (15, 22), (16, 23), (17, 24),
   (9, 20), (10, 21), (11, 22), (12, 23), (13, 24), (14, 25), (15, 26), (16, 18), (17, 19),
   (9, 21), (10, 22), (11, 23), (12, 24), (13, 25), (14, 26), (15, 18), (16, 19), (17, 20),
   (0, 14), (1, 15), (2, 16), (3, 17), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13),
   (9, 23), (10, 24), (11, 25), (12, 26), (13, 18), (14, 19), (15, 20), (16, 21), (17, 22),
   (0, 11), (1, 12), (2, 13), (3, 14), (4, 15), (5, 16), (6, 17), (7, 9), (8, 10),
   (9, 26), (10, 18), (11, 19), (12, 20), (13, 21), (14, 22), (15, 23), (16, 24), (17, 25),
   (18, 5), (19, 6), (20, 7), (21, 8), (22, 0), (23, 1), (24, 2), (25, 3), (26, 4),
   (9, 19), (10, 20), (11, 21), (12, 22), (13, 23), (14, 24), (15, 25), (16, 26), (17, 18),
   (18, 4), (19, 5), (20, 6), (21, 7), (22, 8), (23, 0), (24, 1), (25, 2), (26, 3),
   (0, 14), (1, 15), (2, 16), (3, 17), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13),
   (9, 20), (10, 21), (11, 22), (12, 23), (13, 24), (14, 25), (15, 26), (16, 18), (17, 19)]

def diagonal := ((List.range 27).map fun i => 2 ^ (28*i) : List ℕ).foldr (fun a b => a ||| b) 0


theorem sound (w : List (Box × Box)) (s : Box → Box) (i j : Box)
    (h : (arrivals w s).testBit (27*i.val+j.val) = true) :
    ∃ t : Fin (w.length+1),
      ((w.take t.val).foldl (fun st p k => st (Equiv.swap p.1 p.2 k)) s) i = j := by
  induction w generalizing s with
  | nil => simp [arrivals] at h
  | cons p w ih =>
    obtain ⟨a,b⟩ := p
    simp only [arrivals, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · have hi : i = a := Fin.ext (by omega)
      have hj : j = s b := Fin.ext (by omega)
      exact ⟨⟨1, by simp⟩, by simp [hi,hj]⟩
    · have hi : i = b := Fin.ext (by omega)
      have hj : j = s a := Fin.ext (by omega)
      exact ⟨⟨1, by simp⟩, by simp [hi,hj]⟩
    · obtain ⟨t,ht⟩ := ih _ h
      exact ⟨t.succ, by simpa only [Fin.val_succ, List.take_succ_cons, List.foldl_cons] using ht⟩

theorem diag (l : List ℕ) (i j : Box)
    (h : ((l.map fun k => 2 ^ (28*k) : List ℕ).foldr (fun a b => a ||| b) 0).testBit
      (27*i.val+j.val) = true) : i = j := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · apply Fin.ext
      omega
    · exact ih h

theorem computed : arrivals trades id ||| diagonal = 2^729-1 := by decide +kernel

theorem initial (w : List (Box × Box)) (i j : Box) (h : i = j) :
    ∃ t : Fin (w.length+1), OMA.S_mo_510979.tokenAt w t.val i = j := by
  exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simpa [OMA.S_mo_510979.tokenAt] using h⟩

end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_mo_510979_R1_H1_R1.H3 := by
  refine ⟨trades, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  have h := congrArg (fun n : ℕ => n.testBit (27*i.val+j.val)) computed
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one, show 27*i.val+j.val < 729 by omega,
    decide_true, Bool.or_eq_true] at h
  rcases h with h|h
  · exact sound trades id i j h
  · exact initial trades i j (diag (List.range 27) i j h)
