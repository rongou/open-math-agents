import OMAReductions.R_OeisA166944_conjecture_R1_H2_R1
import Mathlib

-- Step OeisA166944.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA166944.conjecture.R1.H2.R1

/-!
Finite range `139 < R ≤ 100000`. A fuelled scan `chk`, proved to follow the recurrence of `a`,
walks from `n = 1` to `n = 100001` in 25 kernel-checked chunks of 4000 steps, with the value of
`a` at each chunk boundary written out. It checks that the odd `R` in this range with
`a (R + 1) = 2 R` are exactly the listed values; each listed value then uses the previous one as
`R0`. The helper `force` matches each new value against `0` so that the kernel passes numerals.
-/

namespace OMAa166944H1

open OeisA166944

def stepf (n prev : ℕ) : ℕ :=
  if n % 2 = 0 then prev + Nat.gcd n prev else prev + Nat.gcd (n - 2) prev

def L : List ℕ := [139, 313, 661, 1321, 2659, 5419, 10891, 22039, 44383, 88801]

def okc (R v : ℕ) : Bool :=
  decide (R < 139) || (decide (R % 2 = 1 ∧ v = 2 * R) == L.contains R)

def force {α : Type} (y : ℕ) (k : ℕ → α) : α :=
  match y with
  | 0 => k 0
  | y' + 1 => k (y' + 1)

lemma force_eq {α : Type} (y : ℕ) (k : ℕ → α) : force y k = k y := by
  cases y <;> rfl

noncomputable def chk (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ prev => prev)
    (fun _ ih n prev => force (n + 1) (fun m => force (stepf m prev)
      (fun v => if okc n v = true then ih m v else 0))) f

lemma chk_zero (n p : ℕ) : chk 0 n p = p := rfl

lemma chk_succ (f n p : ℕ) : chk (f + 1) n p =
    (if okc n (stepf (n + 1) p) = true then chk f (n + 1) (stepf (n + 1) p) else 0) := by
  show force (n + 1) (fun m => force (stepf m p)
      (fun v => if okc n v = true then chk f m v else 0)) = _
  rw [force_eq, force_eq]

lemma a_succ (n : ℕ) (h : 1 ≤ n) : a (n + 1) = stepf (n + 1) (a n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show a (k + 2) = _
  rw [a]
  rfl

lemma chk_spec : ∀ f n, 1 ≤ n → chk f n (a n) ≠ 0 →
    chk f n (a n) = a (n + f) ∧ ∀ m, n ≤ m → m < n + f → okc m (a (m + 1)) = true := by
  intro f
  induction f with
  | zero => intro n _ _; exact ⟨chk_zero n (a n), fun m h1 h2 => by omega⟩
  | succ f ih =>
    intro n hn h
    rw [chk_succ, ← a_succ n hn] at h ⊢
    split_ifs at h ⊢ with hc
    · obtain ⟨h1, h2⟩ := ih (n + 1) (by omega) h
      refine ⟨by rw [h1, show n + (f + 1) = n + 1 + f by omega], ?_⟩
      intro m hm1 hm2
      rcases Nat.eq_or_lt_of_le hm1 with e | e
      · subst e; exact hc
      · exact h2 m (by omega) (by omega)
    · exact absurd rfl h

def Vt (i : ℕ) : ℕ := ([2, 9419, 18891, 34039, 38039, 42039, 68383, 72383, 76383, 80383, 84383, 88383, 136801, 140801, 144801, 148801, 152801, 156801, 160801, 164801, 168801, 172801, 176801, 269841, 273841, 277841] : List ℕ).getD i 0

lemma Vt_pos : ∀ i < 26, Vt i ≠ 0 := by decide

theorem c0 : chk 4000 1 2 = 9419 := by
  decide +kernel

theorem c1 : chk 4000 4001 9419 = 18891 := by
  decide +kernel

theorem c2 : chk 4000 8001 18891 = 34039 := by
  decide +kernel

theorem c3 : chk 4000 12001 34039 = 38039 := by
  decide +kernel

theorem c4 : chk 4000 16001 38039 = 42039 := by
  decide +kernel

theorem c5 : chk 4000 20001 42039 = 68383 := by
  decide +kernel

theorem c6 : chk 4000 24001 68383 = 72383 := by
  decide +kernel

theorem c7 : chk 4000 28001 72383 = 76383 := by
  decide +kernel

theorem c8 : chk 4000 32001 76383 = 80383 := by
  decide +kernel

theorem c9 : chk 4000 36001 80383 = 84383 := by
  decide +kernel

theorem c10 : chk 4000 40001 84383 = 88383 := by
  decide +kernel

theorem c11 : chk 4000 44001 88383 = 136801 := by
  decide +kernel

theorem c12 : chk 4000 48001 136801 = 140801 := by
  decide +kernel

theorem c13 : chk 4000 52001 140801 = 144801 := by
  decide +kernel

theorem c14 : chk 4000 56001 144801 = 148801 := by
  decide +kernel

theorem c15 : chk 4000 60001 148801 = 152801 := by
  decide +kernel

theorem c16 : chk 4000 64001 152801 = 156801 := by
  decide +kernel

theorem c17 : chk 4000 68001 156801 = 160801 := by
  decide +kernel

theorem c18 : chk 4000 72001 160801 = 164801 := by
  decide +kernel

theorem c19 : chk 4000 76001 164801 = 168801 := by
  decide +kernel

theorem c20 : chk 4000 80001 168801 = 172801 := by
  decide +kernel

theorem c21 : chk 4000 84001 172801 = 176801 := by
  decide +kernel

theorem c22 : chk 4000 88001 176801 = 269841 := by
  decide +kernel

theorem c23 : chk 4000 92001 269841 = 273841 := by
  decide +kernel

theorem c24 : chk 4000 96001 273841 = 277841 := by
  decide +kernel

lemma chunks : ∀ i < 25, chk 4000 (1 + 4000 * i) (Vt i) = Vt (i + 1) := by
  intro i hi
  interval_cases i
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24]

lemma a_at : ∀ i, i ≤ 25 → a (1 + 4000 * i) = Vt i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have e := ih (by omega)
    have hc := chunks i (by omega)
    rw [← e] at hc
    have hs := chk_spec 4000 (1 + 4000 * i) (by omega) (by rw [hc]; exact Vt_pos _ (by omega))
    rw [show 1 + 4000 * (i + 1) = 1 + 4000 * i + 4000 by ring, ← hs.1, hc]

lemma all_okc (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 100000) : okc m (a (m + 1)) = true := by
  have hi : (m - 1) / 4000 < 25 := by omega
  have hc := chunks ((m - 1) / 4000) hi
  rw [← a_at _ (by omega)] at hc
  have hs := chk_spec 4000 (1 + 4000 * ((m - 1) / 4000)) (by omega)
    (by rw [hc]; exact Vt_pos _ (by omega))
  exact hs.2 m (by omega) (by omega)

lemma cond_iff (R v : ℕ) (h : 139 ≤ R) (hc : okc R v = true) :
    (R % 2 = 1 ∧ v = 2 * R) ↔ R ∈ L := by
  unfold okc at hc
  simp [show ¬ R < 139 by omega] at hc
  rw [← Bool.decide_and] at hc
  exact decide_eq_decide.mp hc

lemma aligned_of_mem (R0 : ℕ) (h : R0 ∈ L) : R0 % 2 = 1 ∧ a (R0 + 1) = 2 * R0 := by
  have hb : 139 ≤ R0 ∧ R0 ≤ 100000 := by simp [L] at h; omega
  exact (cond_iff R0 _ hb.1 (all_okc R0 (by omega) hb.2)).mpr h

end OMAa166944H1

open OMAa166944H1 OeisA166944 in
theorem OMA.solution : OMA.R_OeisA166944_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA166944_conjecture_R1_H2_R1.H1
  intro R h1 h2 h3 h4
  have hR : R ∈ L := (cond_iff R _ (by omega) (all_okc R (by omega) h2)).mp ⟨h3, h4⟩
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact ⟨139, by norm_num, (aligned_of_mem 139 (by simp [L])).1,
      (aligned_of_mem 139 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨313, by norm_num, (aligned_of_mem 313 (by simp [L])).1,
      (aligned_of_mem 313 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨661, by norm_num, (aligned_of_mem 661 (by simp [L])).1,
      (aligned_of_mem 661 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨1321, by norm_num, (aligned_of_mem 1321 (by simp [L])).1,
      (aligned_of_mem 1321 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨2659, by norm_num, (aligned_of_mem 2659 (by simp [L])).1,
      (aligned_of_mem 2659 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨5419, by norm_num, (aligned_of_mem 5419 (by simp [L])).1,
      (aligned_of_mem 5419 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨10891, by norm_num, (aligned_of_mem 10891 (by simp [L])).1,
      (aligned_of_mem 10891 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨22039, by norm_num, (aligned_of_mem 22039 (by simp [L])).1,
      (aligned_of_mem 22039 (by simp [L])).2, by decide +kernel⟩
  · exact ⟨44383, by norm_num, (aligned_of_mem 44383 (by simp [L])).1,
      (aligned_of_mem 44383 (by simp [L])).2, by decide +kernel⟩
