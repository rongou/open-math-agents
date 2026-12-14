import OMAStatements.S_mo_385747
import Mathlib

/-!
# Digital river constrictions at arbitrary depth
Source: https://mathoverflow.net/questions/385747
Credit: @Cameron-Lyons

Willie Wong introduced sparse decimal constrictions. Max Alekseyev checked
the two-block offsets, and KoaOkano's R1 added a third block. The elementary
digit and first-crossing lemmas below are adapted from that R1. Here the
number of blocks is arbitrary. At depth h only h−1+9b+1 starts of the shifted
map t ↦ t + s(t) + h remain, where b is the final decimal block size. Each
residual hypothesis asks for such finite coalescences at unbounded depths.
We also certify the eight-block case explicitly.
-/

namespace OMA.R_mo_385747_R2
open OMA.S_mo_385747

private theorem ds_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne'))
    (List.le_sum_of_mem (List.getLast_mem hne))

private theorem ds_bound {d n : ℕ} (hn : n < 10 ^ d) : (Nat.digits 10 n).sum ≤ 9 * d := by
  have aux : ∀ l : List ℕ, (∀ a ∈ l, a < 10) → l.sum ≤ 9 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have h₀ := h a (by simp)
      have h₁ := ih (fun t ht => h t (by simp [ht]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (aux _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h)).trans
    (Nat.mul_le_mul_left _ ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn))

private theorem ds_block {d x : ℕ} (hx : x < 10 ^ d) : (Nat.digits 10 (10^d + x)).sum = 1 + (Nat.digits 10 x).sum := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx)
  have h := Nat.digits_append_zeroes_append_digits (n := x) (m := 1) (k := k)
    (by decide : 1 < 10) (by decide)
  rw [← hk, mul_one, Nat.add_comm x] at h
  rw [← h, Nat.digits_of_lt 10 1 (by decide) (by decide)]
  simp [Nat.add_comm]



/-- For arbitrarily large shifts h, admit a finite offset certificate for the class
of starting values relatively prime to nine. -/
def H1 : Prop := ∀ B : ℕ, 8 < B → ∃ h ≥ B, ∃ (b z : ℕ), h+10 ≤ b ∧ z < 10^b ∧
    ∀ t ≤ h-1+9*b, (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) (h+t) = 2 →
      ∃ i : ℕ, (fun x : ℕ => x + h + (Nat.digits 10 x).sum)^[i] t = z

/-- The two remaining residue classes have their own cofinal certificate conditions. -/
def H2 : Prop := ∀ B : ℕ, 8 < B → ∀ q < 2, ∃ h ≥ B, ∃ (b z : ℕ), h+10 ≤ b ∧ z < 10^b ∧
    ∀ t ≤ h-1+9*b, (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) (h+t) = q →
      ∃ i : ℕ, (fun x : ℕ => x + h + (Nat.digits 10 x).sum)^[i] t = z

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- A depth-h certificate covers a tower of h decimal blocks. The eight-block
instance with b = 18 is unconditional. -/
theorem bounded_ranges :
    (∀ h b z q : ℕ, 0 < h → h+10 ≤ b → z < 10^b →
      (∀ t ≤ h-1+9*b, (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) (h+t) = q → ∃ i : ℕ, (fun x : ℕ => x + h + (Nat.digits 10 x).sum)^[i] t = z) →
      ∀ n : ℕ, 0 < n → n ≤ 10^((fun d : ℕ => 10^(d-1))^[h-1] b) →
        (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) n = q → ∃ m ∈ ({1,3,9} : Finset ℕ), ∃ i j : ℕ, f^[i] n = f^[j] m) ∧
    (∀ n : ℕ, 0 < n → n ≤ 10^((fun d : ℕ => 10^(d-1))^[7] 18) → ∃ m ∈ ({1,3,9} : Finset ℕ), ∃ i j : ℕ, f^[i] n = f^[j] m) := by
  let ds (x : ℕ) := (Nat.digits 10 x).sum
  let advance (c x : ℕ) := x + c + ds x
  let Reaches (c x y : ℕ) : Prop := ∃ i : ℕ, (advance c)^[i] x = y

  have rfl_reaches (c x : ℕ) : Reaches c x x := ⟨0, rfl⟩

  have step_reaches (c x : ℕ) : Reaches c x (advance c x) := ⟨1, rfl⟩

  have trans_reaches {c x y z : ℕ} (h : Reaches c x y) (k : Reaches c y z) :
      Reaches c x z := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := k
    exact ⟨j+i, by rwa [Function.iterate_add_apply, hi]⟩

  let rec cross (c d x : ℕ) (hx : x ≤ 10 ^ d) (hpos : 0 < x ∨ 0 < c) :
      ∃ u ≤ c + 9 * d, Reaches c x (10 ^ d + u) := by
    rcases eq_or_lt_of_le hx with he | hlt
    · exact ⟨0, Nat.zero_le _, by simpa [he] using rfl_reaches c x⟩
    have hds : ds x ≤ 9 * d := ds_bound hlt
    have hinc : x < advance c x := by
      rcases hpos with h | h
      · have hh : 0 < ds x := ds_pos h; dsimp only [advance]; omega
      · dsimp only [advance]; omega
    by_cases h : 10 ^ d ≤ advance c x
    · refine ⟨advance c x - 10 ^ d, ?_, ?_⟩
      · dsimp only [advance]; omega
      · simpa [Nat.add_sub_of_le h] using step_reaches c x
    · obtain ⟨u, hu, hr⟩ := cross c d (advance c x) (by omega) (Or.inl (by omega))
      exact ⟨u, hu, trans_reaches (step_reaches c x) hr⟩
  termination_by 10 ^ d - x
  decreasing_by
    dsimp only [advance, ds] at hinc h
    omega

  have lift_reaches {c d x y : ℕ} (h : Reaches (c+1) x y) (hy : y < 10 ^ d) :
      Reaches c (10 ^ d + x) (10 ^ d + y) := by
    obtain ⟨i, rfl⟩ := h
    refine ⟨i, ?_⟩
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply'] at hy ⊢
      have hprev : (advance (c+1))^[i] x < 10 ^ d := by
        change (advance (c+1))^[i] x + (c+1) + ds _ < _ at hy
        omega
      rw [ih hprev, Function.iterate_succ_apply']
      change 10 ^ d + _ + c + ds (10 ^ d + (advance (c+1))^[i] x) = _
      have hblock : ds (10^d+(advance (c+1))^[i] x) = 1 + ds ((advance (c+1))^[i] x) := ds_block hprev
      rw [hblock]
      change _ = 10^d + ((advance (c+1))^[i] x + (c+1) + ds _)
      omega


  let tag (n : ℕ) : ℕ := if n % 9 = 0 then 0 else if n % 3 = 0 then 1 else 2

  have tag_mod {x y : ℕ} (h : x ≡ y [MOD 9]) : tag x = tag y := by
    unfold Nat.ModEq at h
    unfold tag
    split_ifs <;> omega

  have tag_step (c x : ℕ) : tag (c + advance c x) = tag (c + x) := by
    have h := Nat.modEq_nine_digits_sum x
    unfold Nat.ModEq at h
    unfold advance tag
    dsimp only [ds]
    split_ifs <;> omega

  have tag_lift {c d x u : ℕ} (r : Reaches c x (10^d+u)) :
      tag (c+1+u) = tag (c+x) := by
    have h : ∀ i, tag (c+(advance c)^[i] x) = tag (c+x) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', tag_step, ih]
    obtain ⟨i, hi⟩ := r
    have hr := h i
    rw [hi] at hr
    have hm : (10:ℕ)^d ≡ 1 [MOD 9] := by
      simpa using (show 10 ≡ 1 [MOD 9] by decide).pow d
    exact ((tag_mod (hm.add_left c |>.add_right u)).symm).trans (by simpa [Nat.add_assoc] using hr)

  let Covered (c d q : ℕ) : Prop :=
    ∃ z < 2 * 10^d, ∀ x ≤ 10^d, 0 < x ∨ 0 < c → tag (c+x) = q → Reaches c x z

  let grow (d : ℕ) : ℕ := 10^(d-1)
  let tower (k b : ℕ) := grow^[k] b

  have tower_succ (k b : ℕ) : tower (k+1) b = grow (tower k b) := Function.iterate_succ_apply' _ _ _

  have grow_gap {d : ℕ} (hd : 2 ≤ d) : d + 2 ≤ grow d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    induction k with
    | zero => decide
    | succ k ih =>
      unfold grow at *
      have he : 2 + (k+1) - 1 = (2 + k - 1) + 1 := by omega
      rw [he, pow_succ]
      omega

  have tower_bound {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : b ≤ tower k b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tower_succ]
      have h := grow_gap (d := tower k b) (by omega)
      omega

  have last_block {c b q z : ℕ} (hz : z < 10^b)
      (h : ∀ u ≤ c+9*b, tag (c+1+u) = q → Reaches (c+1) u z) : Covered c b q := by
    refine ⟨10^b+z, by omega, ?_⟩
    intro x hx hp hq
    obtain ⟨u, hu, r⟩ := cross c b x hx hp
    exact trans_reaches r (lift_reaches (h u hu ((tag_lift r).trans hq)) hz)

  have prepend {c d q : ℕ} (hd : 2 ≤ d) (hc : c ≤ d)
      (inner : Covered (c+1) d q) : Covered c (grow d) q := by
    obtain ⟨z, hz, h⟩ := inner
    have gap := grow_gap hd
    have power : (10:ℕ)^d = grow d * 10 := by
      have hd' : d - 1 + 1 = d := by omega
      simpa [grow, hd'] using (pow_succ (10:ℕ) (d-1))
    have large : (10:ℕ)^(d+1) ≤ 10^(grow d) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at large
    apply last_block (z := z) (by omega)
    intro u hu hq
    exact h u (by omega) (Or.inr (by omega)) hq

  have lift_many {h b q : ℕ} (hb : h+10 ≤ b)
      (terminal : ∀ c, c+1=h → Covered c b q) :
      ∀ k c, c+k+1=h → Covered c (tower k b) q := by
    intro k
    induction k with
    | zero => intro c hc; exact terminal c (by omega)
    | succ k ih =>
      intro c hc
      rw [tower_succ]
      have bound := tower_bound (b:=b) (by omega) k
      exact prepend (by omega) (by omega) (ih (c+1) (by omega))

  have coalesce {h b q z : ℕ} (hh : 0 < h) (hb : h+10 ≤ b)
      (hz : z < 10^b) (check : ∀ t ≤ h-1+9*b, tag (h+t)=q → Reaches h t z) :
      Covered 0 (tower (h-1) b) q := by
    refine lift_many hb ?_ (h-1) 0 (by omega)
    intro c he
    subst h
    exact last_block hz (by simpa using check)

  have choose_main {n d : ℕ} (hn : 0 < n) (hd : n ≤ 10^d) (hs : 9 ≤ 10^d)
      (covered : Covered 0 d (tag n)) :
      ∃ m ∈ ({1,3,9} : Finset ℕ), ∃ i j : ℕ, f^[i] n = f^[j] m := by
    obtain ⟨z, _, h⟩ := covered
    obtain ⟨m, hm, heq⟩ : ∃ m ∈ ({1,3,9} : Finset ℕ), tag m = tag n := by
      by_cases h₉ : n%9=0
      · exact ⟨9, by decide, by simp [tag, h₉]⟩
      by_cases h₃ : n%3=0
      · exact ⟨3, by decide, by simp [tag, h₉, h₃]⟩
      · exact ⟨1, by decide, by simp [tag, h₉, h₃]⟩
    have hm' : m=1 ∨ m=3 ∨ m=9 := by simpa using hm
    obtain ⟨i, hi⟩ := h n hd (Or.inl hn) (by simp)
    obtain ⟨j, hj⟩ := h m (by omega) (Or.inl (by omega)) (by simpa using heq)
    exact ⟨m, hm, i, j, hi.trans hj.symm⟩


  let exit8 (t : ℕ) : ℕ := if tag (8+t) = 0 then 226 else if tag (8+t) = 1 then 628 else 3936

  -- The certificate stores the number of shifted steps to the checkpoint.
  let steps : Array ℕ := #[
    178, 13, 181, 180, 33, 179, 182, 32, 177, 178, 12, 181, 180, 31, 179, 176, 32,
    177, 178, 11, 181, 180, 31, 179, 176, 30, 177, 178, 11, 175, 180, 31, 179, 176,
    30, 177, 178, 10, 175, 174, 29, 179, 176, 30, 177, 178, 10, 175, 174, 29, 173,
    176, 28, 177, 178, 9, 175, 174, 29, 173, 176, 28, 177, 172, 9, 175, 174, 27,
    173, 176, 28, 177, 172, 8, 175, 174, 27, 173, 176, 28, 171, 172, 8, 175, 174,
    27, 173, 176, 26, 171, 172, 7, 175, 174, 27, 173, 170, 26, 171, 172, 7, 175,
    174, 27, 173, 170, 26, 171, 172, 6, 175, 174, 25, 173, 170, 26, 171, 172, 6,
    169, 174, 25, 173, 170, 24, 171, 172, 5, 169, 168, 25, 173, 170, 24, 171, 172,
    5, 169, 168, 23, 167, 170, 24, 171, 172, 4, 169, 168, 23, 167, 170, 24, 171,
    166, 4, 169, 168, 23, 167, 170, 22, 171, 166, 3, 169, 168, 23, 167, 170, 22
  ]
  have all_offsets (t : Fin 170) :
      (advance 8)^[steps[t.val]!] t.val = exit8 t.val := by
    revert t
    dsimp only [advance, ds, steps, exit8, tag]
    decide +kernel
  have hits8 (t : ℕ) (ht : t ≤ 169) : Reaches 8 t (exit8 t) :=
    ⟨steps[t]!, all_offsets ⟨t, by omega⟩⟩

  /- A finite eight-block certificate. The cutoff exponent is obtained by seven successive
  applications of d ↦ 10^(d−1), starting at d=18. -/
  have eight_blocks {n : ℕ} (hn : 0 < n) (h : n ≤ 10^(tower 7 18)) :
      ∃ m ∈ ({1,3,9} : Finset ℕ), ∃ i j : ℕ, f^[i] n = f^[j] m := by
    have dpos := tower_bound (b := 18) (by decide) 7
    have ten : (10:ℕ)^1 ≤ 10^(tower 7 18) := Nat.pow_le_pow_right (by decide) ((by decide : 1 ≤ 18).trans dpos)
    apply choose_main hn h ((by decide : 9 ≤ (10:ℕ)^1).trans ten)
    let z : ℕ := if tag n = 0 then 226 else if tag n = 1 then 628 else 3936
    exact coalesce (h := 8) (b := 18) (z := z) (by decide) (by decide)
      (by dsimp only [z]; split_ifs <;> decide) (by
        intro t ht eq
        have hh := hits8 t ht
        simpa [exit8, z, eq] using hh)


  refine ⟨?_, fun n hn h => eight_blocks hn h⟩
  intro h b z q hh hb hz cert n hn hlim hq
  have dpos := tower_bound (b:=b) (by omega) (h-1)
  have large : (10:ℕ)^1 ≤ 10^(tower (h-1) b) := Nat.pow_le_pow_right (by decide) (by omega)
  apply choose_main hn hlim (by simpa using (le_trans (by decide : 9 ≤ 10^1) large))
  change tag n = q at hq
  rw [hq]
  exact coalesce hh hb hz cert

theorem main : H1 → H2 → type_of% @OMA.S_mo_385747.main := by
  intro h1 h2 n hn
  by_cases small : n ≤ 10^((fun d : ℕ => 10^(d-1))^[7] 18)
  · exact bounded_ranges.2 n hn small
  clear small
  let B := max 9 n
  have hB : 8 < B := lt_of_lt_of_le (by decide : 8 < 9) (le_max_left _ _)
  have hnB : n ≤ B := le_max_right _ _
  let q := (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) n
  obtain ⟨h, hh, b, z, hb, hz, good⟩ : ∃ h ≥ B, ∃ (b z : ℕ), h+10 ≤ b ∧ z < 10^b ∧
    ∀ t ≤ h-1+9*b, (fun x : ℕ => if x % 9 = 0 then 0 else if x % 3 = 0 then 1 else 2) (h+t) = q →
      ∃ i : ℕ, (fun x : ℕ => x + h + (Nat.digits 10 x).sum)^[i] t = z := by
    by_cases hc : q = 2
    · rw [hc]; exact h1 B hB
    · exact h2 B hB q (by dsimp [q] at *; split_ifs at * <;> omega)
  have growth (d : ℕ) (hd : 2 ≤ d) : d ≤ (fun d : ℕ => 10^(d-1)) d := by
    have h' := @Nat.lt_two_pow_self (d-1)
    have h'' : (2:ℕ)^(d-1) ≤ (10:ℕ)^(d-1) := Nat.pow_le_pow_left (by decide) _
    dsimp; omega
  have bound (k : ℕ) : b ≤ (fun d : ℕ => 10^(d-1))^[k] b := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (growth _ (by omega))
  have lim := bound (h-1)
  have grow_bound := @Nat.lt_two_pow_self ((fun d : ℕ => 10^(d-1))^[h-1] b)
  have pbound : (2:ℕ)^((fun d : ℕ => 10^(d-1))^[h-1] b) ≤ 10^((fun d : ℕ => 10^(d-1))^[h-1] b) :=
    Nat.pow_le_pow_left (by decide) _
  exact bounded_ranges.1 h b z q (by omega) hb hz good n hn (by omega) rfl

end OMA.R_mo_385747_R2
