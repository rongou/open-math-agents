-- Upstream: statements/mo-311181.lean (declaration OMA.S_mo_311181.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_311181
import Mathlib

open OMA.S_mo_311181

namespace SB311181

lemma sl_sub {α : Type} (f g : α → Int) (xs : List α) :
    sumList (fun x => f x - g x) xs = sumList f xs - sumList g xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; ring

lemma sl_congr {α : Type} (f g : α → Int) (xs : List α) (h : ∀ x, f x = g x) :
    sumList f xs = sumList g xs := by
  rw [show f = g from funext h]

lemma sr_add (m : Nat) (h k : Nat → Int) :
    sumRange m (fun r => h r + k r) = sumRange m h + sumRange m k := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

lemma sr_sub (m : Nat) (h k : Nat → Int) :
    sumRange m (fun r => h r - k r) = sumRange m h - sumRange m k := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

lemma sr_zero' (m : Nat) (h : Nat → Int) (hz : ∀ r, r < m → h r = 0) : sumRange m h = 0 := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun r hr => hz r (by omega)), hz m (by omega)]
    rfl

lemma sr_append (a b : Nat) (h : Nat → Int) :
    sumRange (a + b) h = sumRange a h + sumRange b (fun r => h (a + r)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [sumRange, ih]
    ring

lemma swap {α : Type} (m : Nat) (g : Nat → α → Int) (xs : List α) :
    sumRange m (fun r => sumList (g r) xs) = sumList (fun x => sumRange m (fun r => g r x)) xs := by
  induction xs with
  | nil => simp only [sumList]; exact sr_zero' m _ (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [sumList]
    rw [sr_add, ih]

lemma ind' (m : Nat) (a N c : Int) :
    sumRange m (fun r => if a = N + (r : Int) then c else 0) =
      if 0 ≤ a - N ∧ a - N < m then c else 0 := by
  induction m with
  | zero => simp only [sumRange]; split_ifs <;> omega
  | succ m ih => simp only [sumRange, ih]; push_cast; split_ifs <;> omega

lemma pt1 (s N Q w : Int) (hQ : 0 ≤ Q) :
    (if s < N + Q then w else 0) - (if s < N then w else 0) =
      if 0 ≤ s - N ∧ s - N < Q then w else 0 := by
  split_ifs <;> omega

lemma ptq (s n w : Int) :
    (if s < n + 1 then w else 0) - (if s < n then w else 0) = if s = n then w else 0 := by
  split_ifs <;> omega

lemma key (s R n Q : Int) (hQ : 0 < Q) (hR0 : 0 ≤ R) (hR : R < 2 * Q) :
    Q * s + R < n * Q ↔ (s < n ∧ ¬(s = n - 1 ∧ Q ≤ R)) := by
  rcases lt_trichotomy s (n - 1) with h | h | h
  · have h1 : Q * s ≤ Q * (n - 2) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    constructor
    · intro _; exact ⟨by omega, fun hh => by omega⟩
    · intro _; linarith
  · subst h
    constructor
    · intro h1
      refine ⟨by omega, fun hh => ?_⟩
      linarith [hh.2]
    · rintro ⟨_, h2⟩
      have : R < Q := by
        by_contra hc
        exact h2 ⟨rfl, by omega⟩
      linarith
  · have h1 : Q * n ≤ Q * s := mul_le_mul_of_nonneg_left (by omega) hQ.le
    constructor
    · intro h2; exfalso; linarith
    · rintro ⟨h2, _⟩; omega

lemma pt3 (a b n Q w : Int) (hQ : 0 < Q) :
    (if a + b < n * Q then w else 0) =
      (if Int.ediv a Q + Int.ediv b Q < n then w else 0) -
        (if Int.ediv a Q + Int.ediv b Q = n - 1 then
          (if Q ≤ Int.emod a Q + Int.emod b Q then w else 0) else 0) := by
  have ha : Q * Int.ediv a Q + Int.emod a Q = a := Int.mul_ediv_add_emod a Q
  have hb : Q * Int.ediv b Q + Int.emod b Q = b := Int.mul_ediv_add_emod b Q
  have ha0 : 0 ≤ Int.emod a Q := Int.emod_nonneg a hQ.ne'
  have hb0 : 0 ≤ Int.emod b Q := Int.emod_nonneg b hQ.ne'
  have ha1 : Int.emod a Q < Q := Int.emod_lt_of_pos a hQ
  have hb1 : Int.emod b Q < Q := Int.emod_lt_of_pos b hQ
  have e : a + b = Q * (Int.ediv a Q + Int.ediv b Q) + (Int.emod a Q + Int.emod b Q) := by
    linarith
  have hc : (a + b < n * Q) ↔ (Int.ediv a Q + Int.ediv b Q < n ∧
      ¬(Int.ediv a Q + Int.ediv b Q = n - 1 ∧ Q ≤ Int.emod a Q + Int.emod b Q)) := by
    rw [e]
    exact key _ _ n Q hQ (by omega) (by omega)
  simp only [hc]
  split_ifs <;> omega

lemma part1 (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) :
    stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n = blockSum f g Q n := by
  have hR : blockSum f g Q n = sumList (fun p => sumList (fun q => sumRange Q (fun r =>
      if p.1 + q.1 = n * (Q : Int) + (r : Int) then p.2 * q.2 else 0)) g) f := by
    unfold blockSum convEval
    simp only [swap]
  rw [hR]
  simp only [stepConv]
  rw [add_sub_add_left_eq_sub, ← sl_sub]
  apply sl_congr
  intro p
  try dsimp only
  rw [← sl_sub]
  apply sl_congr
  intro q
  try dsimp only
  rw [ind', add_mul, one_mul]
  exact pt1 _ _ _ _ (Int.natCast_nonneg Q)

lemma part2 (c0 : Int) (f g : Sparse) (Q : Nat) (n0 : Int) (l : Nat) :
    stepConv c0 f g (Q : Int) (n0 + (l : Int)) =
      stepConv c0 f g (Q : Int) n0 + sumRange l (fun t => blockSum f g Q (n0 + (t : Int))) := by
  induction l with
  | zero => simp [sumRange]
  | succ l ih =>
    have e := part1 c0 f g Q (n0 + l)
    rw [show n0 + ((l + 1 : ℕ) : Int) = n0 + l + 1 by push_cast; ring]
    simp only [sumRange]
    linarith

lemma part3a (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    stepConv c0 f g (Q : Int) n =
      quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) := by
  have hQ' : (0 : Int) < Q := by exact_mod_cast hQ
  simp only [stepConv, quotientStepConv, carryDefect]
  rw [add_sub_assoc]
  congr 1
  rw [← sl_sub]
  apply sl_congr
  intro p
  try dsimp only
  rw [← sl_sub]
  apply sl_congr
  intro q
  try dsimp only
  exact pt3 _ _ _ _ _ hQ'

lemma partq (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) :
    quotientStepConv c0 f g (Q : Int) (n + 1) - quotientStepConv c0 f g (Q : Int) n =
      quotientConv f g (Q : Int) n := by
  simp only [quotientStepConv, quotientConv]
  rw [add_sub_add_left_eq_sub, ← sl_sub]
  apply sl_congr
  intro p
  try dsimp only
  rw [← sl_sub]
  apply sl_congr
  intro q
  try dsimp only
  exact ptq _ _ _

lemma part3b (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    blockSum f g Q n =
      quotientConv f g (Q : Int) n + carryDefect f g (Q : Int) (n - 1) -
        carryDefect f g (Q : Int) n := by
  have e1 := part1 0 f g Q n
  have e2 := part3a 0 f g Q (n + 1) hQ
  have e3 := part3a 0 f g Q n hQ
  have e4 := partq 0 f g Q n
  rw [add_sub_cancel_right] at e2
  linarith

lemma split3 (Q M : Nat) (h2 : 2 * M ≤ Q) (h : Nat → Int) :
    sumRange Q h = sumRange M h + sumRange (Q - 2 * M) (fun r => h (M + r)) +
      sumRange M (fun r => h (Q - M + r)) := by
  have := sr_append (M + (Q - 2 * M)) M h
  rw [show M + (Q - 2 * M) + M = Q by omega] at this
  rw [this, sr_append M (Q - 2 * M) h]
  congr 1
  congr 1
  funext r
  congr 1
  omega

lemma part4a (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int) (h2 : 2 * M ≤ Q)
    (hw : ∀ r : Nat, M ≤ r → r < Q - M → w r = 1) :
    blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n := by
  have e1 : blockSum f g Q n - weightedBlockSum f g Q w n =
      sumRange Q (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))) := by
    unfold blockSum weightedBlockSum
    rw [← sr_sub]
    congr 1
    funext r
    ring
  rw [e1, split3 Q M h2, sr_zero' (Q - 2 * M) _ (fun r hr => by
    simp only [hw (M + r) (by omega) (by omega), sub_self, zero_mul]), add_zero]
  rfl

end SB311181

theorem OMA.solution : type_of% @OMA.S_mo_311181.main := by
  refine ⟨fun c0 f g Q n _ => SB311181.part1 c0 f g Q n,
    fun c0 f g Q l n0 _ => SB311181.part2 c0 f g Q n0 l,
    fun c0 f g Q n hQ => ⟨SB311181.part3a c0 f g Q n hQ, SB311181.part3b f g Q n hQ⟩,
    fun f g Q M w n h2 hw => ⟨SB311181.part4a f g Q M w n h2 hw, fun h1 h1' => ?_⟩, ?_⟩
  · have e := SB311181.part4a f g Q M w n h2 hw
    have hb : boundaryError f g Q M w n = 0 := by
      unfold boundaryError
      rw [SB311181.sr_zero' M _ (fun r hr => by simp only [h1 r hr, mul_zero]),
        SB311181.sr_zero' M _ (fun r hr => by simp only [h1' r hr, mul_zero]), add_zero]
    linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | decide | rfl
