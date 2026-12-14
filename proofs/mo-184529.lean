import OMAStatements.S_mo_184529

open OMA.S_mo_184529
namespace ChannelBlocks
private theorem bounded (x r : Stream) (n : ℕ) : errors x r n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [errors]; split <;> omega

private theorem block (x r : Stream) (a b flag : ℕ) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → (if x i = r i then 0 else 1) = flag) :
    errors x r b = errors x r a + (b-a)*flag := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [errors,ih (fun i hi hj => h i hi (by omega)),h b hab (by omega)]
    rw [show b+1-a = (b-a)+1 by omega, Nat.add_mul]
    omega

private def received (u v : Stream) (i : ℕ) : Bool :=
  match Nat.log 8 i % 4 with
  | 0 => u i
  | 1 => !(u i)
  | 2 => v i
  | _ => !(v i)

private theorem times (N j : ℕ) (hj : j < 4) : ∃ a ≥ N, 0 < a ∧
    ∀ i, a ≤ i → i < 8*a → Nat.log 8 i % 4 = j := by
  let m := 4*N+j
  have hb : m < 8^m := Nat.lt_pow_self (by decide)
  refine ⟨8^m, by dsimp [m] at *; omega, by positivity, ?_⟩
  intro i hlo hhi
  rw [Nat.log_eq_of_pow_le_of_lt_pow hlo (by simpa [pow_succ,mul_comm] using hhi)]
  dsimp [m]; omega

private theorem oscillates (u v x : Stream) (j : ℕ) (hj : j+1 < 4)
    (lo : ∀ i, Nat.log 8 i % 4 = j → x i = received u v i)
    (hi : ∀ i, Nat.log 8 i % 4 = j+1 → x i ≠ received u v i) :
    swings x (received u v) := by
  refine ⟨1/4,by norm_num,?_,?_⟩
  · intro N
    obtain ⟨a,ha,hp,h⟩ := times N j (by omega)
    have he := block x (received u v) a (8*a) 0 (by omega) (fun i hs ht => by simp [lo i (h i hs ht)])
    simp only [Nat.mul_zero,Nat.add_zero] at he
    have hle : (errors x (received u v) (8*a) : ℝ) ≤ a := by exact_mod_cast he.le.trans (bounded x _ a)
    refine ⟨8*a,by omega,?_⟩
    push_cast
    have hp' : (0:ℝ) < a := by exact_mod_cast hp
    linarith
  · intro N
    obtain ⟨a,ha,hp,h⟩ := times N (j+1) hj
    have he := block x (received u v) a (8*a) 1 (by omega) (fun i hs ht => by simp [hi i (h i hs ht)])
    have hle : 7*(a:ℝ) ≤ errors x (received u v) (8*a) := by
      exact_mod_cast (show 7*a ≤ errors x (received u v) (8*a) by omega)
    refine ⟨8*a,by omega,?_⟩
    push_cast
    have hp' : (0:ℝ) < a := by exact_mod_cast hp
    linarith

private theorem complementary (r : Stream) (n : ℕ) :
    errors (fun _ => false) r n + errors (fun _ => true) r n = n := by
  induction n with
  | zero => rfl
  | succ n ih => cases h : r n <;> simp [errors,h] <;> omega
end ChannelBlocks

open ChannelBlocks in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184529.main) := by
  rintro ⟨enc,dec,h⟩
  let u := enc (fun _ => false)
  let v := enc (fun _ => true)
  let r := received u v
  have hu : swings u r := oscillates u v u 0 (by decide)
    (fun i hi => by simp [received,hi]) (fun i hi => by simp [received,hi])
  have hv : swings v r := oscillates u v v 2 (by decide)
    (fun i hi => by simp [received,hi]) (fun i hi => by simp [received,hi])
  obtain ⟨d,hd,N,hN⟩ := h (fun _ => false) r hu
  obtain ⟨e,he,M,hM⟩ := h (fun _ => true) r hv
  let n := N+M+1
  have ha := hN n (by dsimp [n]; omega)
  have hb := hM n (by dsimp [n]; omega)
  have hc : (errors (fun _ => false) (dec r) n : ℝ) + errors (fun _ => true) (dec r) n = n := by
    exact_mod_cast complementary (dec r) n
  have hn : (0:ℝ) < n := by dsimp [n]; positivity
  nlinarith [mul_pos hd hn,mul_pos he hn]
