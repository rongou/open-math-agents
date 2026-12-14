import OMAReductions.R_oeis_a223734_R1_H3_R2
import Mathlib

namespace K5A223734

def zmA (g : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | z, k + 1 => (if Nat.gcd z g = 1 then 2 ^ (z * z) else 0) ||| zmA g (z + 1) k

theorem zmA_sound (g : Nat) : ∀ k z m, (zmA g z k).testBit m = true →
    ∃ w, z ≤ w ∧ Nat.gcd w g = 1 ∧ m = w * w := by
  intro k
  induction k with
  | zero =>
    intro z m h
    rw [show zmA g z 0 = 0 from rfl, Nat.zero_testBit] at h
    exact absurd h (by decide)
  | succ k ih =>
    intro z m h
    simp only [zmA, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · by_cases hg : Nat.gcd z g = 1
      · rw [if_pos hg, Nat.testBit_two_pow] at h
        exact ⟨z, Nat.le_refl _, hg, (of_decide_eq_true h).symm⟩
      · rw [if_neg hg, Nat.zero_testBit] at h
        exact absurd h (by decide)
    · obtain ⟨w, h1, h3, h4⟩ := ih (z + 1) m h
      exact ⟨w, by omega, h3, h4⟩

structure C4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def upd (q : C4) (M : Nat) : C4 :=
  ⟨q.a ||| M, q.b ||| (q.a &&& M), q.c ||| (q.b &&& M), q.d ||| (q.c &&& M)⟩

def tab (y : Nat) : List (Nat × Nat) :=
  ((List.range' 1 y).filter (fun d => y % d == 0)).map (fun d => (d, zmA d y (122 - y)))

def look (g : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, m) :: t => if d = g then m else look g t

def xsOf (y : Nat) : List Nat :=
  (List.range' 1 y).filter (fun x => Nat.ble (x * x + 2 * (y * y)) 14710)

def cntY (y : Nat) (T : List (Nat × Nat)) : List Nat → C4 → C4
  | [], q => q
  | x :: xs, q => cntY y T xs (upd q (look (Nat.gcd x y) T <<< (x * x + y * y)))

def cntAll : List Nat → C4 → C4
  | [], q => q
  | y :: ys, q => cntAll ys (cntY y (tab y) (xsOf y) q)

def chk (c : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | n, k + 1 => (n % 4 == 0 || n % 8 == 7 || c.testBit n) && chk c (n + 1) k

theorem chk_sound (c : Nat) : ∀ k a, chk c a k = true → ∀ n, a ≤ n → n < a + k →
    n % 4 ≠ 0 → n % 8 ≠ 7 → c.testBit n = true := by
  intro k
  induction k with
  | zero => intro a _ n h1 h2; omega
  | succ k ih =>
    intro a h n h1 h2 h3 h4
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · subst he
      rcases h.1 with (h5 | h5) | h5
      · exact absurd h5 h3
      · exact absurd h5 h4
      · exact h5
    · exact ih (a + 1) h.2 n (by omega) (by omega) h3 h4

def Q0 : C4 := ⟨0, 0, 0, 0⟩

def YS : List Nat := List.range' 1 86

theorem W : chk (cntAll YS Q0).d 6001 8710 = true := by decide +kernel

def mk (p : Nat × Nat) : Nat := look (Nat.gcd p.1 p.2) (tab p.2) <<< (p.1 * p.1 + p.2 * p.2)

def blk (y : Nat) : List (Nat × Nat) := (xsOf y).map (fun x => (x, y))

def PP : List (Nat × Nat) := YS.flatMap blk

def F (q : C4) (p : Nat × Nat) : C4 := upd q (mk p)

theorem cntY_eq (y : Nat) : ∀ xs q, cntY y (tab y) xs q = (xs.map (fun x => (x, y))).foldl F q := by
  intro xs
  induction xs with
  | nil => intro q; rfl
  | cons x xs ih => intro q; simp only [cntY, List.map_cons, List.foldl_cons]; rw [ih]; rfl

theorem cntAll_eq : ∀ ys q, cntAll ys q = (ys.flatMap blk).foldl F q := by
  intro ys
  induction ys with
  | nil => intro q; rfl
  | cons y ys ih =>
    intro q
    simp only [cntAll, List.flatMap_cons, List.foldl_append]
    rw [ih, cntY_eq]
    rfl

def bt (q : C4) (n : Nat) : Bool × Bool × Bool × Bool :=
  (q.a.testBit n, q.b.testBit n, q.c.testBit n, q.d.testBit n)

def levB : Bool × Bool × Bool × Bool → Nat
  | (a, b, c, d) => if d then 4 else if c then 3 else if b then 2 else if a then 1 else 0

def monoB : Bool × Bool × Bool × Bool → Bool
  | (a, b, c, d) => (!d || c) && (!c || b) && (!b || a)

def updB (s : Bool × Bool × Bool × Bool) (m : Bool) : Bool × Bool × Bool × Bool :=
  match s with
  | (a, b, c, d) => (a || m, b || (a && m), c || (b && m), d || (c && m))

theorem bt_upd (q : C4) (M n : Nat) : bt (upd q M) n = updB (bt q n) (M.testBit n) := by
  simp only [bt, upd, updB, Nat.testBit_or, Nat.testBit_and]

theorem updB_ok0 : ∀ a b c d m : Bool, monoB (a, b, c, d) = true →
    monoB (updB (a, b, c, d) m) = true ∧
      levB (updB (a, b, c, d) m) ≤ levB (a, b, c, d) + (if m = true then 1 else 0) := by
  decide

theorem updB_ok (s : Bool × Bool × Bool × Bool) (m : Bool) (h : monoB s = true) :
    monoB (updB s m) = true ∧ levB (updB s m) ≤ levB s + (if m = true then 1 else 0) := by
  obtain ⟨a, b, c, d⟩ := s
  exact updB_ok0 a b c d m h

theorem fold_ok (n : Nat) : ∀ (L : List (Nat × Nat)) (q : C4), monoB (bt q n) = true →
    monoB (bt (L.foldl F q) n) = true ∧
    levB (bt (L.foldl F q) n) ≤ levB (bt q n) + L.countP (fun p => (mk p).testBit n) := by
  intro L
  induction L with
  | nil => intro q h; exact ⟨h, Nat.le_add_right _ _⟩
  | cons p ps ih =>
    intro q h
    simp only [List.foldl_cons, List.countP_cons]
    have h1 := updB_ok (bt q n) ((mk p).testBit n) h
    rw [← bt_upd] at h1
    obtain ⟨h2, h3⟩ := ih (F q p) h1.1
    refine ⟨h2, ?_⟩
    have h4 := h1.2
    have e : F q p = upd q (mk p) := rfl
    rw [e] at h3 ⊢
    split at h4
    · rw [if_pos (by assumption)]; omega
    · rw [if_neg (by assumption)]; omega

theorem lev4 (q : C4) (n : Nat) (h : q.d.testBit n = true) : levB (bt q n) = 4 := by
  simp only [bt, levB, h, if_true]

theorem look_sound (g n : Nat) : ∀ T : List (Nat × Nat), (look g T).testBit n = true →
    ∃ m, (g, m) ∈ T ∧ m.testBit n = true := by
  intro T
  induction T with
  | nil =>
    intro h
    rw [show look g [] = 0 from rfl, Nat.zero_testBit] at h
    exact absurd h (by decide)
  | cons e t ih =>
    intro h
    obtain ⟨d, m⟩ := e
    simp only [look] at h
    by_cases hd : d = g
    · rw [if_pos hd] at h
      subst hd
      exact ⟨m, List.mem_cons_self, h⟩
    · rw [if_neg hd] at h
      obtain ⟨m', h1, h2⟩ := ih h
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩

theorem mk_sound (p : Nat × Nat) (n : Nat) (h : (mk p).testBit n = true) :
    ∃ z, p.2 ≤ z ∧ Nat.gcd z (Nat.gcd p.1 p.2) = 1 ∧ n = p.1 * p.1 + p.2 * p.2 + z * z := by
  simp only [mk, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨m, hm, hb⟩ := look_sound _ _ _ h2
  simp only [tab, List.mem_map] at hm
  obtain ⟨d, _, hdm⟩ := hm
  simp only [Prod.mk.injEq] at hdm
  obtain ⟨hd1, hd2⟩ := hdm
  subst hd1
  rw [← hd2] at hb
  obtain ⟨w, hw1, hw3, hw4⟩ := zmA_sound _ _ _ _ hb
  exact ⟨w, hw1, hw3, by omega⟩

def incrK : List (Nat × Nat) → Bool
  | a :: b :: t => Nat.blt (a.2 * 128 + a.1) (b.2 * 128 + b.1) && incrK (b :: t)
  | _ => true

theorem incrK_sound : ∀ a L, incrK (a :: L) = true →
    (∀ b ∈ L, a.2 * 128 + a.1 < b.2 * 128 + b.1) ∧ incrK L = true := by
  intro a L
  induction L generalizing a with
  | nil => intro _; exact ⟨fun b hb => absurd hb List.not_mem_nil, rfl⟩
  | cons b t ih =>
    intro h
    simp only [incrK, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, _⟩ := ih b h.2
    refine ⟨?_, h.2⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 (h1 c hc)

theorem incrK_nodup : ∀ L, incrK L = true → L.Nodup := by
  intro L
  induction L with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro h
    obtain ⟨h1, h2⟩ := incrK_sound a t h
    exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (h1 a hm), ih h2⟩

theorem PP_incr : incrK PP = true := by decide +kernel

theorem PP_ok : PP.all (fun p => Nat.blt 0 p.1 && Nat.ble p.1 p.2) = true := by decide +kernel

theorem core (n : Nat) (hn1 : 6000 < n) (hn2 : n ≤ 14710) (h4 : n % 4 ≠ 0) (h8 : n % 8 ≠ 7) :
    4 ≤ (PP.filter (fun p => (mk p).testBit n)).length ∧
    (PP.filter (fun p => (mk p).testBit n)).Nodup ∧
    ∀ p ∈ PP.filter (fun p => (mk p).testBit n), ∃ z, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ z ∧
      Nat.gcd p.1 (Nat.gcd p.2 z) = 1 ∧ n = p.1 * p.1 + p.2 * p.2 + z * z := by
  refine ⟨?_, List.Nodup.sublist List.filter_sublist (incrK_nodup PP PP_incr), ?_⟩
  · have hb := chk_sound (cntAll YS Q0).d 8710 6001 W n (by omega) (by omega) h4 h8
    rw [cntAll_eq] at hb
    have hf := fold_ok n PP Q0 (by simp only [bt, Q0, monoB, Nat.zero_testBit]; rfl)
    have hl := lev4 _ n hb
    have hq : levB (bt Q0 n) = 0 := by
      simp only [bt, Q0, levB, Nat.zero_testBit, Bool.false_eq_true, if_false]
    rw [← List.countP_eq_length_filter]
    unfold PP at hf ⊢
    omega
  · intro p hp
    rw [List.mem_filter] at hp
    have hok := List.all_eq_true.mp PP_ok p hp.1
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
    obtain ⟨z, hz1, hz2, hz3⟩ := mk_sound p n hp.2
    refine ⟨z, hok.1, hok.2, hz1, ?_, hz3⟩
    rw [← Nat.gcd_assoc, Nat.gcd_comm]
    exact hz2

theorem sq_mod (x : Nat) :
    (x % 2 = 0 ∧ (x * x) % 8 = 0) ∨ (x % 2 = 0 ∧ (x * x) % 8 = 4) ∨ (x % 2 = 1 ∧ (x * x) % 8 = 1) := by
  have h : (x * x) % 8 = ((x % 8) * (x % 8)) % 8 := Nat.mul_mod x x 8
  have h2 : x % 2 = (x % 8) % 2 := by omega
  have hx : x % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x % 8 = r at h h2 hx
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem norep (x y z n : Nat) (h : x * x + y * y + z * z = n) (hg : Nat.gcd x (Nat.gcd y z) = 1) :
    n % 4 ≠ 0 ∧ n % 8 ≠ 7 := by
  have hx := sq_mod x
  have hy := sq_mod y
  have hz := sq_mod z
  generalize x * x = X at hx h
  generalize y * y = Y at hy h
  generalize z * z = Z at hz h
  refine ⟨?_, by omega⟩
  intro h4
  have ex : x % 2 = 0 := by omega
  have ey : y % 2 = 0 := by omega
  have ez : z % 2 = 0 := by omega
  have hd : 2 ∣ Nat.gcd x (Nat.gcd y z) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ex)
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ey) (Nat.dvd_of_mod_eq_zero ez))
  rw [hg] at hd
  exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)

end K5A223734

theorem OMA.solution : OMA.R_oeis_a223734_R1_H3_R2.H4 := by
  unfold OMA.R_oeis_a223734_R1_H3_R2.H4
  intro n hn1 hn2 ht
  obtain ⟨_, he⟩ := ht
  have hfin : (OMA.S_oeis_a223734.reps n).Finite := by
    first
    | exact Set.finite_of_encard_eq_coe (k := 3) he
    | exact Set.finite_of_encard_le_coe (k := 3) he.le
  have hc3 : (hfin.toFinset.card : ℕ∞) = 3 := by
    rw [← hfin.encard_eq_coe_toFinset_card]
    exact he
  have hc : hfin.toFinset.card = 3 := by
    first
    | exact_mod_cast hc3
    | exact Nat.cast_injective hc3
    | simpa using hc3
  by_cases hm : n % 4 = 0 ∨ n % 8 = 7
  · obtain ⟨t, ht⟩ : hfin.toFinset.Nonempty := by
      first
      | exact Finset.card_pos.mp (by omega)
      | (rw [← Finset.card_pos]; omega)
    rw [hfin.mem_toFinset] at ht
    have ht' : 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
        t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 := ht
    obtain ⟨_, _, _, h4, h5⟩ := ht'
    have hr := K5A223734.norep t.1 t.2.1 t.2.2 n (by rw [← h4]; ring) h5
    omega
  · obtain ⟨hl, hnd, hp⟩ := K5A223734.core n hn1 hn2 (by omega) (by omega)
    have hsub : (List.filter (fun p => (K5A223734.mk p).testBit n) K5A223734.PP).toFinset ⊆
        hfin.toFinset.image (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1)) := by
      intro p hpL
      rw [List.mem_toFinset] at hpL
      obtain ⟨z, h1, h2, h3, h4, h5⟩ := hp p hpL
      rw [Finset.mem_image]
      refine ⟨(p.1, p.2, z), ?_, rfl⟩
      rw [hfin.mem_toFinset]
      show 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ z ∧ p.1 ^ 2 + p.2 ^ 2 + z ^ 2 = n ∧
        Nat.gcd p.1 (Nat.gcd p.2 z) = 1
      refine ⟨h1, h2, h3, ?_, h4⟩
      rw [h5]
      ring
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := hfin.toFinset) (f := fun t : ℕ × ℕ × ℕ => (t.1, t.2.1))
    rw [List.toFinset_card_of_nodup hnd] at h1
    omega
