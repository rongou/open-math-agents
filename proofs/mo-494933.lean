import OMAStatements.S_mo_494933

open OMA.S_mo_494933

namespace OMA.P_mo_494933

open Primrec

theorem pow_prim : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem tb_prim : Primrec₂ Nat.testBit := by
  have h : Primrec₂ (fun x i : ℕ => decide (x / 2 ^ i % 2 = 1)) :=
    Primrec.eq.decide.comp (nat_mod.comp (nat_div.comp fst (pow_prim.comp (const 2) snd))
      (const 2)) (const 1)
  exact Primrec₂.of_eq h (fun x i => (Nat.testBit_eq_decide_div_mod_eq (x := x) (i := i)).symm)

theorem PrimrecRel.fa {β : Type*} [Primcodable β] {R : ℕ → β → Prop} (hf : PrimrecRel R) :
    PrimrecRel fun n y ↦ ∀ x < n, R x y :=
  (hf.forall_mem_list.comp (list_range.comp fst) snd).of_eq (by simp)

theorem PrimrecRel.ex {β : Type*} [Primcodable β] {R : ℕ → β → Prop} (hf : PrimrecRel R) :
    PrimrecRel fun n y ↦ ∃ x < n, R x y :=
  (hf.exists_mem_list.comp (list_range.comp fst) snd).of_eq (by simp)

abbrev Ri (i : ℕ) (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1.testBit (x.2.2.1 / x.2.2.2.2.1 ^ i % x.2.2.2.2.1) =
    decide (i = x.2.1 ∨ i = (x.2.1 + 1) % x.2.2.2.1)

abbrev Re (e : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  y.2.2.2.2.testBit e = true ∧ ∀ i < y.2.2.1, Ri i (e, y)

abbrev Rj (j : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ e < 2 ^ z.2.2.1, Re e (j, z)

abbrev Rinj (i' : ℕ) (y : ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  y.2.1 / y.2.2.2.1 ^ y.1 % y.2.2.2.1 ≠ y.2.1 / y.2.2.2.1 ^ i' % y.2.2.2.1

abbrev Rinj1 (i : ℕ) (z : ℕ × ℕ × ℕ × ℕ) : Prop := ∀ i' < i, Rinj i' (i, z)

abbrev Rc (c : ℕ) (w : ℕ × ℕ × ℕ) : Prop :=
  (∀ i < w.1, Rinj1 i (c, w)) ∧ ∀ j < w.1, Rj j (c, w)

abbrev Rk (k : ℕ) (u : ℕ × ℕ) : Prop := 3 ≤ k ∧ ∃ c < u.1 ^ k, Rc c (k, u)

abbrev P (u : ℕ × ℕ) : Prop := ∃ k < u.1 + 1, Rk k u

abbrev R (H : ℕ) (q : ℕ × Bool) : Prop := (q.2 = true ∨ H.testBit 0 = false) ∧ ¬ P (q.1, H)

def generate (n : ℕ) (b : Bool) : List ℕ :=
  (List.range (2 ^ (2 ^ n))).filter (fun H => decide (R H (n, b)))

theorem hRi : PrimrecRel Ri := by
  have h1 : Primrec (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      p.2.1.testBit (p.2.2.2.1 / p.2.2.2.2.2.1 ^ p.1 % p.2.2.2.2.2.1)) :=
    tb_prim.comp (fst.comp snd) (nat_mod.comp (nat_div.comp (fst.comp (snd.comp (snd.comp snd)))
      (pow_prim.comp (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))) fst))
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
  have h2 : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      p.1 = p.2.2.1 ∨ p.1 = (p.2.2.1 + 1) % p.2.2.2.2.1) :=
    PrimrecPred.or (Primrec.eq.comp fst (fst.comp (snd.comp snd)))
      (Primrec.eq.comp fst (nat_mod.comp (nat_add.comp (fst.comp (snd.comp snd)) (const 1))
        (fst.comp (snd.comp (snd.comp (snd.comp snd))))))
  exact Primrec.eq.comp h1 h2.decide

theorem hRe : PrimrecRel Re := by
  have h1 : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) => p.2.2.2.2.2.testBit p.1 = true) :=
    Primrec.eq.comp (tb_prim.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))) fst) (const true)
  have h2 : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) => ∀ i < p.2.2.2.1, Ri i (p.1, p.2)) :=
    (PrimrecRel.fa hRi).comp (fst.comp (snd.comp (snd.comp snd))) (Primrec.pair fst snd)
  exact PrimrecPred.and h1 h2

theorem hRj : PrimrecRel Rj :=
  (PrimrecRel.ex hRe).comp (pow_prim.comp (const 2) (fst.comp (snd.comp (snd.comp snd))))
    (Primrec.pair fst snd)

theorem hRinj : PrimrecRel Rinj := by
  have h : PrimrecPred (fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) =>
      p.2.2.1 / p.2.2.2.2.1 ^ p.2.1 % p.2.2.2.2.1 = p.2.2.1 / p.2.2.2.2.1 ^ p.1 % p.2.2.2.2.1) :=
    Primrec.eq.comp
      (nat_mod.comp (nat_div.comp (fst.comp (snd.comp snd))
        (pow_prim.comp (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp snd)))
        (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
      (nat_mod.comp (nat_div.comp (fst.comp (snd.comp snd))
        (pow_prim.comp (fst.comp (snd.comp (snd.comp (snd.comp snd)))) fst))
        (fst.comp (snd.comp (snd.comp (snd.comp snd)))))
  exact h.not

theorem hRinj1 : PrimrecRel Rinj1 :=
  (PrimrecRel.fa hRinj).comp fst (Primrec.pair fst snd)

theorem hRc : PrimrecRel Rc :=
  PrimrecPred.and ((PrimrecRel.fa hRinj1).comp (fst.comp snd) (Primrec.pair fst snd))
    ((PrimrecRel.fa hRj).comp (fst.comp snd) (Primrec.pair fst snd))

theorem hRk : PrimrecRel Rk :=
  PrimrecPred.and (nat_le.comp (const 3) fst)
    ((PrimrecRel.ex hRc).comp (pow_prim.comp (fst.comp snd) fst) (Primrec.pair fst snd))

theorem hP : PrimrecPred P :=
  (PrimrecRel.ex hRk).comp (nat_add.comp fst (const 1)) (Primrec.pair fst snd)

theorem hR : PrimrecRel R :=
  PrimrecPred.and
    (PrimrecPred.or (Primrec.eq.comp (snd.comp snd) (const true))
      (Primrec.eq.comp (tb_prim.comp fst (const 0)) (const false)))
    (PrimrecPred.not (hP.comp (Primrec.pair (fst.comp snd) fst)))

theorem gen_prim : Primrec₂ generate := by
  have h := (PrimrecRel.listFilter hR).comp
    (list_range.comp (pow_prim.comp (const 2) (pow_prim.comp (const 2) fst))) (Primrec.pair fst snd)
  exact Primrec.of_eq h (fun p => rfl)

theorem digits_exist (n : ℕ) : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i < k, f i < n) →
    ∃ c < n ^ k, ∀ i < k, c / n ^ i % n = f i
  | 0, f, _ => ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, f, hf => by
    obtain ⟨c, hc, hd⟩ := digits_exist n k (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
    have h0 : f 0 < n := hf 0 (by omega)
    have hn : 0 < n := by omega
    refine ⟨f 0 + n * c, ?_, ?_⟩
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hc)
      rw [Nat.mul_succ] at this
      rw [pow_succ']
      omega
    · intro i hi
      cases i with
      | zero =>
        simp only [pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt h0
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        have : (f 0 + n * c) / n = c := by
          rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h0, zero_add]
        rw [this]
        exact hd i (by omega)

theorem key (n H : ℕ) : P (n, H) ↔ SpecialCycle n H := by
  simp only [P, Rk, Rc, Rj, Re, Ri, Rinj1, Rinj]
  constructor
  · rintro ⟨k, hk, h3, c, hc, hinj, hj⟩
    have hn : 0 < n := by omega
    refine ⟨k, h3, ⟨fun i => ⟨c / n ^ i.val % n, Nat.mod_lt _ hn⟩, ?_⟩, ?_⟩
    · intro a b hab
      have hab' : c / n ^ a.val % n = c / n ^ b.val % n := congrArg Fin.val hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hinj b.val b.isLt a.val h hab'.symm
      · exact hinj a.val a.isLt b.val h hab'
    · intro j
      obtain ⟨e, he, hH, hi⟩ := hj j.val j.isLt
      refine ⟨e, he, hH, fun i => ?_⟩
      have := hi i.val i.isLt
      change e.testBit (c / n ^ i.val % n) = true ↔ _
      rw [this]
      simp [Fin.ext_iff]
  · rintro ⟨k, h3, v, hv⟩
    have hkn : k ≤ n := by simpa using Fintype.card_le_of_embedding v
    obtain ⟨c, hc, hdig⟩ := digits_exist n k
      (fun i => if h : i < k then (v ⟨i, h⟩).val else 0)
      (fun i hi => by simp only [hi, dif_pos]; exact (v ⟨i, hi⟩).isLt)
    refine ⟨k, by omega, h3, c, hc, ?_, ?_⟩
    · intro i hi i' hi' heq
      rw [hdig i hi, hdig i' (by omega)] at heq
      simp only [hi, show i' < k by omega, dif_pos] at heq
      have := v.injective (Fin.ext heq)
      simp only [Fin.mk.injEq] at this
      omega
    · intro j hj
      obtain ⟨e, he, hH, hi⟩ := hv ⟨j, hj⟩
      refine ⟨e, he, hH, fun i hi' => ?_⟩
      rw [hdig i hi']
      simp only [hi', dif_pos]
      have := hi ⟨i, hi'⟩
      rw [Bool.eq_iff_iff]
      simpa [Fin.ext_iff] using this

end OMA.P_mo_494933

open OMA.P_mo_494933 in
theorem OMA.solution : type_of% @OMA.S_mo_494933.main := by
  refine ⟨generate, gen_prim.to_comp, fun n b => ⟨List.Nodup.filter _ List.nodup_range, fun H => ?_⟩⟩
  simp only [generate, List.mem_filter, List.mem_range, decide_eq_true_eq, R, ← key]
