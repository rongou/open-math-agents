import OMAStatements.S_mo_471751

open OMA.S_mo_471751

namespace OMA.P_mo_471751

/-! ### Section 1: Algebraic & Order Library for `ZInvP p` and `Cut hp`, plus Part 1 -/

private lemma zInvPAdd_assoc {p : Nat} (a b c : ZInvP p) :
    zInvPAdd (zInvPAdd a b) c = zInvPAdd a (zInvPAdd b c) := by
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc => ?_
  apply Quot.sound
  show ((ra.num * (p : Int) ^ rb.exp + rb.num * (p : Int) ^ ra.exp) * (p : Int) ^ rc.exp +
         rc.num * (p : Int) ^ (ra.exp + rb.exp)) * (p : Int) ^ (ra.exp + (rb.exp + rc.exp)) =
       (ra.num * (p : Int) ^ (rb.exp + rc.exp) +
         (rb.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ rb.exp) * (p : Int) ^ ra.exp) *
         (p : Int) ^ (ra.exp + rb.exp + rc.exp)
  have hpow : ∀ m n : Nat, (p : Int) ^ (m + n) = (p : Int) ^ m * (p : Int) ^ n := fun m n => Int.pow_add _ m n
  simp only [hpow, Int.add_mul]
  have e1 : ra.num * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
            ra.num * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
  have e2 : rb.num * (p : Int) ^ ra.exp * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
            rb.num * (p : Int) ^ rc.exp * (p : Int) ^ ra.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
  have e3 : rc.num * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp) * ((p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp)) =
            rc.num * (p : Int) ^ rb.exp * (p : Int) ^ ra.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp) := by ac_rfl
  rw [e1, e2, e3]; omega

private lemma zInvPAdd_comm {p : Nat} (a b : ZInvP p) :
    zInvPAdd a b = zInvPAdd b a := by
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => ?_
  apply Quot.sound
  show (ra.num * (p : Int) ^ rb.exp + rb.num * (p : Int) ^ ra.exp) * (p : Int) ^ (rb.exp + ra.exp) =
       (rb.num * (p : Int) ^ ra.exp + ra.num * (p : Int) ^ rb.exp) * (p : Int) ^ (ra.exp + rb.exp)
  rw [Int.add_comm (ra.num * _), Nat.add_comm rb.exp ra.exp]

private lemma zInvPAdd_zero {p : Nat} (a : ZInvP p) :
    zInvPAdd a zInvPZero = a := by
  refine Quot.inductionOn a fun ra => ?_
  apply Quot.sound
  show (ra.num * (p : Int) ^ 0 + 0 * (p : Int) ^ ra.exp) * (p : Int) ^ ra.exp =
       ra.num * (p : Int) ^ (ra.exp + 0)
  simp only [Int.pow_zero, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.add_zero]

private lemma zInvPZero_add {p : Nat} (a : ZInvP p) :
    zInvPAdd zInvPZero a = a := by
  rw [zInvPAdd_comm, zInvPAdd_zero]

private lemma zInvPAdd_neg {p : Nat} (a : ZInvP p) :
    zInvPAdd a (zInvPNeg a) = zInvPZero := by
  refine Quot.inductionOn a fun ra => ?_
  apply Quot.sound
  show (ra.num * (p : Int) ^ ra.exp + (-ra.num) * (p : Int) ^ ra.exp) * (p : Int) ^ 0 =
       0 * (p : Int) ^ (ra.exp + ra.exp)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private lemma zInvPNeg_add {p : Nat} (a : ZInvP p) :
    zInvPAdd (zInvPNeg a) a = zInvPZero := by
  rw [zInvPAdd_comm, zInvPAdd_neg]

private lemma zInvPNeg_neg {p : Nat} (a : ZInvP p) :
    zInvPNeg (zInvPNeg a) = a := by
  refine Quot.inductionOn a fun ra => ?_
  apply Quot.sound
  show (- -ra.num) * (p : Int) ^ ra.exp = ra.num * (p : Int) ^ ra.exp
  rw [Int.neg_neg]

private lemma zInvPNeg_add_distrib {p : Nat} (a b : ZInvP p) :
    zInvPNeg (zInvPAdd a b) = zInvPAdd (zInvPNeg a) (zInvPNeg b) := by
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => ?_
  apply Quot.sound
  show (-(ra.num * (p : Int) ^ rb.exp + rb.num * (p : Int) ^ ra.exp)) * (p : Int) ^ (ra.exp + rb.exp) =
       ((-ra.num) * (p : Int) ^ rb.exp + (-rb.num) * (p : Int) ^ ra.exp) * (p : Int) ^ (ra.exp + rb.exp)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

private lemma zInvPAdd_cancel_right {p : Nat} {a b c : ZInvP p}
    (h : zInvPAdd a c = zInvPAdd b c) : a = b := by
  have h1 := congrArg (fun x => zInvPAdd x (zInvPNeg c)) h
  rw [zInvPAdd_assoc, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero, zInvPAdd_zero] at h1
  exact h1

private lemma zInvPLe_refl {p : Nat} (hp : 2 ≤ p) (a : ZInvP p) : zInvPLe hp a a :=
  Quot.inductionOn a fun _ => Int.le_refl _

private lemma zInvPLe_trans {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (hab : zInvPLe hp a b) (hbc : zInvPLe hp b c) : zInvPLe hp a c := by
  revert hab hbc
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc hab hbc => ?_
  have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (hpow rc.exp))
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (hpow ra.exp))
  have hm : rb.num * (p : Int) ^ ra.exp * (p : Int) ^ rc.exp =
            rb.num * (p : Int) ^ rc.exp * (p : Int) ^ ra.exp := by ac_rfl
  rw [hm] at h1
  have h3 := Int.le_trans h1 h2
  have hl : ra.num * (p : Int) ^ rb.exp * (p : Int) ^ rc.exp =
            ra.num * (p : Int) ^ rc.exp * (p : Int) ^ rb.exp := by ac_rfl
  have hr : rc.num * (p : Int) ^ rb.exp * (p : Int) ^ ra.exp =
            rc.num * (p : Int) ^ ra.exp * (p : Int) ^ rb.exp := by ac_rfl
  rw [hl, hr] at h3
  exact Int.le_of_mul_le_mul_right h3 (hpow rb.exp)

private lemma zInvPLe_antisymm {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (hab : zInvPLe hp a b) (hba : zInvPLe hp b a) : a = b := by
  revert hab hba
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb hab hba => ?_
  exact Quot.sound (Int.le_antisymm hab hba)

private lemma zInvPLe_total {p : Nat} (hp : 2 ≤ p) (a b : ZInvP p) :
    zInvPLe hp a b ∨ zInvPLe hp b a :=
  Quot.inductionOn a fun ra => Quot.inductionOn b fun rb =>
    Int.le_total (ra.num * (p : Int) ^ rb.exp) (rb.num * (p : Int) ^ ra.exp)

private lemma zInvPLt_of_not_le {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (h : ¬ zInvPLe hp b a) : zInvPLt hp a b := by
  revert h
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb h => ?_
  have hlt : ra.num * (p : Int) ^ rb.exp < rb.num * (p : Int) ^ ra.exp := Int.lt_of_not_ge h
  refine ⟨Int.le_of_lt hlt, fun heq => h ?_⟩
  rw [heq]; exact zInvPLe_refl hp _

private lemma zInvPLt_irrefl {p : Nat} (hp : 2 ≤ p) {a : ZInvP p} : ¬ zInvPLt hp a a :=
  fun h => h.2 rfl

private lemma zInvPLt_of_lt_of_le {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (hab : zInvPLt hp a b) (hbc : zInvPLe hp b c) : zInvPLt hp a c :=
  ⟨zInvPLe_trans hp hab.1 hbc, fun heq => hab.2 (zInvPLe_antisymm hp hab.1 (heq ▸ hbc))⟩

private lemma zInvPLt_of_le_of_lt {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (hab : zInvPLe hp a b) (hbc : zInvPLt hp b c) : zInvPLt hp a c :=
  ⟨zInvPLe_trans hp hab hbc.1, fun heq => hbc.2 (zInvPLe_antisymm hp hbc.1 (heq ▸ hab))⟩

private lemma zInvPLt_trans {p : Nat} (hp : 2 ≤ p) {a b c : ZInvP p}
    (hab : zInvPLt hp a b) (hbc : zInvPLt hp b c) : zInvPLt hp a c :=
  zInvPLt_of_lt_of_le hp hab hbc.1

private lemma zInvPLe_add_iff {p : Nat} (hp : 2 ≤ p) (a b c : ZInvP p) :
    zInvPLe hp (zInvPAdd a c) (zInvPAdd b c) ↔ zInvPLe hp a b := by
  refine Quot.inductionOn a fun ra => Quot.inductionOn b fun rb => Quot.inductionOn c fun rc => ?_
  have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
  show (ra.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ ra.exp) * (p : Int) ^ (rb.exp + rc.exp) ≤
       (rb.num * (p : Int) ^ rc.exp + rc.num * (p : Int) ^ rb.exp) * (p : Int) ^ (ra.exp + rc.exp) ↔
       ra.num * (p : Int) ^ rb.exp ≤ rb.num * (p : Int) ^ ra.exp
  rw [Int.add_mul, Int.add_mul, Int.pow_add, Int.pow_add]
  have e1 : ra.num * (p : Int) ^ rc.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) =
            (ra.num * (p : Int) ^ rb.exp) * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) := by ac_rfl
  have e2 : rb.num * (p : Int) ^ rc.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rc.exp) =
            (rb.num * (p : Int) ^ ra.exp) * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) := by ac_rfl
  have e3 : rc.num * (p : Int) ^ ra.exp * ((p : Int) ^ rb.exp * (p : Int) ^ rc.exp) =
            rc.num * (p : Int) ^ rb.exp * ((p : Int) ^ ra.exp * (p : Int) ^ rc.exp) := by ac_rfl
  rw [e1, e2, e3]
  constructor
  · intro h
    have h' : (ra.num * (p : Int) ^ rb.exp) * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) ≤
              (rb.num * (p : Int) ^ ra.exp) * ((p : Int) ^ rc.exp * (p : Int) ^ rc.exp) := by omega
    exact Int.le_of_mul_le_mul_right h' (Int.mul_pos (hpow rc.exp) (hpow rc.exp))
  · intro h
    have h' := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos (hpow rc.exp) (hpow rc.exp)))
    omega

private lemma zInvPAdd_le_add {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
    (hab : zInvPLe hp a b) (hcd : zInvPLe hp c d) :
    zInvPLe hp (zInvPAdd a c) (zInvPAdd b d) := by
  have h1 : zInvPLe hp (zInvPAdd a c) (zInvPAdd b c) := (zInvPLe_add_iff hp a b c).mpr hab
  have h2 : zInvPLe hp (zInvPAdd c b) (zInvPAdd d b) := (zInvPLe_add_iff hp c d b).mpr hcd
  rw [zInvPAdd_comm c b, zInvPAdd_comm d b] at h2
  exact zInvPLe_trans hp h1 h2

private lemma zInvPAdd_lt_add_right {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p} (c : ZInvP p)
    (hab : zInvPLt hp a b) : zInvPLt hp (zInvPAdd a c) (zInvPAdd b c) := by
  refine ⟨(zInvPLe_add_iff hp a b c).mpr hab.1, fun heq => hab.2 (zInvPAdd_cancel_right heq)⟩

private lemma zInvPAdd_lt_add {p : Nat} (hp : 2 ≤ p) {a b c d : ZInvP p}
    (hab : zInvPLt hp a b) (hcd : zInvPLt hp c d) :
    zInvPLt hp (zInvPAdd a c) (zInvPAdd b d) := by
  have h1 := zInvPAdd_lt_add_right hp c hab
  have h2 := zInvPAdd_lt_add_right hp b hcd
  rw [zInvPAdd_comm c b, zInvPAdd_comm d b] at h2
  exact zInvPLt_trans hp h1 h2

private lemma zInvPLe_add_right {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
    (hδ : zInvPLe hp zInvPZero δ) : zInvPLe hp γ (zInvPAdd γ δ) := by
  have h := (zInvPLe_add_iff hp zInvPZero δ γ).mpr hδ
  rwa [zInvPAdd_comm zInvPZero γ, zInvPAdd_zero, zInvPAdd_comm δ γ] at h

private lemma zInvPLt_add_right {p : Nat} (hp : 2 ≤ p) {γ δ : ZInvP p}
    (hδ : zInvPLt hp zInvPZero δ) : zInvPLt hp γ (zInvPAdd γ δ) := by
  have h := zInvPAdd_lt_add_right hp γ hδ
  rwa [zInvPAdd_comm zInvPZero γ, zInvPAdd_zero, zInvPAdd_comm δ γ] at h

private lemma zInvP_sub_nonneg {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (hab : zInvPLe hp a b) : zInvPLe hp zInvPZero (zInvPAdd b (zInvPNeg a)) := by
  have h := (zInvPLe_add_iff hp a b (zInvPNeg a)).mpr hab
  rwa [zInvPAdd_neg] at h

private lemma zInvP_sub_pos {p : Nat} (hp : 2 ≤ p) {a b : ZInvP p}
    (hab : zInvPLt hp a b) : zInvPLt hp zInvPZero (zInvPAdd b (zInvPNeg a)) := by
  have h := zInvPAdd_lt_add_right hp (zInvPNeg a) hab
  rwa [zInvPAdd_neg] at h

private lemma zInvP_div_p_pos {p : Nat} (hp : 2 ≤ p) {ε : ZInvP p}
    (hε : zInvPLt hp zInvPZero ε) :
    ∃ ε', zInvPLt hp zInvPZero ε' ∧ zInvPLe hp (zInvPAdd ε' ε') ε := by
  revert hε
  refine Quot.inductionOn ε fun r h => ?_
  have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
  have hr_pos : 0 < r.num := by
    have hle : (0 : Int) * (p : Int) ^ r.exp ≤ r.num * (p : Int) ^ 0 := h.1
    simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hle
    exact (Int.lt_or_eq_of_le hle).resolve_right fun heq => h.2 (Quot.sound (by
      show (0 : Int) * (p : Int) ^ r.exp = r.num * (p : Int) ^ 0; rw [← heq]; simp))
  refine ⟨zInvPMk r.num (r.exp + 1), ⟨?_, ?_⟩, ?_⟩
  · show (0 : Int) * (p : Int) ^ (r.exp + 1) ≤ r.num * (p : Int) ^ 0
    simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
  · intro heq
    have h0 : zInvPLe hp (zInvPMk r.num (r.exp + 1)) zInvPZero :=
      heq ▸ zInvPLe_refl hp (zInvPMk r.num (r.exp + 1))
    change r.num * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ (r.exp + 1) at h0
    simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at h0; omega
  · show (r.num * (p : Int) ^ (r.exp + 1) + r.num * (p : Int) ^ (r.exp + 1)) * (p : Int) ^ r.exp ≤
         r.num * (p : Int) ^ (r.exp + 1 + (r.exp + 1))
    have h1 : (r.num * (p : Int) ^ (r.exp + 1) + r.num * (p : Int) ^ (r.exp + 1)) * (p : Int) ^ r.exp =
              2 * (r.num * (p : Int) ^ (r.exp + 1) * (p : Int) ^ r.exp) := by
      rw [Int.add_mul]; omega
    have h2 : r.num * (p : Int) ^ (r.exp + 1 + (r.exp + 1)) =
              (p : Int) * (r.num * (p : Int) ^ (r.exp + 1) * (p : Int) ^ r.exp) := by
      rw [Int.pow_add, Int.pow_succ]; ac_rfl
    rw [h1, h2]
    exact Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (p : Int))
      (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hr_pos) (Int.le_of_lt (hpow _))) (Int.le_of_lt (hpow _)))

private lemma zInvP_one_pos {p : Nat} (hp : 2 ≤ p) : zInvPLt hp zInvPZero (zInvPMk 1 0) := by
  refine ⟨?_, ?_⟩
  · show (0 : Int) * (p : Int) ^ 0 ≤ 1 * (p : Int) ^ 0
    simp only [Int.pow_zero, Int.mul_one]; omega
  · intro heq
    have h0 : zInvPLe hp (zInvPMk 1 0) zInvPZero :=
      heq ▸ zInvPLe_refl hp (zInvPMk 1 0)
    change (1 : Int) * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ 0 at h0
    simp only [Int.pow_zero, Int.mul_one] at h0; omega

private lemma cut_ext {p : Nat} {hp : 2 ≤ p} {U V : Cut hp}
    (h : ∀ a, U.mem a ↔ V.mem a) : U = V := by
  cases U; cases V
  simp only [Cut.mk.injEq]
  exact funext fun a => propext (h a)

private lemma cutAdd_assoc_thm {p : Nat} (hp : 2 ≤ p) (U V W : Cut hp) :
    cutAdd hp (cutAdd hp U V) W = cutAdd hp U (cutAdd hp V W) := by
  apply cut_ext; intro γ; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hsum⟩
    exact ⟨a, zInvPAdd b c, ha, ⟨b, c, hb, hc, rfl⟩, by rw [← zInvPAdd_assoc, hab, hsum]⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hsum⟩
    exact ⟨zInvPAdd a b, c, ⟨a, b, ha, hb, rfl⟩, hc, by rw [zInvPAdd_assoc, hbc, hsum]⟩

private lemma cutAdd_comm_thm {p : Nat} (hp : 2 ≤ p) (U V : Cut hp) :
    cutAdd hp U V = cutAdd hp V U := by
  apply cut_ext; intro γ; constructor
  · rintro ⟨a, b, ha, hb, hsum⟩
    exact ⟨b, a, hb, ha, by rw [zInvPAdd_comm, hsum]⟩
  · rintro ⟨b, a, hb, ha, hsum⟩
    exact ⟨a, b, ha, hb, by rw [zInvPAdd_comm, hsum]⟩

private lemma cutZero_add_thm {p : Nat} (hp : 2 ≤ p) (U : Cut hp) :
    cutAdd hp (cutZero hp) U = U := by
  apply cut_ext; intro γ; constructor
  · rintro ⟨a, b, ha, hb, hsum⟩
    have hle : zInvPLe hp b γ := by
      have h := zInvPLe_add_right hp ha.1 (γ := b)
      rwa [zInvPAdd_comm b a, hsum] at h
    exact U.upward b γ hb hle
  · intro hγ
    obtain ⟨b, hb, hlt⟩ := U.open_cut γ hγ
    refine ⟨zInvPAdd γ (zInvPNeg b), b, zInvP_sub_pos hp hlt, hb, ?_⟩
    rw [zInvPAdd_assoc, zInvPNeg_add, zInvPAdd_zero]

private lemma cutAdd_neg_cancel_thm {p : Nat} (hp : 2 ≤ p) (U : Cut hp) :
    cutAdd hp U (cutNeg hp U) = cutZero hp := by
  apply cut_ext; intro γ; constructor
  · rintro ⟨a, c, ha, ⟨b, hb, hlt⟩, hsum⟩
    have hba : zInvPLt hp b a := zInvPLt_of_not_le hp fun hab => hb (U.upward a b ha hab)
    have hca : zInvPLt hp (zInvPNeg c) a := zInvPLt_trans hp hlt hba
    have h0 := zInvPAdd_lt_add_right hp c hca
    rw [zInvPNeg_add, hsum] at h0
    exact h0
  · intro hγ
    obtain ⟨a, b, ha, hb, hlt⟩ := U.located γ hγ
    refine ⟨a, zInvPAdd γ (zInvPNeg a), ha, ⟨b, hb, ?_⟩, ?_⟩
    · have h1 := zInvPAdd_lt_add_right hp (zInvPNeg γ) hlt
      rw [zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero] at h1
      have h2 : zInvPNeg (zInvPAdd γ (zInvPNeg a)) = zInvPAdd a (zInvPNeg γ) := by
        rw [zInvPNeg_add_distrib, zInvPNeg_neg, zInvPAdd_comm]
      rwa [h2]
    · rw [zInvPAdd_comm γ (zInvPNeg a), ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]

private lemma principalCut_add_thm {p : Nat} (hp : 2 ≤ p) (α β : ZInvP p) :
    cutAdd hp (principalCut hp α) (principalCut hp β) = principalCut hp (zInvPAdd α β) := by
  apply cut_ext; intro γ; constructor
  · rintro ⟨a, b, ha, hb, hsum⟩
    rw [← hsum]
    exact zInvPAdd_lt_add hp ha hb
  · intro hγ
    have hpos : zInvPLt hp zInvPZero (zInvPAdd γ (zInvPNeg (zInvPAdd α β))) :=
      zInvP_sub_pos hp hγ
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos hp hpos
    refine ⟨zInvPAdd α ε', zInvPAdd γ (zInvPNeg (zInvPAdd α ε')),
      zInvPLt_add_right hp hε'_pos, ?_, ?_⟩
    · have h1 : zInvPLt hp ε' (zInvPAdd γ (zInvPNeg (zInvPAdd α β))) :=
        zInvPLt_of_lt_of_le hp (zInvPLt_add_right hp hε'_pos) h2ε'
      have h2 := zInvPAdd_lt_add_right hp (zInvPAdd β (zInvPNeg (zInvPAdd α ε'))) h1
      have hL : zInvPAdd ε' (zInvPAdd β (zInvPNeg (zInvPAdd α ε'))) =
                zInvPAdd β (zInvPNeg α) := by
        rw [zInvPNeg_add_distrib, zInvPAdd_comm ε', zInvPAdd_assoc,
            zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg ε'), zInvPAdd_neg, zInvPAdd_zero]
      have hR : zInvPAdd (zInvPAdd γ (zInvPNeg (zInvPAdd α β))) (zInvPAdd β (zInvPNeg (zInvPAdd α ε'))) =
                zInvPAdd (zInvPAdd γ (zInvPNeg (zInvPAdd α ε'))) (zInvPNeg α) := by
        rw [zInvPNeg_add_distrib α β]
        calc zInvPAdd (zInvPAdd γ (zInvPAdd (zInvPNeg α) (zInvPNeg β))) (zInvPAdd β (zInvPNeg (zInvPAdd α ε')))
            = zInvPAdd γ (zInvPAdd (zInvPNeg α) (zInvPAdd (zInvPAdd (zInvPNeg β) β) (zInvPNeg (zInvPAdd α ε')))) := by
                simp only [zInvPAdd_assoc]
          _ = zInvPAdd γ (zInvPAdd (zInvPNeg α) (zInvPNeg (zInvPAdd α ε'))) := by
                rw [zInvPNeg_add, zInvPZero_add]
          _ = zInvPAdd (zInvPAdd γ (zInvPNeg (zInvPAdd α ε'))) (zInvPNeg α) := by
                rw [zInvPAdd_comm (zInvPNeg α), ← zInvPAdd_assoc]
      rw [hL, hR] at h2
      have h3 := zInvPAdd_lt_add_right hp α h2
      rwa [zInvPAdd_assoc, zInvPNeg_add, zInvPAdd_zero,
           zInvPAdd_assoc, zInvPNeg_add, zInvPAdd_zero] at h3
    · rw [zInvPAdd_comm γ _, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]

private lemma principalCut_inj_thm {p : Nat} (hp : 2 ≤ p) (α β : ZInvP p)
    (h : principalCut hp α = principalCut hp β) : α = β := by
  apply zInvPLe_antisymm hp
  · cases zInvPLe_total hp α β with
    | inl hle => exact hle
    | inr hba =>
        cases zInvPLe_total hp α β with
        | inl hle => exact hle
        | inr _ =>
            by_cases heq : α = β
            · rw [heq]; exact zInvPLe_refl hp β
            · have hlt : zInvPLt hp β α := ⟨hba, fun h' => heq h'.symm⟩
              have hmem : (principalCut hp β).mem α := hlt
              rw [← h] at hmem
              exact False.elim (zInvPLt_irrefl hp hmem)
  · cases zInvPLe_total hp β α with
    | inl hle => exact hle
    | inr hab =>
        by_cases heq : β = α
        · rw [heq]; exact zInvPLe_refl hp α
        · have hlt : zInvPLt hp α β := ⟨hab, fun h' => heq h'.symm⟩
          have hmem : (principalCut hp α).mem β := hlt
          rw [h] at hmem
          exact False.elim (zInvPLt_irrefl hp hmem)

/-! ### Section 2: General `GrMod` & `grTensor` Infrastructure, `I ≅^a R`, `I ⊗ I ≅ I`, and `J_U ⊗ J_V ≅^a J_{U+V}` -/

private lemma grMod_add_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (x : M.V γ) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma grMod_neg_add {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (x : M.V γ) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg_cancel]

private lemma grMod_add_cancel_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} {x y z : M.V γ} (h : M.add x z = M.add y z) : x = y := by
  have h1 := congrArg (fun w => M.add w (M.neg z)) h
  rw [M.add_assoc, M.add_assoc, M.add_neg_cancel, grMod_add_zero, grMod_add_zero] at h1
  exact h1

private lemma grMod_hom_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (f : GrModHom M N) {γ : ZInvP p} :
    f.f (M.zero (γ := γ)) = N.zero := by
  have h : N.add (f.f (M.zero (γ := γ))) (f.f (M.zero (γ := γ))) =
           N.add N.zero (f.f (M.zero (γ := γ))) := by
    rw [← f.map_add, M.zero_add, N.zero_add]
  exact grMod_add_cancel_right N h

private lemma grMod_hom_neg {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (f : GrModHom M N) {γ : ZInvP p} (x : M.V γ) :
    f.f (M.neg x) = N.neg (f.f x) := by
  have h : N.add (f.f (M.neg x)) (f.f x) = N.add (N.neg (f.f x)) (f.f x) := by
    rw [← f.map_add, grMod_neg_add, grMod_hom_zero, grMod_neg_add]
  exact grMod_add_cancel_right N h

private lemma grMod_act_zero_el {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) :
    M.act hδ (M.zero (γ := γ)) = M.zero := by
  have h : M.add (M.act hδ (M.zero (γ := γ))) (M.act hδ (M.zero (γ := γ))) =
           M.add M.zero (M.act hδ (M.zero (γ := γ))) := by
    rw [← M.act_add, M.zero_add, M.zero_add]
  exact grMod_add_cancel_right M h

private lemma grMod_zero_smul {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (x : M.V γ) : M.smul 0 x = M.zero := by
  have h : M.add (M.smul 0 x) (M.smul 0 x) = M.add M.zero (M.smul 0 x) := by
    rw [← M.add_smul, zero_add, M.zero_add]
  exact grMod_add_cancel_right M h

private lemma grMod_smul_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (c : k) : M.smul c (M.zero (γ := γ)) = M.zero := by
  have h : M.add (M.smul c (M.zero (γ := γ))) (M.smul c (M.zero (γ := γ))) =
           M.add M.zero (M.smul c (M.zero (γ := γ))) := by
    rw [← M.smul_add, M.zero_add, M.zero_add]
  exact grMod_add_cancel_right M h

private lemma grMod_neg_one_smul {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (x : M.V γ) : M.smul (-1) x = M.neg x := by
  have h : M.add (M.smul (-1) x) x = M.add (M.neg x) x := by
    calc M.add (M.smul (-1) x) x
        = M.add (M.smul (-1) x) (M.smul 1 x) := by rw [M.one_smul]
      _ = M.smul (-1 + 1) x := (M.add_smul (-1) 1 x).symm
      _ = M.zero := by rw [neg_add_cancel, grMod_zero_smul]
      _ = M.add (M.neg x) x := (grMod_neg_add M x).symm
  exact grMod_add_cancel_right M h

private lemma grMod_act_neg {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) (x : M.V γ) :
    M.act hδ (M.neg x) = M.neg (M.act hδ x) := by
  rw [← grMod_neg_one_smul, M.act_smul, grMod_neg_one_smul]

private def grModHomId {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) : GrModHom M M where
  f x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

private def grModHomComp {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp} (g : GrModHom N K) (f : GrModHom M N) : GrModHom M K where
  f x := g.f (f.f x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul c x := by rw [f.map_smul, g.map_smul]
  map_act hδ x := by rw [f.map_act, g.map_act]

private lemma isAlmostIso_id {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) : IsAlmostIso (grModHomId M) :=
  ⟨fun x h _ hε => by change x = M.zero at h; rw [h, grMod_act_zero_el],
   fun y _ hε => ⟨M.act hε.1 y, rfl⟩⟩

private lemma grMod_act_eq_deg {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ δ₁ δ₂ : ZInvP p}
    (h1 : zInvPLe hp zInvPZero δ₁) (h2 : zInvPLe hp zInvPZero δ₂)
    (heq : δ₁ = δ₂) (x : M.V γ) :
    congrArg (zInvPAdd γ) heq ▸ M.act h1 x = M.act h2 x := by
  cases heq; rfl

private lemma grMod_act_three {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ δ₁ δ₂ δ₃ δ : ZInvP p}
    (h1 : zInvPLe hp zInvPZero δ₁) (h2 : zInvPLe hp zInvPZero δ₂)
    (h3 : zInvPLe hp zInvPZero δ₃) (h : zInvPLe hp zInvPZero δ)
    (hsum : zInvPAdd (zInvPAdd δ₁ δ₂) δ₃ = δ)
    (heq : zInvPAdd (zInvPAdd (zInvPAdd γ δ₁) δ₂) δ₃ = zInvPAdd γ δ)
    (x : M.V γ) :
    heq ▸ M.act h3 (M.act h2 (M.act h1 x)) = M.act h x := by
  have h12 : zInvPLe hp zInvPZero (zInvPAdd δ₁ δ₂) := by
    have := zInvPAdd_le_add hp h1 h2; rwa [zInvPAdd_zero] at this
  have h123 : zInvPLe hp zInvPZero (zInvPAdd (zInvPAdd δ₁ δ₂) δ₃) := by
    have := zInvPAdd_le_add hp h12 h3; rwa [zInvPAdd_zero] at this
  have hcast_act : ∀ {a b : ZInvP p} (e : a = b) (u : M.V a),
      M.act h3 (e ▸ u) = congrArg (fun t => zInvPAdd t δ₃) e ▸ M.act h3 u := by
    intro _ _ e _; cases e; rfl
  have hmerge : ∀ {a b c : ZInvP p} (e1 : a = b) (e2 : b = c) (u : M.V a),
      e2 ▸ (e1 ▸ u) = (e1.trans e2) ▸ u := by
    intro _ _ _ e1 e2 _; cases e1; cases e2; rfl
  have hs1 := M.act_comp h1 h2 h12 x (zInvPAdd_assoc γ δ₁ δ₂)
  have hs2 := M.act_comp h12 h3 h123 x (zInvPAdd_assoc γ (zInvPAdd δ₁ δ₂) δ₃)
  have hs3 := grMod_act_eq_deg M h123 h hsum x
  calc heq ▸ M.act h3 (M.act h2 (M.act h1 x))
      = (congrArg (zInvPAdd γ) hsum) ▸
          ((zInvPAdd_assoc γ (zInvPAdd δ₁ δ₂) δ₃) ▸
            (congrArg (fun t => zInvPAdd t δ₃) (zInvPAdd_assoc γ δ₁ δ₂) ▸
              M.act h3 (M.act h2 (M.act h1 x)))) := by
        rw [hmerge, hmerge]
    _ = (congrArg (zInvPAdd γ) hsum) ▸
          ((zInvPAdd_assoc γ (zInvPAdd δ₁ δ₂) δ₃) ▸
            M.act h3 (M.act h12 x)) := by
        rw [← hcast_act (zInvPAdd_assoc γ δ₁ δ₂), hs1]
    _ = (congrArg (zInvPAdd γ) hsum) ▸ M.act h123 x := by
        rw [hs2]
    _ = M.act h x := hs3

private lemma isAlmostIso_comp {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp} {f : GrModHom M N} {g : GrModHom N K}
    (hf : IsAlmostIso f) (hg : IsAlmostIso g) : IsAlmostIso (grModHomComp g f) := by
  constructor
  · intro γ x hx ε hε
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos hp hε
    have h1 : N.act hε'_pos.1 (f.f x) = N.zero := hg.1 (f.f x) hx hε'_pos
    rw [← f.map_act] at h1
    have h2 : M.act hε'_pos.1 (M.act hε'_pos.1 x) = M.zero := hf.1 _ h1 hε'_pos
    have hδ : zInvPLe hp zInvPZero (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) :=
      zInvP_sub_nonneg hp h2ε'
    have hsum : zInvPAdd (zInvPAdd ε' ε') (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) = ε := by
      rw [zInvPAdd_comm ε _, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    have heq : zInvPAdd (zInvPAdd (zInvPAdd γ ε') ε') (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) =
               zInvPAdd γ ε := by
      rw [zInvPAdd_assoc γ ε' ε', zInvPAdd_assoc, hsum]
    rw [← grMod_act_three M hε'_pos.1 hε'_pos.1 hδ hε.1 hsum heq x, h2, grMod_act_zero_el]
    have hzc : ∀ {a b : ZInvP p} (e : a = b), (e ▸ M.zero : M.V b) = M.zero := by
      intro _ _ e; cases e; rfl
    exact hzc heq
  · intro γ z ε hε
    obtain ⟨ε', hε'_pos, h2ε'⟩ := zInvP_div_p_pos hp hε
    obtain ⟨y, hy⟩ := hg.2 z hε'_pos
    obtain ⟨x, hx⟩ := hf.2 y hε'_pos
    have hδ : zInvPLe hp zInvPZero (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) :=
      zInvP_sub_nonneg hp h2ε'
    have hsum : zInvPAdd (zInvPAdd ε' ε') (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) = ε := by
      rw [zInvPAdd_comm ε _, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    have heq : zInvPAdd (zInvPAdd (zInvPAdd γ ε') ε') (zInvPAdd ε (zInvPNeg (zInvPAdd ε' ε'))) =
               zInvPAdd γ ε := by
      rw [zInvPAdd_assoc γ ε' ε', zInvPAdd_assoc, hsum]
    refine ⟨heq ▸ M.act hδ x, ?_⟩
    have hhom_cast : ∀ {a b : ZInvP p} (he : a = b) (u : M.V a),
        (grModHomComp g f).f (he ▸ u) = he ▸ (grModHomComp g f).f u := by
      intro _ _ he _; cases he; rfl
    rw [hhom_cast]
    show heq ▸ g.f (f.f (M.act hδ x)) = K.act hε.1 z
    rw [f.map_act, g.map_act, hx, g.map_act, hy]
    exact grMod_act_three K hε'_pos.1 hε'_pos.1 hδ hε.1 hsum heq z

private lemma grAlmostIso_refl {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) : GrAlmostIso M M :=
  ⟨M, grModHomId M, grModHomId M, isAlmostIso_id M, isAlmostIso_id M⟩

private lemma grAlmostIso_symm {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (h : GrAlmostIso M N) : GrAlmostIso N M := by
  obtain ⟨P, f, g, hf, hg⟩ := h
  exact ⟨P, g, f, hg, hf⟩

private def grPullback {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {A B C : GrMod k hp} (f : GrModHom A C) (g : GrModHom B C) : GrMod k hp where
  V γ := { ab : A.V γ × B.V γ // f.f ab.1 = g.f ab.2 }
  zero := ⟨(A.zero, B.zero), by rw [grMod_hom_zero, grMod_hom_zero]⟩
  add x y := ⟨(A.add x.1.1 y.1.1, B.add x.1.2 y.1.2), by
    rw [f.map_add, g.map_add, x.2, y.2]⟩
  neg x := ⟨(A.neg x.1.1, B.neg x.1.2), by
    rw [grMod_hom_neg, grMod_hom_neg, x.2]⟩
  smul c x := ⟨(A.smul c x.1.1, B.smul c x.1.2), by
    rw [f.map_smul, g.map_smul, x.2]⟩
  add_assoc x y z := Subtype.ext (Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _))
  add_comm x y := Subtype.ext (Prod.ext (A.add_comm _ _) (B.add_comm _ _))
  zero_add x := Subtype.ext (Prod.ext (A.zero_add _) (B.zero_add _))
  add_neg_cancel x := Subtype.ext (Prod.ext (A.add_neg_cancel _) (B.add_neg_cancel _))
  smul_add c x y := Subtype.ext (Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _))
  add_smul a b x := Subtype.ext (Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _))
  smul_smul a b x := Subtype.ext (Prod.ext (A.smul_smul _ _ _) (B.smul_smul _ _ _))
  one_smul x := Subtype.ext (Prod.ext (A.one_smul _) (B.one_smul _))
  act hδ x := ⟨(A.act hδ x.1.1, B.act hδ x.1.2), by
    rw [f.map_act, g.map_act, x.2]⟩
  act_add _ _ _ := Subtype.ext (Prod.ext (A.act_add _ _ _) (B.act_add _ _ _))
  act_smul _ _ _ := Subtype.ext (Prod.ext (A.act_smul _ _ _) (B.act_smul _ _ _))
  act_zero h0 x heq := by
    apply Subtype.ext
    have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
        (v : { ab : A.V g₁ × B.V g₁ // f.f ab.1 = g.f ab.2 }),
        (e ▸ v : { ab : A.V g₂ × B.V g₂ // f.f ab.1 = g.f ab.2 }).1 = (e ▸ v.1.1, e ▸ v.1.2) := by
      intro _ _ e _; cases e; rfl
    rw [hcast, A.act_zero h0 _ heq, B.act_zero h0 _ heq]
  act_comp h₁ h₂ h₁₂ x heq := by
    apply Subtype.ext
    have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
        (v : { ab : A.V g₁ × B.V g₁ // f.f ab.1 = g.f ab.2 }),
        (e ▸ v : { ab : A.V g₂ × B.V g₂ // f.f ab.1 = g.f ab.2 }).1 = (e ▸ v.1.1, e ▸ v.1.2) := by
      intro _ _ e _; cases e; rfl
    rw [hcast, A.act_comp h₁ h₂ h₁₂ _ heq, B.act_comp h₁ h₂ h₁₂ _ heq]

private def grPullbackFst {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {A B C : GrMod k hp} (f : GrModHom A C) (g : GrModHom B C) :
    GrModHom (grPullback f g) A where
  f x := x.1.1
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

private def grPullbackSnd {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {A B C : GrMod k hp} (f : GrModHom A C) (g : GrModHom B C) :
    GrModHom (grPullback f g) B where
  f x := x.1.2
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act _ _ := rfl

private lemma isAlmostIso_pullbackFst {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {A B C : GrMod k hp} (f : GrModHom A C) (g : GrModHom B C)
    (hg : IsAlmostIso g) : IsAlmostIso (grPullbackFst f g) := by
  constructor
  · intro γ x hx ε hε
    have hx' : x.1.1 = A.zero := hx
    apply Subtype.ext; apply Prod.ext
    · change A.act hε.1 x.1.1 = A.zero
      rw [hx', grMod_act_zero_el]
    · change B.act hε.1 x.1.2 = B.zero
      have hgb : g.f x.1.2 = C.zero := by rw [← x.2, hx', grMod_hom_zero]
      exact hg.1 x.1.2 hgb hε
  · intro γ a ε hε
    obtain ⟨b, hb⟩ := hg.2 (f.f a) hε
    refine ⟨⟨(A.act hε.1 a, b), ?_⟩, rfl⟩
    rw [f.map_act, hb]

private lemma isAlmostIso_pullbackSnd {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {A B C : GrMod k hp} (f : GrModHom A C) (g : GrModHom B C)
    (hf : IsAlmostIso f) : IsAlmostIso (grPullbackSnd f g) := by
  constructor
  · intro γ x hx ε hε
    have hx' : x.1.2 = B.zero := hx
    apply Subtype.ext; apply Prod.ext
    · change A.act hε.1 x.1.1 = A.zero
      have hfa : f.f x.1.1 = C.zero := by rw [x.2, hx', grMod_hom_zero]
      exact hf.1 x.1.1 hfa hε
    · change B.act hε.1 x.1.2 = B.zero
      rw [hx', grMod_act_zero_el]
  · intro γ b ε hε
    obtain ⟨a, ha⟩ := hf.2 (g.f b) hε
    refine ⟨⟨(a, B.act hε.1 b), ?_⟩, rfl⟩
    rw [g.map_act, ha]

private lemma grAlmostIso_trans {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp} (h1 : GrAlmostIso M N) (h2 : GrAlmostIso N K) :
    GrAlmostIso M K := by
  obtain ⟨P, f1, g1, hf1, hg1⟩ := h1
  obtain ⟨Q, f2, g2, hf2, hg2⟩ := h2
  refine ⟨grPullback g1 f2, grModHomComp f1 (grPullbackFst g1 f2),
          grModHomComp g2 (grPullbackSnd g1 f2),
          isAlmostIso_comp (isAlmostIso_pullbackFst g1 f2 hf2) hf1,
          isAlmostIso_comp (isAlmostIso_pullbackSnd g1 f2 hg1) hg2⟩

private lemma ideal_almost_iso_unit (k : Type) [Field k] [DecidableEq k] {p : Nat} (hp : 2 ≤ p) :
    GrAlmostIso (idealGrMod k hp) (unitGrMod k hp) := by
  let g : GrModHom (idealGrMod k hp) (unitGrMod k hp) :=
    { f := fun x => ⟨x.1, fun h => (x.2 h).1⟩
      map_add := fun _ _ => Subtype.ext rfl
      map_smul := fun _ _ => Subtype.ext rfl
      map_act := fun _ _ => Subtype.ext rfl }
  refine ⟨idealGrMod k hp, grModHomId _, g, isAlmostIso_id _, ?_, ?_⟩
  · intro γ x hx ε hε
    apply Subtype.ext
    have h0 : x.1 = 0 := congrArg Subtype.val hx
    exact h0
  · intro γ y ε hε
    refine ⟨⟨y.1, fun h => zInvPLt_of_le_of_lt hp (y.2 h) (zInvPLt_add_right hp hε)⟩, Subtype.ext rfl⟩

/-! Universal property of `grTensor` and `cutMulHom` -/

private def grTensorLiftRaw {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp}
    (φ : ∀ {α β}, M.V α → N.V β → K.V (zInvPAdd α β)) :
    ∀ {γ}, GrTensorRaw M N γ → K.V γ
  | _, .zero => K.zero
  | _, .add u v => K.add (grTensorLiftRaw φ u) (grTensorLiftRaw φ v)
  | _, .neg u => K.neg (grTensorLiftRaw φ u)
  | _, .smul c u => K.smul c (grTensorLiftRaw φ u)
  | _, .pure x y => φ x y

private lemma grTensorLiftRaw_cast {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp}
    (φ : ∀ {α β}, M.V α → N.V β → K.V (zInvPAdd α β))
    {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁) :
    grTensorLiftRaw φ (h ▸ u) = h ▸ grTensorLiftRaw φ u := by
  cases h; rfl

private def grTensorLift {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N K : GrMod k hp}
    (φ : ∀ {α β}, M.V α → N.V β → K.V (zInvPAdd α β))
    (haddL : ∀ {α β} (x₁ x₂ : M.V α) (y : N.V β), φ (M.add x₁ x₂) y = K.add (φ x₁ y) (φ x₂ y))
    (haddR : ∀ {α β} (x : M.V α) (y₁ y₂ : N.V β), φ x (N.add y₁ y₂) = K.add (φ x y₁) (φ x y₂))
    (hsmulL : ∀ {α β} (c : k) (x : M.V α) (y : N.V β), φ (M.smul c x) y = K.smul c (φ x y))
    (hsmulR : ∀ {α β} (c : k) (x : M.V α) (y : N.V β), φ x (N.smul c y) = K.smul c (φ x y))
    (hactR : ∀ {α β δ} (hδ : zInvPLe hp zInvPZero δ) (x : M.V α) (y : N.V β),
      (zInvPAdd_assoc α β δ).symm ▸ φ x (N.act hδ y) = K.act hδ (φ x y))
    (hbal : ∀ {α β δ} (hδ : zInvPLe hp zInvPZero δ) (x : M.V α) (y : N.V β)
      (heq : zInvPAdd (zInvPAdd α δ) β = zInvPAdd α (zInvPAdd β δ)),
      heq ▸ φ (M.act hδ x) y = φ x (N.act hδ y)) :
    GrModHom (grTensor M N) K where
  f {γ} := Quot.lift (grTensorLiftRaw φ) fun u v r => by
    induction r with
    | add_assoc _ _ _ => exact K.add_assoc _ _ _
    | add_comm _ _ => exact K.add_comm _ _
    | zero_add _ => exact K.zero_add _
    | add_neg_cancel _ => exact K.add_neg_cancel _
    | smul_add _ _ _ => exact K.smul_add _ _ _
    | add_smul _ _ _ => exact K.add_smul _ _ _
    | smul_smul _ _ _ => exact K.smul_smul _ _ _
    | one_smul _ => exact K.one_smul _
    | pure_add_left x₁ x₂ y => exact haddL x₁ x₂ y
    | pure_add_right x y₁ y₂ => exact haddR x y₁ y₂
    | pure_smul_left c x y => exact hsmulL c x y
    | pure_smul_right c x y => exact hsmulR c x y
    | act_balance hδ x y heq =>
        change grTensorLiftRaw φ (heq ▸ GrTensorRaw.pure (M.act hδ x) y) = φ x (N.act hδ y)
        rw [grTensorLiftRaw_cast]
        exact hbal hδ x y heq
    | congr_add_left _ _ ih => exact congrArg (fun z => K.add z _) ih
    | congr_add_right _ _ ih => exact congrArg (K.add _) ih
    | congr_neg _ ih => exact congrArg K.neg ih
    | congr_smul c _ ih => exact congrArg (K.smul c) ih
  map_add x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul c x := Quot.inductionOn x fun _ => rfl
  map_act {γ δ} hδ x := by
    refine Quot.inductionOn x fun rx => ?_
    clear x
    induction rx with
    | zero => exact (grMod_act_zero_el K hδ).symm
    | add u v ihu ihv =>
        change K.add (grTensorLiftRaw φ _) (grTensorLiftRaw φ _) =
               K.act hδ (K.add (grTensorLiftRaw φ u) (grTensorLiftRaw φ v))
        rw [K.act_add]
        exact congrArg₂ K.add ihu ihv
    | neg u ihu =>
        change K.neg (grTensorLiftRaw φ _) = K.act hδ (K.neg (grTensorLiftRaw φ u))
        rw [grMod_act_neg]
        exact congrArg K.neg ihu
    | smul c u ihu =>
        change K.smul c (grTensorLiftRaw φ _) = K.act hδ (K.smul c (grTensorLiftRaw φ u))
        rw [K.act_smul]
        exact congrArg (K.smul c) ihu
    | pure a b =>
        change grTensorLiftRaw φ ((zInvPAdd_assoc _ _ _).symm ▸ GrTensorRaw.pure a (N.act hδ b)) =
               K.act hδ (φ a b)
        rw [grTensorLiftRaw_cast]
        exact hactR hδ a b

private def cutMulHom (k : Type) [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) :
    GrModHom (grTensor (cutGrMod k U) (cutGrMod k V)) (cutGrMod k (cutAdd hp U V)) :=
  grTensorLift
    (fun {α β} (x : (cutGrMod k U).V α) (y : (cutGrMod k V).V β) =>
      ⟨x.1 * y.1, fun h =>
        ⟨α, β, x.2 (fun hx => h (by rw [hx, zero_mul])),
               y.2 (fun hy => h (by rw [hy, mul_zero])), rfl⟩⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
    (fun c x y => Subtype.ext (show x.1 * (c * y.1) = c * (x.1 * y.1) by rw [← mul_assoc, mul_comm x.1 c, mul_assoc]))
    (fun _ _ _ => Subtype.ext (by
      have hcast : ∀ {a b : ZInvP p} (e : a = b) (z : (cutGrMod k (cutAdd hp U V)).V a),
          (e ▸ z : (cutGrMod k (cutAdd hp U V)).V b).1 = z.1 := by intro _ _ e _; cases e; rfl
      exact hcast _ _))
    (fun _ _ _ _ => Subtype.ext (by
      have hcast : ∀ {a b : ZInvP p} (e : a = b) (z : (cutGrMod k (cutAdd hp U V)).V a),
          (e ▸ z : (cutGrMod k (cutAdd hp U V)).V b).1 = z.1 := by intro _ _ e _; cases e; rfl
      exact hcast _ _))



private def cutEl {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {γ : ZInvP p} (c : k) (h : U.mem γ) : (cutGrMod k U).V γ :=
  ⟨c, fun _ => h⟩

private def grTensorMk {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ : ZInvP p} (u : GrTensorRaw M N γ) : (grTensor M N).V γ :=
  Quot.mk (GrTensorRel M N) u

private lemma grTensor_cast_mk_p {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ₁ γ₂ : ZInvP p} (h : γ₁ = γ₂) (u : GrTensorRaw M N γ₁) :
    (h ▸ grTensorMk u : (grTensor M N).V γ₂) = grTensorMk (h ▸ u) := by
  cases h; rfl

private lemma grTensor_ind {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {γ : ZInvP p} (P : (grTensor M N).V γ → Prop)
    (h : ∀ u : GrTensorRaw M N γ, P (grTensorMk u)) (x : (grTensor M N).V γ) : P x :=
  Quot.inductionOn x h

private lemma grMod_cast_merge {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {g₁ g₂ g₃ : ZInvP p} (e1 : g₁ = g₂) (e2 : g₂ = g₃) (v : M.V g₁) :
    (e2 ▸ (e1 ▸ v : M.V g₂) : M.V g₃) = (e1.trans e2) ▸ v := by
  cases e1; cases e2; rfl

private lemma grMod_cast_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {g₁ g₂ : ZInvP p} (e : g₁ = g₂) :
    (e ▸ M.zero : M.V g₂) = M.zero := by
  cases e; rfl

private lemma grMod_hom_cast {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (f : GrModHom M N) {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (v : M.V g₁) :
    f.f (e ▸ v) = e ▸ f.f v := by
  cases e; rfl

private lemma cutTensor_pure_eq {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) {γ a₁ b₁ a₂ b₂ : ZInvP p}
    (ha₁ : U.mem a₁) (hb₁ : V.mem b₁) (hsum₁ : zInvPAdd a₁ b₁ = γ)
    (ha₂ : U.mem a₂) (hb₂ : V.mem b₂) (hsum₂ : zInvPAdd a₂ b₂ = γ)
    (c : k) :
    (hsum₁ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) (cutEl V 1 hb₁)) :
      (grTensor (cutGrMod k U) (cutGrMod k V)).V γ) =
    hsum₂ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₂) (cutEl V 1 hb₂)) := by
  have hstep : ∀ {a₁ b₁ a₂ b₂ : ZInvP p}
      (ha₁ : U.mem a₁) (hb₁ : V.mem b₁) (hsum₁ : zInvPAdd a₁ b₁ = γ)
      (ha₂ : U.mem a₂) (hb₂ : V.mem b₂) (hsum₂ : zInvPAdd a₂ b₂ = γ)
      (hle : zInvPLe hp a₁ a₂),
      (hsum₁ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) (cutEl V 1 hb₁)) :
        (grTensor (cutGrMod k U) (cutGrMod k V)).V γ) =
      hsum₂ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₂) (cutEl V 1 hb₂)) := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ hsum₁ ha₂ hb₂ hsum₂ hle
    let δ := zInvPAdd a₂ (zInvPNeg a₁)
    have hδ : zInvPLe hp zInvPZero δ := zInvP_sub_nonneg hp hle
    have ha_eq : zInvPAdd a₁ δ = a₂ := by
      show zInvPAdd a₁ (zInvPAdd a₂ (zInvPNeg a₁)) = a₂
      rw [zInvPAdd_comm a₂ _, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    have hb_eq : zInvPAdd b₂ δ = b₁ := by
      have h1 : zInvPAdd a₁ (zInvPAdd b₂ δ) = zInvPAdd a₁ b₁ := by
        calc zInvPAdd a₁ (zInvPAdd b₂ δ)
            = zInvPAdd (zInvPAdd a₁ δ) b₂ := by
                rw [zInvPAdd_comm b₂ δ, ← zInvPAdd_assoc]
          _ = zInvPAdd a₂ b₂ := by rw [ha_eq]
          _ = γ := hsum₂
          _ = zInvPAdd a₁ b₁ := hsum₁.symm
      rw [zInvPAdd_comm a₁ _, zInvPAdd_comm a₁ b₁] at h1
      exact zInvPAdd_cancel_right h1
    have hbal_eq : zInvPAdd (zInvPAdd a₁ δ) b₂ = zInvPAdd a₁ (zInvPAdd b₂ δ) := by
      rw [zInvPAdd_assoc, zInvPAdd_comm δ b₂]
    have hbal : (hbal_eq ▸ grTensorMk (GrTensorRaw.pure ((cutGrMod k U).act hδ (cutEl U c ha₁)) (cutEl V 1 hb₂)) :
          (grTensor (cutGrMod k U) (cutGrMod k V)).V (zInvPAdd a₁ (zInvPAdd b₂ δ))) =
        grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) ((cutGrMod k V).act hδ (cutEl V 1 hb₂))) := by
      rw [grTensor_cast_mk_p]
      exact Quot.sound (GrTensorRel.act_balance (M := cutGrMod k U) (N := cutGrMod k V)
        hδ (cutEl U c ha₁) (cutEl V 1 hb₂) hbal_eq)
    have hcast_l : ∀ {a a' : ZInvP p} (ea : a = a') (ha : U.mem a) (ha' : U.mem a'),
        (congrArg (fun t => zInvPAdd t b₂) ea ▸
          grTensorMk (GrTensorRaw.pure (cutEl U c ha) (cutEl V 1 hb₂)) :
          (grTensor (cutGrMod k U) (cutGrMod k V)).V (zInvPAdd a' b₂)) =
        grTensorMk (GrTensorRaw.pure (cutEl U c ha') (cutEl V 1 hb₂)) := by
      intro _ _ ea _ _; cases ea; rfl
    have hcast_r : ∀ {b b' : ZInvP p} (eb : b = b') (hb : V.mem b) (hb' : V.mem b'),
        (congrArg (zInvPAdd a₁) eb ▸
          grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) (cutEl V 1 hb)) :
          (grTensor (cutGrMod k U) (cutGrMod k V)).V (zInvPAdd a₁ b')) =
        grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) (cutEl V 1 hb')) := by
      intro _ _ eb _ _; cases eb; rfl
    calc (hsum₁ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) (cutEl V 1 hb₁)) :
            (grTensor (cutGrMod k U) (cutGrMod k V)).V γ)
        = hsum₁ ▸ (congrArg (zInvPAdd a₁) hb_eq ▸
            grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) ((cutGrMod k V).act hδ (cutEl V 1 hb₂)))) := by
          exact congrArg (fun z => (hsum₁ ▸ z : (grTensor (cutGrMod k U) (cutGrMod k V)).V γ)) (hcast_r hb_eq (V.upward _ _ hb₂ (zInvPLe_add_right hp hδ)) hb₁).symm
      _ = ((congrArg (zInvPAdd a₁) hb_eq).trans hsum₁) ▸
            grTensorMk (GrTensorRaw.pure (cutEl U c ha₁) ((cutGrMod k V).act hδ (cutEl V 1 hb₂))) :=
          grMod_cast_merge _ _ _ _
      _ = ((congrArg (zInvPAdd a₁) hb_eq).trans hsum₁) ▸
            (hbal_eq ▸ grTensorMk (GrTensorRaw.pure ((cutGrMod k U).act hδ (cutEl U c ha₁)) (cutEl V 1 hb₂))) := by
          rw [← hbal]
      _ = ((congrArg (fun t => zInvPAdd t b₂) ha_eq).trans hsum₂) ▸
            grTensorMk (GrTensorRaw.pure ((cutGrMod k U).act hδ (cutEl U c ha₁)) (cutEl V 1 hb₂)) := by
          rw [grMod_cast_merge]
      _ = hsum₂ ▸ (congrArg (fun t => zInvPAdd t b₂) ha_eq ▸
            grTensorMk (GrTensorRaw.pure ((cutGrMod k U).act hδ (cutEl U c ha₁)) (cutEl V 1 hb₂))) :=
          (grMod_cast_merge _ _ _ _).symm
      _ = hsum₂ ▸ grTensorMk (GrTensorRaw.pure (cutEl U c ha₂) (cutEl V 1 hb₂)) := by
          exact congrArg (fun z => (hsum₂ ▸ z : (grTensor (cutGrMod k U) (cutGrMod k V)).V γ)) (hcast_l ha_eq (U.upward _ _ ha₁ (zInvPLe_add_right hp hδ)) ha₂)
  cases zInvPLe_total hp a₁ a₂ with
  | inl hle => exact hstep ha₁ hb₁ hsum₁ ha₂ hb₂ hsum₂ hle
  | inr hle => exact (hstep ha₂ hb₂ hsum₂ ha₁ hb₁ hsum₁ hle).symm

private lemma cutTensor_pure_zero_left {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) {α β : ZInvP p} (x : (cutGrMod k U).V α) (y : (cutGrMod k V).V β)
    (hx : x.1 = 0) :
    grTensorMk (GrTensorRaw.pure x y) = (grTensor (cutGrMod k U) (cutGrMod k V)).zero := by
  have hx0 : x = (cutGrMod k U).smul 0 x := Subtype.ext (show x.1 = 0 * x.1 by rw [hx, zero_mul])
  have h1 : grTensorMk (GrTensorRaw.pure x y) =
            grTensorMk (GrTensorRaw.pure ((cutGrMod k U).smul 0 x) y) :=
    congrArg (fun z => grTensorMk (GrTensorRaw.pure z y)) hx0
  rw [h1]
  have h2 : grTensorMk (GrTensorRaw.pure ((cutGrMod k U).smul 0 x) y) =
            (grTensor (cutGrMod k U) (cutGrMod k V)).smul 0 (grTensorMk (GrTensorRaw.pure x y)) :=
    Quot.sound (.pure_smul_left 0 x y)
  rw [h2]
  exact grMod_zero_smul (grTensor (cutGrMod k U) (cutGrMod k V)) _

private lemma cutTensor_pure_zero_right {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) {α β : ZInvP p} (x : (cutGrMod k U).V α) (y : (cutGrMod k V).V β)
    (hy : y.1 = 0) :
    grTensorMk (GrTensorRaw.pure x y) = (grTensor (cutGrMod k U) (cutGrMod k V)).zero := by
  have hy0 : y = (cutGrMod k V).smul 0 y := Subtype.ext (show y.1 = 0 * y.1 by rw [hy, zero_mul])
  have h1 : grTensorMk (GrTensorRaw.pure x y) =
            grTensorMk (GrTensorRaw.pure x ((cutGrMod k V).smul 0 y)) :=
    congrArg (fun z => grTensorMk (GrTensorRaw.pure x z)) hy0
  rw [h1]
  have h2 : grTensorMk (GrTensorRaw.pure x ((cutGrMod k V).smul 0 y)) =
            (grTensor (cutGrMod k U) (cutGrMod k V)).smul 0 (grTensorMk (GrTensorRaw.pure x y)) :=
    Quot.sound (.pure_smul_right 0 x y)
  rw [h2]
  exact grMod_zero_smul (grTensor (cutGrMod k U) (cutGrMod k V)) _

private lemma cutTensor_normal_form {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) {γ : ZInvP p} (x : (grTensor (cutGrMod k U) (cutGrMod k V)).V γ) :
    ∀ (a b : ZInvP p) (ha : U.mem a) (hb : V.mem b) (hsum : zInvPAdd a b = γ),
      x = hsum ▸ grTensorMk
        (GrTensorRaw.pure (cutEl U ((cutMulHom k U V).f x).1 ha) (cutEl V 1 hb)) := by
  refine grTensor_ind (fun z => ∀ (a b : ZInvP p) (ha : U.mem a) (hb : V.mem b) (hsum : zInvPAdd a b = γ), z = hsum ▸ grTensorMk (GrTensorRaw.pure (cutEl U ((cutMulHom k U V).f z).1 ha) (cutEl V 1 hb))) (fun rx => ?_) x
  clear x
  induction rx with
  | @zero γ' =>
      intro a b ha hb hsum
      have h0 : ((cutMulHom k U V).f (grTensorMk (GrTensorRaw.zero (γ := γ')))).1 = 0 := by
        dsimp only [grTensorMk]; rfl
      show (grTensor (cutGrMod k U) (cutGrMod k V)).zero = _
      rw [h0, cutTensor_pure_zero_left U V (cutEl U 0 ha) (cutEl V 1 hb) rfl, grMod_cast_zero]
  | add u v ihu ihv =>
      intro a b ha hb hsum
      have hu := ihu a b ha hb hsum
      have hv := ihv a b ha hb hsum
      show (grTensor (cutGrMod k U) (cutGrMod k V)).add (grTensorMk u) (grTensorMk v) = _
      rw [hu, hv]
      have hadd_cast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
          (p1 p2 : (grTensor (cutGrMod k U) (cutGrMod k V)).V g₁),
          (grTensor (cutGrMod k U) (cutGrMod k V)).add (e ▸ p1) (e ▸ p2) =
          e ▸ (grTensor (cutGrMod k U) (cutGrMod k V)).add p1 p2 := by
        intro _ _ e _ _; cases e; rfl
      rw [hadd_cast]
      congr 1
      exact (Quot.sound (GrTensorRel.pure_add_left _ _ _)).symm
  | neg u ihu =>
      intro a b ha hb hsum
      have hu := ihu a b ha hb hsum
      show (grTensor (cutGrMod k U) (cutGrMod k V)).neg (grTensorMk u) = _
      rw [hu]
      have hneg_cast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
          (p1 : (grTensor (cutGrMod k U) (cutGrMod k V)).V g₁),
          (grTensor (cutGrMod k U) (cutGrMod k V)).neg (e ▸ p1) =
          e ▸ (grTensor (cutGrMod k U) (cutGrMod k V)).neg p1 := by
        intro _ _ e _; cases e; rfl
      rw [hneg_cast]
      congr 1
      rw [← grMod_neg_one_smul (grTensor (cutGrMod k U) (cutGrMod k V))]
      have hsm : (grTensor (cutGrMod k U) (cutGrMod k V)).smul (-1)
                   (grTensorMk (GrTensorRaw.pure (cutEl U ((cutMulHom k U V).f (grTensorMk u)).1 ha) (cutEl V 1 hb))) =
                 grTensorMk (GrTensorRaw.pure ((cutGrMod k U).smul (-1)
                   (cutEl U ((cutMulHom k U V).f (grTensorMk u)).1 ha)) (cutEl V 1 hb)) :=
        (Quot.sound (.pure_smul_left (-1) _ _)).symm
      rw [hsm]
      congr 2; apply Subtype.ext; exact neg_one_mul _
  | smul c u ihu =>
      intro a b ha hb hsum
      have hu := ihu a b ha hb hsum
      show (grTensor (cutGrMod k U) (cutGrMod k V)).smul c (grTensorMk u) = _
      rw [hu]
      have hsmul_cast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
          (p1 : (grTensor (cutGrMod k U) (cutGrMod k V)).V g₁),
          (grTensor (cutGrMod k U) (cutGrMod k V)).smul c (e ▸ p1) =
          e ▸ (grTensor (cutGrMod k U) (cutGrMod k V)).smul c p1 := by
        intro _ _ e _; cases e; rfl
      rw [hsmul_cast]
      congr 1
      exact (Quot.sound (GrTensorRel.pure_smul_left c _ _)).symm
  | @pure α β x y =>
      intro a b ha hb hsum
      by_cases hx : x.1 = 0
      · have hxy : ((cutMulHom k U V).f (grTensorMk (GrTensorRaw.pure x y))).1 = 0 := by
          show x.1 * y.1 = 0; rw [hx, zero_mul]
        show grTensorMk (GrTensorRaw.pure x y) = _
        rw [hxy, cutTensor_pure_zero_left U V x y hx,
            cutTensor_pure_zero_left U V (cutEl U 0 ha) (cutEl V 1 hb) rfl, grMod_cast_zero]
      · by_cases hy : y.1 = 0
        · have hxy : ((cutMulHom k U V).f (grTensorMk (GrTensorRaw.pure x y))).1 = 0 := by
            show x.1 * y.1 = 0; rw [hy, mul_zero]
          show grTensorMk (GrTensorRaw.pure x y) = _
          rw [hxy, cutTensor_pure_zero_right U V x y hy,
              cutTensor_pure_zero_left U V (cutEl U 0 ha) (cutEl V 1 hb) rfl, grMod_cast_zero]
        · have hα : U.mem α := x.2 hx
          have hβ : V.mem β := y.2 hy
          have hmove : grTensorMk (GrTensorRaw.pure x y) =
                       grTensorMk (GrTensorRaw.pure (cutEl U (x.1 * y.1) hα) (cutEl V 1 hβ)) := by
            have hy1 : y = (cutGrMod k V).smul y.1 (cutEl V 1 hβ) := Subtype.ext (mul_one y.1).symm
            have hx1 : cutEl U (x.1 * y.1) hα = (cutGrMod k U).smul y.1 x :=
              Subtype.ext (mul_comm x.1 y.1)
            have h1 : grTensorMk (GrTensorRaw.pure x y) =
                      grTensorMk (GrTensorRaw.pure x ((cutGrMod k V).smul y.1 (cutEl V 1 hβ))) :=
              congrArg (fun z => grTensorMk (GrTensorRaw.pure x z)) hy1
            have h2 : grTensorMk (GrTensorRaw.pure x ((cutGrMod k V).smul y.1 (cutEl V 1 hβ))) =
                      (grTensor (cutGrMod k U) (cutGrMod k V)).smul y.1 (grTensorMk (GrTensorRaw.pure x (cutEl V 1 hβ))) :=
              Quot.sound (GrTensorRel.pure_smul_right y.1 x (cutEl V 1 hβ))
            have h3 : grTensorMk (GrTensorRaw.pure ((cutGrMod k U).smul y.1 x) (cutEl V 1 hβ)) =
                      (grTensor (cutGrMod k U) (cutGrMod k V)).smul y.1 (grTensorMk (GrTensorRaw.pure x (cutEl V 1 hβ))) :=
              Quot.sound (GrTensorRel.pure_smul_left y.1 x (cutEl V 1 hβ))
            rw [h1, h2, hx1, ← h3]
          show grTensorMk (GrTensorRaw.pure x y) = _
          have hval : ((cutMulHom k U V).f (grTensorMk (GrTensorRaw.pure x y))).1 = x.1 * y.1 := rfl
          rw [hval, hmove]
          exact cutTensor_pure_eq U V hα hβ rfl ha hb hsum (x.1 * y.1)

private lemma cutTensor_mul_inj {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) {γ : ZInvP p} (x : (grTensor (cutGrMod k U) (cutGrMod k V)).V γ)
    (hx : (cutMulHom k U V).f x = (cutGrMod k (cutAdd hp U V)).zero) :
    x = (grTensor (cutGrMod k U) (cutGrMod k V)).zero := by
  revert hx; refine grTensor_ind (fun z => (cutMulHom k U V).f z = (cutGrMod k (cutAdd hp U V)).zero → z = (grTensor (cutGrMod k U) (cutGrMod k V)).zero) (fun rx h => ?_) x
  have hmem_or_zero : ∀ {γ'} (r : GrTensorRaw (cutGrMod k U) (cutGrMod k V) γ'),
      (cutAdd hp U V).mem γ' ∨
      grTensorMk r = (grTensor (cutGrMod k U) (cutGrMod k V)).zero := by
    intro γ' r
    induction r with
    | zero => exact Or.inr rfl
    | add u v ihu ihv =>
        cases ihu with
        | inl hm => exact Or.inl hm
        | inr hu =>
            cases ihv with
            | inl hm => exact Or.inl hm
            | inr hv =>
                right
                show (grTensor (cutGrMod k U) (cutGrMod k V)).add (grTensorMk u) (grTensorMk v) = _
                rw [hu, hv, (grTensor (cutGrMod k U) (cutGrMod k V)).zero_add]
    | neg u ihu =>
        cases ihu with
        | inl hm => exact Or.inl hm
        | inr hu =>
            right
            show (grTensor (cutGrMod k U) (cutGrMod k V)).neg (grTensorMk u) = _
            rw [hu, ← grMod_neg_one_smul, grMod_smul_zero]
    | smul c u ihu =>
        cases ihu with
        | inl hm => exact Or.inl hm
        | inr hu =>
            right
            show (grTensor (cutGrMod k U) (cutGrMod k V)).smul c (grTensorMk u) = _
            rw [hu, grMod_smul_zero]
    | @pure α β a b =>
        by_cases ha : a.1 = 0
        · exact Or.inr (cutTensor_pure_zero_left U V a b ha)
        · by_cases hb : b.1 = 0
          · exact Or.inr (cutTensor_pure_zero_right U V a b hb)
          · exact Or.inl ⟨α, β, a.2 ha, b.2 hb, rfl⟩
  cases hmem_or_zero rx with
  | inr hz => exact hz
  | inl hm =>
      obtain ⟨a, b, ha, hb, hsum⟩ := hm
      rw [cutTensor_normal_form U V (grTensorMk rx) a b ha hb hsum, h]
      change hsum ▸ grTensorMk (GrTensorRaw.pure (cutEl U (0 : k) ha) (cutEl V (1 : k) hb)) = _
      rw [cutTensor_pure_zero_left U V (cutEl U (0 : k) ha) (cutEl V (1 : k) hb) rfl, grMod_cast_zero]

private lemma cutTensor_almost_iso (k : Type) [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U V : Cut hp) :
    GrAlmostIso (grTensor (cutGrMod k U) (cutGrMod k V)) (cutGrMod k (cutAdd hp U V)) := by
  refine ⟨grTensor (cutGrMod k U) (cutGrMod k V), grModHomId _, cutMulHom k U V,
    isAlmostIso_id _, ?_, ?_⟩
  · intro γ x hx ε hε
    rw [cutTensor_mul_inj U V x hx, grMod_act_zero_el]
  · intro γ y ε hε
    by_cases hy : y.1 = 0
    · refine ⟨(grTensor (cutGrMod k U) (cutGrMod k V)).zero, ?_⟩
      rw [grMod_hom_zero]
      apply Subtype.ext; exact hy.symm
    · obtain ⟨a, b, ha, hb, hsum⟩ := y.2 hy
      have hb' : V.mem (zInvPAdd b ε) := V.upward b _ hb (zInvPLe_add_right hp hε.1)
      have hsum' : zInvPAdd a (zInvPAdd b ε) = zInvPAdd γ ε := by
        rw [← zInvPAdd_assoc, hsum]
      refine ⟨hsum' ▸ grTensorMk (GrTensorRaw.pure (cutEl U y.1 ha) (cutEl V 1 hb')), ?_⟩
      rw [grMod_hom_cast (cutMulHom k U V) hsum']
      apply Subtype.ext
      have hval_cast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
          (z : (cutGrMod k (cutAdd hp U V)).V g₁),
          (e ▸ z : (cutGrMod k (cutAdd hp U V)).V g₂).1 = z.1 := by
        intro _ _ e _; cases e; rfl
      rw [hval_cast]
      exact mul_one y.1

private lemma ideal_tensor_ideal_iso (k : Type) [Field k] [DecidableEq k] {p : Nat} (hp : 2 ≤ p) :
    Nonempty (GrModIso (grTensor (idealGrMod k hp) (idealGrMod k hp)) (idealGrMod k hp)) := by
  dsimp only [idealGrMod]
  have h00 : cutAdd hp (cutZero hp) (cutZero hp) = cutZero hp := cutZero_add_thm hp (cutZero hp)
  let fwd : GrModHom (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))) (cutGrMod k (cutZero hp)) :=
    { f := fun x => ⟨((cutMulHom k (cutZero hp) (cutZero hp)).f x).1, fun h => by
        have hm := ((cutMulHom k (cutZero hp) (cutZero hp)).f x).2 h
        rwa [h00] at hm⟩
      map_add := fun {γ} x y => Subtype.ext (congrArg
        (fun z : (cutGrMod k (cutAdd hp (cutZero hp) (cutZero hp))).V γ => z.1)
        ((cutMulHom k (cutZero hp) (cutZero hp)).map_add x y))
      map_smul := fun {γ} c x => Subtype.ext (congrArg
        (fun z : (cutGrMod k (cutAdd hp (cutZero hp) (cutZero hp))).V γ => z.1)
        ((cutMulHom k (cutZero hp) (cutZero hp)).map_smul c x))
      map_act := fun {γ δ} hδ x => Subtype.ext (congrArg
        (fun z : (cutGrMod k (cutAdd hp (cutZero hp) (cutZero hp))).V (zInvPAdd γ δ) => z.1)
        ((cutMulHom k (cutZero hp) (cutZero hp)).map_act hδ x)) }
  let bwdFn : ∀ {γ : ZInvP p}, (cutGrMod k (cutZero hp)).V γ →
      (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V γ := fun {γ} =>
    Quot.hrecOn (motive := fun g => (cutGrMod k (cutZero hp)).V g →
        (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V g) γ
      (fun r y =>
        if hpos : 0 < r.num then
          have ha : (cutZero hp).mem (zInvPMk r.num (r.exp + 1)) := by
            refine ⟨?_, ?_⟩
            · show (0 : Int) * (p : Int) ^ (r.exp + 1) ≤ r.num * (p : Int) ^ 0
              simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
            · intro heq
              have h0 : zInvPLe hp (zInvPMk r.num (r.exp + 1)) zInvPZero :=
                heq ▸ zInvPLe_refl hp _
              change r.num * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ (r.exp + 1) at h0
              simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at h0; omega
          have hb : (cutZero hp).mem (zInvPMk (((p : Int) - 1) * r.num) (r.exp + 1)) := by
            have hpm : (0 : Int) < ((p : Int) - 1) * r.num :=
              Int.mul_pos (by omega) hpos
            refine ⟨?_, ?_⟩
            · show (0 : Int) * (p : Int) ^ (r.exp + 1) ≤ ((p : Int) - 1) * r.num * (p : Int) ^ 0
              simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
            · intro heq
              have h0 : zInvPLe hp (zInvPMk (((p : Int) - 1) * r.num) (r.exp + 1)) zInvPZero :=
                heq ▸ zInvPLe_refl hp _
              change ((p : Int) - 1) * r.num * (p : Int) ^ 0 ≤ (0 : Int) * (p : Int) ^ (r.exp + 1) at h0
              simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at h0; omega
          have hsum : zInvPAdd (zInvPMk r.num (r.exp + 1))
                (zInvPMk (((p : Int) - 1) * r.num) (r.exp + 1)) = Quot.mk (zInvPRel p) r := by
            apply Quot.sound
            show (r.num * (p : Int) ^ (r.exp + 1) +
                  ((p : Int) - 1) * r.num * (p : Int) ^ (r.exp + 1)) * (p : Int) ^ r.exp =
                 r.num * (p : Int) ^ (r.exp + 1 + (r.exp + 1))
            have h1 : r.num * (p : Int) ^ (r.exp + 1) +
                      ((p : Int) - 1) * r.num * (p : Int) ^ (r.exp + 1) =
                      (p : Int) * (r.num * (p : Int) ^ (r.exp + 1)) := by
              rw [← Int.add_mul, Int.sub_mul, Int.one_mul]
              have h0 : r.num + ((p : Int) * r.num - r.num) = (p : Int) * r.num := by omega
              rw [h0, Int.mul_assoc]
            have hpe : r.exp + 1 + (r.exp + 1) = r.exp + r.exp + 1 + 1 := by omega
            rw [h1, hpe, Int.pow_succ, Int.pow_succ, Int.pow_add, Int.pow_succ, Int.pow_add]; ac_rfl
          hsum ▸ grTensorMk (GrTensorRaw.pure (cutEl (cutZero hp) y.1 ha) (cutEl (cutZero hp) 1 hb))
        else
          (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).zero)
      (fun r₁ r₂ hr => by
        have heq : (Quot.mk (zInvPRel p) r₁ : ZInvP p) = Quot.mk (zInvPRel p) r₂ := Quot.sound hr
        have hpow : ∀ n : Nat, (0 : Int) < (p : Int) ^ n := fun n => Int.pow_pos (by omega)
        have hpos_iff : 0 < r₁.num ↔ 0 < r₂.num := by
          constructor
          · intro h1
            have hm : 0 < r₁.num * (p : Int) ^ r₂.exp := Int.mul_pos h1 (hpow r₂.exp)
            rw [hr] at hm
            by_cases h2 : 0 < r₂.num
            · exact h2
            · have hle : r₂.num * (p : Int) ^ r₁.exp ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt (hpow r₁.exp))
              omega
          · intro h2
            have hm : 0 < r₂.num * (p : Int) ^ r₁.exp := Int.mul_pos h2 (hpow r₁.exp)
            rw [← hr] at hm
            by_cases h1 : 0 < r₁.num
            · exact h1
            · have hle : r₁.num * (p : Int) ^ r₂.exp ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt (hpow r₂.exp))
              omega
        have hfn_eq : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
            (f1 : (cutGrMod k (cutZero hp)).V g₁ → (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V g₁)
            (f2 : (cutGrMod k (cutZero hp)).V g₂ → (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V g₂),
            (∀ (y₁ : (cutGrMod k (cutZero hp)).V g₁) (y₂ : (cutGrMod k (cutZero hp)).V g₂),
              y₁.1 = y₂.1 → e ▸ f1 y₁ = f2 y₂) → HEq f1 f2 := by
          intro g₁ g₂ e f1 f2 h
          cases e
          apply heq_of_eq
          exact funext fun y => h y y rfl
        refine hfn_eq heq _ _ fun y₁ y₂ hval => ?_
        by_cases h1 : 0 < r₁.num
        · have h2 : 0 < r₂.num := hpos_iff.mp h1
          simp only [dif_pos h1, dif_pos h2]
          refine (grMod_cast_merge (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp)))
            _ heq _).trans ?_
          rw [hval]
          exact cutTensor_pure_eq (cutZero hp) (cutZero hp) _ _ _ _ _ _ y₂.1
        · have h2 : ¬ 0 < r₂.num := fun h => h1 (hpos_iff.mpr h)
          simp only [dif_neg h1, dif_neg h2]
          exact grMod_cast_zero _ heq)
  have hfwd_bwd : ∀ {γ} (y : (cutGrMod k (cutZero hp)).V γ), fwd.f (bwdFn y) = y := by
    intro γ y
    refine Quot.inductionOn γ (fun r y => ?_) y
    by_cases hpos : 0 < r.num
    · apply Subtype.ext
      show ((cutMulHom k (cutZero hp) (cutZero hp)).f (dite (0 < r.num) _ _)).1 = y.1
      rw [dif_pos hpos]
      have hcast_mul : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
          (u : (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V g₁),
          ((cutMulHom k (cutZero hp) (cutZero hp)).f (e ▸ u)).1 =
          ((cutMulHom k (cutZero hp) (cutZero hp)).f u).1 := by
        intro _ _ e _; cases e; rfl
      refine (hcast_mul _ _).trans ?_
      exact mul_one y.1
    · apply Subtype.ext
      have hy0 : y.1 = 0 := by
        by_cases hy : y.1 = 0
        · exact hy
        · have hmem : zInvPLt hp zInvPZero (Quot.mk (zInvPRel p) r) := y.2 hy
          have hle : (0 : Int) * (p : Int) ^ r.exp ≤ r.num * (p : Int) ^ 0 := hmem.1
          simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hle
          have hne : r.num ≠ 0 := fun hr0 => hmem.2 (Quot.sound (by
            show (0 : Int) * (p : Int) ^ r.exp = r.num * (p : Int) ^ 0; rw [hr0]; simp))
          omega
      show ((cutMulHom k (cutZero hp) (cutZero hp)).f (dite (0 < r.num) _ _)).1 = y.1
      rw [dif_neg hpos, hy0]; rfl
  have hbwd_fwd : ∀ {γ} (x : (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).V γ),
      bwdFn (fwd.f x) = x := by
    intro γ x
    have hdiff : (cutMulHom k (cutZero hp) (cutZero hp)).f
        ((grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).add (bwdFn (fwd.f x))
          ((grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).neg x)) =
        (cutGrMod k (cutAdd hp (cutZero hp) (cutZero hp))).zero := by
      rw [(cutMulHom k (cutZero hp) (cutZero hp)).map_add, grMod_hom_neg]
      apply Subtype.ext
      have h1 : ((cutMulHom k (cutZero hp) (cutZero hp)).f (bwdFn (fwd.f x))).1 =
                ((cutMulHom k (cutZero hp) (cutZero hp)).f x).1 :=
        congrArg (fun z : (cutGrMod k (cutZero hp)).V γ => z.1) (hfwd_bwd (fwd.f x))
      show ((cutMulHom k _ _).f (bwdFn (fwd.f x))).1 + -((cutMulHom k _ _).f x).1 = 0
      rw [h1, add_neg_cancel]
    have hz := cutTensor_mul_inj (cutZero hp) (cutZero hp) _ hdiff
    have h2 : (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).add (bwdFn (fwd.f x))
                ((grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).neg x) =
              (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).add x
                ((grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).neg x) := by
      rw [hz, (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))).add_neg_cancel]
    exact grMod_add_cancel_right _ h2
  let bwd : GrModHom (cutGrMod k (cutZero hp)) (grTensor (cutGrMod k (cutZero hp)) (cutGrMod k (cutZero hp))) :=
    { f := bwdFn
      map_add := fun x y => by
        rw [← hbwd_fwd ((grTensor _ _).add (bwdFn x) (bwdFn y)), fwd.map_add, hfwd_bwd, hfwd_bwd]
      map_smul := fun c x => by
        rw [← hbwd_fwd ((grTensor _ _).smul c (bwdFn x)), fwd.map_smul, hfwd_bwd]
      map_act := fun hδ x => by
        rw [← hbwd_fwd ((grTensor _ _).act hδ (bwdFn x)), fwd.map_act, hfwd_bwd] }
  exact ⟨⟨fwd, bwd, hbwd_fwd, hfwd_bwd⟩⟩


/-! ### Section 3: Complete Classification `Pic(Mod^a_gr(R, I)) ≅ (Cut hp, +)` -/

private lemma field_one_ne_zero {k : Type} [Field k] : (1 : k) ≠ 0 := by
  rcases exists_pair_ne k with ⟨a, b, hab⟩
  intro h
  apply hab
  rw [← one_mul a, ← one_mul b, h, zero_mul, zero_mul]

private lemma field_inv_mul_cancel {k : Type} [Field k] {a : k} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, Field.mul_inv_cancel a ha]

private def grTensorPure {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β : ZInvP p} (a : M.V α) (b : N.V β) :
    (grTensor M N).V (zInvPAdd α β) :=
  grTensorMk (GrTensorRaw.pure a b)


private lemma grTensor_elim {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (P : ∀ {γ : ZInvP p}, (grTensor M N).V γ → Prop)
    (hzero : ∀ {γ}, P ((grTensor M N).zero (γ := γ)))
    (hadd : ∀ {γ} (u v : (grTensor M N).V γ), P u → P v → P ((grTensor M N).add u v))
    (hneg : ∀ {γ} (u : (grTensor M N).V γ), P u → P ((grTensor M N).neg u))
    (hsmul : ∀ {γ} (c : k) (u : (grTensor M N).V γ), P u → P ((grTensor M N).smul c u))
    (hpure : ∀ {α β} (a : M.V α) (b : N.V β), P (grTensorPure a b))
    {γ : ZInvP p} (z : (grTensor M N).V γ) : P z := by
  have hraw : ∀ {γ : ZInvP p} (rz : GrTensorRaw M N γ), P (grTensorMk rz) := by
    intro γ rz
    induction rz with
    | zero => exact hzero
    | add u v ihu ihv => exact hadd (grTensorMk u) (grTensorMk v) ihu ihv
    | neg u ihu => exact hneg (grTensorMk u) ihu
    | smul c u ihu => exact hsmul c (grTensorMk u) ihu
    | pure a b => exact hpure a b
  exact Quot.inductionOn z (fun rz => hraw rz)

private lemma zInvP_split_pos {p : Nat} (hp : 2 ≤ p) {ε : ZInvP p}
    (hε : zInvPLt hp zInvPZero ε) :
    ∃ ε₁ ε₂, zInvPLt hp zInvPZero ε₁ ∧ zInvPLt hp zInvPZero ε₂ ∧ zInvPAdd ε₁ ε₂ = ε := by
  rcases zInvP_div_p_pos hp hε with ⟨ε₁, hε₁, h2le⟩
  have hlt : zInvPLt hp ε₁ ε :=
    zInvPLt_of_lt_of_le hp (zInvPLt_add_right hp hε₁) h2le
  refine ⟨ε₁, zInvPAdd ε (zInvPNeg ε₁), hε₁, zInvP_sub_pos hp hlt, ?_⟩
  rw [zInvPAdd_comm ε, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]

private lemma grMod_cast_add {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (u v : M.V g₁) :
    e ▸ M.add u v = M.add (e ▸ u) (e ▸ v) := by
  cases e; rfl

private lemma grMod_cast_smul {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (c : k) (u : M.V g₁) :
    e ▸ M.smul c u = M.smul c (e ▸ u) := by
  cases e; rfl

private lemma grMod_cast_neg {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (u : M.V g₁) :
    e ▸ M.neg u = M.neg (e ▸ u) := by
  cases e; rfl

private lemma grTensorPure_cast_left {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α₁ α₂ β : ZInvP p} (e : α₁ = α₂) (a : M.V α₁) (b : N.V β) :
    congrArg (fun g => zInvPAdd g β) e ▸ grTensorPure a b = grTensorPure (e ▸ a) b := by
  cases e; rfl

private lemma grTensorPure_cast_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β₁ β₂ : ZInvP p} (e : β₁ = β₂) (a : M.V α) (b : N.V β₁) :
    congrArg (zInvPAdd α) e ▸ grTensorPure a b = grTensorPure a (e ▸ b) := by
  cases e; rfl


private lemma cutGrMod_cast_val {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    {U : Cut hp} {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : (cutGrMod k U).V g₁) :
    (e ▸ w : (cutGrMod k U).V g₂).1 = w.1 := by
  cases e; rfl

private lemma cut_isGrAlmostInvertible (k : Type) [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) :
    IsGrAlmostInvertible (cutGrMod k U) := by
  refine ⟨cutGrMod k (cutNeg hp U), ?_⟩
  have h1 := cutTensor_almost_iso k U (cutNeg hp U)
  rw [cutAdd_neg_cancel_thm hp U] at h1
  exact grAlmostIso_trans h1 (ideal_almost_iso_unit k hp)

private lemma cut_almostIso_sub {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} {U V : Cut hp}
    (h : GrAlmostIso (cutGrMod k U) (cutGrMod k V)) :
    ∀ γ, U.mem γ → V.mem γ := by
  rcases h with ⟨P, f, g, hf, hg⟩
  intro γ hγ
  rcases U.open_cut γ hγ with ⟨a, ha, haγ⟩
  have hδpos : zInvPLt hp zInvPZero (zInvPAdd γ (zInvPNeg a)) := zInvP_sub_pos hp haγ
  rcases zInvP_split_pos hp hδpos with ⟨δ₁, δ₂, hδ₁, hδ₂, hδsum⟩
  rcases hf.2 (cutEl U (1 : k) ha) hδ₁ with ⟨x, hx⟩
  apply Classical.byContradiction
  intro hnotV
  have hnotVa : ¬ V.mem (zInvPAdd a δ₁) := by
    intro hVa
    apply hnotV
    have hle : zInvPLe hp (zInvPAdd a δ₁) γ := by
      have h1 : zInvPAdd (zInvPAdd a δ₁) δ₂ = γ := by
        rw [zInvPAdd_assoc, hδsum, zInvPAdd_comm γ, ← zInvPAdd_assoc,
            zInvPAdd_neg, zInvPZero_add]
      rw [← h1]
      exact zInvPLe_add_right hp hδ₂.1
    exact V.upward _ _ hVa hle
  have hgx : g.f x = (cutGrMod k V).zero := by
    apply Subtype.ext
    show (g.f x).1 = 0
    apply Classical.byContradiction
    intro hne
    exact hnotVa ((g.f x).2 hne)
  have hPx0 : P.act hδ₂.1 x = P.zero := hg.1 x hgx hδ₂
  have hfx0 : f.f (P.act hδ₂.1 x) = (cutGrMod k U).zero := by
    rw [hPx0, grMod_hom_zero]
  rw [f.map_act, hx] at hfx0
  have hval : ((cutGrMod k U).act hδ₂.1 ((cutGrMod k U).act hδ₁.1 (cutEl U (1 : k) ha))).1 = 0 :=
    congrArg (fun z => z.1) hfx0
  exact field_one_ne_zero hval

private lemma cut_almostIso_iff (k : Type) [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U V : Cut hp) :
    GrAlmostIso (cutGrMod k U) (cutGrMod k V) ↔ U = V := by
  constructor
  · intro h
    exact cut_ext (fun γ => ⟨cut_almostIso_sub h γ, cut_almostIso_sub (grAlmostIso_symm h) γ⟩)
  · intro h; subst h; exact grAlmostIso_refl _

private lemma grMod_act_cast {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ₁ γ₂ δ : ZInvP p} (h : γ₁ = γ₂) (hδ : zInvPLe hp zInvPZero δ)
    (x : M.V γ₁) :
    M.act hδ (h ▸ x) = congrArg (fun g => zInvPAdd g δ) h ▸ M.act hδ x := by
  cases h; rfl

private lemma grTensorPure_balance {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    (a : M.V α) (b : N.V β)
    (heq : zInvPAdd (zInvPAdd α δ) β = zInvPAdd α (zInvPAdd β δ)) :
    heq ▸ grTensorPure (M.act hδ a) b = grTensorPure a (N.act hδ b) := by
  change heq ▸ grTensorMk (GrTensorRaw.pure (M.act hδ a) b) =
         grTensorMk (GrTensorRaw.pure a (N.act hδ b))
  rw [grTensor_cast_mk_p]
  exact Quot.sound (.act_balance hδ a b heq)

private lemma grTensor_act_pure_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    (a : M.V α) (b : N.V β)
    (heq : zInvPAdd α (zInvPAdd β δ) = zInvPAdd (zInvPAdd α β) δ) :
    heq ▸ grTensorPure a (N.act hδ b) = (grTensor M N).act hδ (grTensorPure a b) := by
  change heq ▸ grTensorMk (GrTensorRaw.pure a (N.act hδ b)) =
         grTensorMk ((zInvPAdd_assoc α β δ).symm ▸ GrTensorRaw.pure a (N.act hδ b))
  rw [grTensor_cast_mk_p]

private lemma grTensor_act_pure_left {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    (a : M.V α) (b : N.V β)
    (heq : zInvPAdd (zInvPAdd α δ) β = zInvPAdd (zInvPAdd α β) δ) :
    heq ▸ grTensorPure (M.act hδ a) b = (grTensor M N).act hδ (grTensorPure a b) := by
  have heq1 : zInvPAdd (zInvPAdd α δ) β = zInvPAdd α (zInvPAdd β δ) := by
    rw [zInvPAdd_assoc, zInvPAdd_comm δ β, ← zInvPAdd_assoc]
  have hbal := grTensorPure_balance hδ a b heq1
  have hcast := congrArg (fun q => (zInvPAdd_assoc α β δ).symm ▸ q) hbal
  rw [grMod_cast_merge] at hcast
  exact hcast.trans (grTensor_act_pure_right hδ a b (zInvPAdd_assoc α β δ).symm)

private lemma grTensor_pure_zero_left {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β : ZInvP p} (b : N.V β) :
    grTensorPure (M.zero (γ := α)) b = (grTensor M N).zero := by
  have h1 : grTensorPure (M.zero (γ := α)) b = grTensorPure (M.smul (0 : k) (M.zero (γ := α))) b := by
    rw [grMod_zero_smul]
  rw [h1]
  have h2 : grTensorPure (M.smul (0 : k) (M.zero (γ := α))) b =
            (grTensor M N).smul (0 : k) (grTensorPure (M.zero (γ := α)) b) :=
    Quot.sound (.pure_smul_left (0 : k) M.zero b)
  rw [h2, grMod_zero_smul]

private lemma grTensor_pure_zero_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β : ZInvP p} (a : M.V α) :
    grTensorPure a (N.zero (γ := β)) = (grTensor M N).zero := by
  have h1 : grTensorPure a (N.zero (γ := β)) = grTensorPure a (N.smul (0 : k) (N.zero (γ := β))) := by
    rw [grMod_zero_smul]
  rw [h1]
  have h2 : grTensorPure a (N.smul (0 : k) (N.zero (γ := β))) =
            (grTensor M N).smul (0 : k) (grTensorPure a (N.zero (γ := β))) :=
    Quot.sound (.pure_smul_right (0 : k) a N.zero)
  rw [h2, grMod_zero_smul]

private lemma grTensor_pure_neg_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} {α β : ZInvP p} (a : M.V α) (b : N.V β) :
    grTensorPure a (N.neg b) = (grTensor M N).neg (grTensorPure a b) := by
  rw [← grMod_neg_one_smul N b, ← grMod_neg_one_smul (grTensor M N)]
  exact Quot.sound (.pure_smul_right (-1 : k) a b)

private def grTensorIMap {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (f : GrModHom M N) :
    GrModHom (grTensor (idealGrMod k hp) M) (grTensor (idealGrMod k hp) N) :=
  grTensorLift
    (fun {_ _} r x => grTensorPure r (f.f x))
    (fun r₁ r₂ x => Quot.sound (.pure_add_left r₁ r₂ (f.f x)))
    (fun r x₁ x₂ => by rw [f.map_add]; exact Quot.sound (.pure_add_right r (f.f x₁) (f.f x₂)))
    (fun c r x => Quot.sound (.pure_smul_left c r (f.f x)))
    (fun c r x => by rw [f.map_smul]; exact Quot.sound (.pure_smul_right c r (f.f x)))
    (fun hδ r x => by rw [f.map_act]; exact grTensor_act_pure_right hδ r (f.f x) _)
    (fun hδ r x heq => by rw [f.map_act]; exact grTensorPure_balance hδ r (f.f x) heq)

private lemma idealTensor_pure_eq_of_f_eq {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} {M N : GrMod k hp} {f : GrModHom M N}
    (hf : IsAlmostIso f) {α β : ZInvP p} (r : (idealGrMod k hp).V α)
    (x₁ x₂ : M.V β) (heq : f.f x₁ = f.f x₂) :
    grTensorPure r x₁ = grTensorPure r x₂ := by
  by_cases hr : r.1 = 0
  · have hr0 : r = (idealGrMod k hp).zero := Subtype.ext hr
    rw [hr0, grTensor_pure_zero_left, grTensor_pure_zero_left]
  · have hαpos : zInvPLt hp zInvPZero α := r.2 hr
    rcases zInvP_split_pos hp hαpos with ⟨ε₁, ε₂, hε₁, hε₂, hεsum⟩
    have hdiff0 : f.f (M.add x₁ (M.neg x₂)) = N.zero := by
      rw [f.map_add, grMod_hom_neg, heq, N.add_neg_cancel]
    have hact0 : M.act hε₂.1 (M.add x₁ (M.neg x₂)) = M.zero := hf.1 _ hdiff0 hε₂
    have hact_eq : M.act hε₂.1 x₁ = M.act hε₂.1 x₂ := by
      rw [M.act_add, grMod_act_neg] at hact0
      have h1 : M.add (M.act hε₂.1 x₁) (M.neg (M.act hε₂.1 x₂)) =
                M.add (M.act hε₂.1 x₂) (M.neg (M.act hε₂.1 x₂)) := by
        rw [hact0, M.add_neg_cancel]
      exact grMod_add_cancel_right M h1
    have hr_eq : hεsum ▸ (idealGrMod k hp).act hε₂.1 (cutEl (cutZero hp) r.1 hε₁) = r := by
      apply Subtype.ext
      have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : (idealGrMod k hp).V g₁),
          (e ▸ w : (idealGrMod k hp).V g₂).1 = w.1 := by intro _ _ e _; cases e; rfl
      rw [hcast]; rfl
    have hmove : ∀ (x : M.V β),
        grTensorPure r x = (by rw [← hεsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc] :
            zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β) ▸
          grTensorPure (cutEl (cutZero hp) r.1 hε₁) (M.act hε₂.1 x) := by
      intro x
      have h1 : grTensorPure r x =
          congrArg (fun g => zInvPAdd g β) hεsum ▸
            grTensorPure ((idealGrMod k hp).act hε₂.1 (cutEl (cutZero hp) r.1 hε₁)) x :=
        (congrArg (fun w => grTensorPure w x) hr_eq.symm).trans (grTensorPure_cast_left hεsum _ x).symm
      have hbal_eq : zInvPAdd (zInvPAdd ε₁ ε₂) β = zInvPAdd ε₁ (zInvPAdd β ε₂) := by
        rw [zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
      have hbal := grTensorPure_balance hε₂.1 (cutEl (cutZero hp) r.1 hε₁) x hbal_eq
      have h2 := congrArg (fun q => (by rw [← hεsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc] :
          zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β) ▸ q) hbal.symm
      rw [grMod_cast_merge] at h2
      exact h1.trans h2.symm
    rw [hmove x₁, hmove x₂, hact_eq]

private lemma idealTensor_inv_indep {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} {M N : GrMod k hp} {f : GrModHom M N}
    (hf : IsAlmostIso f) {α β : ZInvP p} (c : k) (y : N.V β)
    {ε₁' ε₂' ε₁ ε₂ : ZInvP p}
    (hε₁' : zInvPLt hp zInvPZero ε₁') (hε₂' : zInvPLt hp zInvPZero ε₂') (hsum' : zInvPAdd ε₁' ε₂' = α)
    (hε₁ : zInvPLt hp zInvPZero ε₁) (hε₂ : zInvPLt hp zInvPZero ε₂) (hsum : zInvPAdd ε₁ ε₂ = α)
    (x' : M.V (zInvPAdd β ε₂')) (hx' : f.f x' = N.act hε₂'.1 y)
    (x : M.V (zInvPAdd β ε₂)) (hx : f.f x = N.act hε₂.1 y)
    (heq' : zInvPAdd ε₁' (zInvPAdd β ε₂') = zInvPAdd α β)
    (heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β) :
    heq' ▸ grTensorPure (cutEl (cutZero hp) c hε₁') x' =
    heq ▸ grTensorPure (cutEl (cutZero hp) c hε₁) x := by
  let I := idealGrMod k hp
  -- Prove the one-sided case ε₂_lo ≤ ε₂_hi cleanly as a helper
  have hone : ∀ {a₁ a₂ b₁ b₂ : ZInvP p}
      (ha₁ : zInvPLt hp zInvPZero a₁) (ha₂ : zInvPLt hp zInvPZero a₂) (hasum : zInvPAdd a₁ a₂ = α)
      (hb₁ : zInvPLt hp zInvPZero b₁) (hb₂ : zInvPLt hp zInvPZero b₂) (hbsum : zInvPAdd b₁ b₂ = α)
      (xa : M.V (zInvPAdd β a₂)) (hxa : f.f xa = N.act ha₂.1 y)
      (xb : M.V (zInvPAdd β b₂)) (hxb : f.f xb = N.act hb₂.1 y)
      (hea : zInvPAdd a₁ (zInvPAdd β a₂) = zInvPAdd α β)
      (heb : zInvPAdd b₁ (zInvPAdd β b₂) = zInvPAdd α β),
      zInvPLe hp a₂ b₂ →
      hea ▸ grTensorPure (cutEl (cutZero hp) c ha₁) xa =
      heb ▸ grTensorPure (cutEl (cutZero hp) c hb₁) xb := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hasum hb₁ hb₂ hbsum xa hxa xb hxb hea heb hle
    have hδ : zInvPLe hp zInvPZero (zInvPAdd b₂ (zInvPNeg a₂)) := zInvP_sub_nonneg hp hle
    have hb₂_eq : zInvPAdd a₂ (zInvPAdd b₂ (zInvPNeg a₂)) = b₂ := by
      rw [zInvPAdd_comm b₂, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    have ha₁_eq : zInvPAdd b₁ (zInvPAdd b₂ (zInvPNeg a₂)) = a₁ := by
      apply zInvPAdd_cancel_right (c := a₂)
      rw [hasum, zInvPAdd_assoc, zInvPAdd_comm (zInvPAdd b₂ _), hb₂_eq, hbsum]
    have hr_act : ha₁_eq ▸ I.act hδ (cutEl (cutZero hp) c hb₁) = cutEl (cutZero hp) c ha₁ :=
      Subtype.ext (cutGrMod_cast_val ha₁_eq _)
    let xb' : M.V (zInvPAdd β b₂) :=
      congrArg (zInvPAdd β) hb₂_eq ▸ (zInvPAdd_assoc β a₂ _ ▸ M.act hδ xa)
    have hfx_eq : f.f xb' = f.f xb := by
      show f.f (congrArg (zInvPAdd β) hb₂_eq ▸ (zInvPAdd_assoc β a₂ _ ▸ M.act hδ xa)) = f.f xb
      rw [grMod_hom_cast, grMod_hom_cast, f.map_act, hxa, hxb]
      have hsum_le : zInvPLe hp zInvPZero (zInvPAdd a₂ (zInvPAdd b₂ (zInvPNeg a₂))) :=
        zInvPAdd_le_add hp ha₂.1 hδ
      have hcomp := N.act_comp ha₂.1 hδ hsum_le y (zInvPAdd_assoc β a₂ _)
      rw [hcomp]
      exact grMod_act_eq_deg N hsum_le hb₂.1 hb₂_eq y
    have hstep1 := idealTensor_pure_eq_of_f_eq hf (cutEl (cutZero hp) c hb₁) xb' xb hfx_eq
    have hstep2 : grTensorPure (cutEl (cutZero hp) c ha₁) xa =
        congrArg (fun g => zInvPAdd g (zInvPAdd β a₂)) ha₁_eq ▸
          grTensorPure (I.act hδ (cutEl (cutZero hp) c hb₁)) xa :=
      (congrArg (fun w => grTensorPure w xa) hr_act.symm).trans (grTensorPure_cast_left ha₁_eq _ xa).symm
    have hbal_eq : zInvPAdd (zInvPAdd b₁ (zInvPAdd b₂ (zInvPNeg a₂))) (zInvPAdd β a₂) =
                   zInvPAdd b₁ (zInvPAdd (zInvPAdd β a₂) (zInvPAdd b₂ (zInvPNeg a₂))) := by
      rw [zInvPAdd_assoc, zInvPAdd_comm (zInvPAdd b₂ _), ← zInvPAdd_assoc]
    have hbal := grTensorPure_balance hδ (cutEl (cutZero hp) c hb₁) xa hbal_eq
    have hstep3 :
        congrArg (zInvPAdd b₁) (congrArg (zInvPAdd β) hb₂_eq) ▸
          (congrArg (zInvPAdd b₁) (zInvPAdd_assoc β a₂ _) ▸
            grTensorPure (cutEl (cutZero hp) c hb₁) (M.act hδ xa)) =
        grTensorPure (cutEl (cutZero hp) c hb₁) xb' := by
      rw [grTensorPure_cast_right, grTensorPure_cast_right]
    have hlhs : hea ▸ grTensorPure (cutEl (cutZero hp) c ha₁) xa =
        heb ▸ grTensorPure (cutEl (cutZero hp) c hb₁) xb' := by
      rw [hstep2, ← hstep3, ← hbal]
      simp only [grMod_cast_merge]; rfl
    exact hlhs.trans (congrArg (heb ▸ ·) hstep1)
  rcases zInvPLe_total hp ε₂' ε₂ with hle | hle
  · exact hone hε₁' hε₂' hsum' hε₁ hε₂ hsum x' hx' x hx heq' heq hle
  · exact (hone hε₁ hε₂ hsum hε₁' hε₂' hsum' x hx x' hx' heq heq' hle).symm

private noncomputable def grTensorI_iso_of_isAlmostIso {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} {M N : GrMod k hp} {f : GrModHom M N}
    (hf : IsAlmostIso f) :
    GrModIso (grTensor (idealGrMod k hp) M) (grTensor (idealGrMod k hp) N) := by
  let I := idealGrMod k hp
  let invPure : ∀ {α β : ZInvP p}, I.V α → N.V β → (grTensor I M).V (zInvPAdd α β) :=
    fun {α β} r y =>
      if hr : r.1 = 0 then (grTensor I M).zero
      else
        let hα : zInvPLt hp zInvPZero α := r.2 hr
        let hsplit := zInvP_split_pos hp hα
        let ε₁ := Classical.choose hsplit
        let h1 := Classical.choose_spec hsplit
        let ε₂ := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let x := Classical.choose (hf.2 y h2.2.1)
        have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
          rw [← h2.2.2, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
        heq ▸ grTensorPure (cutEl (cutZero hp) r.1 h2.1) x
  have hinvPure_spec : ∀ {α β : ZInvP p} (r : I.V α) (y : N.V β)
      {ε₁ ε₂ : ZInvP p} (hε₁ : zInvPLt hp zInvPZero ε₁) (hε₂ : zInvPLt hp zInvPZero ε₂)
      (hsum : zInvPAdd ε₁ ε₂ = α) (x : M.V (zInvPAdd β ε₂))
      (hx : f.f x = N.act hε₂.1 y)
      (heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β),
      invPure r y = heq ▸ grTensorPure (cutEl (cutZero hp) r.1 hε₁) x := by
    intro α β r y ε₁ ε₂ hε₁ hε₂ hsum x hx heq
    by_cases hr : r.1 = 0
    · simp only [invPure, hr, ↓reduceDIte]
      have h0 : cutEl (cutZero hp) (0 : k) hε₁ = I.zero := Subtype.ext rfl
      rw [h0, grTensor_pure_zero_left, grMod_cast_zero]
    · simp only [invPure, hr, ↓reduceDIte]
      let hsplit := zInvP_split_pos hp (r.2 hr)
      let h1 := Classical.choose_spec hsplit
      let h2 := Classical.choose_spec h1
      exact idealTensor_inv_indep hf r.1 y h2.1 h2.2.1 h2.2.2 hε₁ hε₂ hsum
        (Classical.choose (hf.2 y h2.2.1)) (Classical.choose_spec (hf.2 y h2.2.1)) x hx _ heq
  let invHom : GrModHom (grTensor I N) (grTensor I M) :=
    grTensorLift invPure
      (fun {α β} r₁ r₂ y => by
        by_cases hα : zInvPLt hp zInvPZero α
        · rcases zInvP_split_pos hp hα with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          rw [hinvPure_spec (I.add r₁ r₂) y hε₁ hε₂ hsum x hx heq,
              hinvPure_spec r₁ y hε₁ hε₂ hsum x hx heq,
              hinvPure_spec r₂ y hε₁ hε₂ hsum x hx heq]
          have hadd_el : cutEl (cutZero hp) (I.add r₁ r₂).1 hε₁ =
                         I.add (cutEl (cutZero hp) r₁.1 hε₁) (cutEl (cutZero hp) r₂.1 hε₁) :=
            Subtype.ext rfl
          rw [hadd_el]
          have hq : grTensorPure (I.add (cutEl (cutZero hp) r₁.1 hε₁) (cutEl (cutZero hp) r₂.1 hε₁)) x =
                    (grTensor I M).add (grTensorPure (cutEl (cutZero hp) r₁.1 hε₁) x)
                                       (grTensorPure (cutEl (cutZero hp) r₂.1 hε₁) x) :=
            Quot.sound (.pure_add_left _ _ x)
          rw [hq, grMod_cast_add]
        · have h1 : r₁.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r₁.2 hne)
          have h2 : r₂.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r₂.2 hne)
          have h12 : (I.add r₁ r₂).1 = 0 := by show r₁.1 + r₂.1 = 0; rw [h1, h2, add_zero]
          simp only [invPure, h1, h2, h12, ↓reduceDIte]
          exact ((grTensor I M).zero_add _).symm)
      (fun {α β} r y₁ y₂ => by
        by_cases hr : r.1 = 0
        · simp only [invPure, hr, ↓reduceDIte]
          exact ((grTensor I M).zero_add _).symm
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y₁ hε₂ with ⟨x₁, hx₁⟩
          rcases hf.2 y₂ hε₂ with ⟨x₂, hx₂⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          have hx12 : f.f (M.add x₁ x₂) = N.act hε₂.1 (N.add y₁ y₂) := by
            rw [f.map_add, hx₁, hx₂, N.act_add]
          rw [hinvPure_spec r (N.add y₁ y₂) hε₁ hε₂ hsum (M.add x₁ x₂) hx12 heq,
              hinvPure_spec r y₁ hε₁ hε₂ hsum x₁ hx₁ heq,
              hinvPure_spec r y₂ hε₁ hε₂ hsum x₂ hx₂ heq]
          have hq : grTensorPure (M := I) (cutEl (cutZero hp) r.1 hε₁) (M.add x₁ x₂) =
                    (grTensor I M).add (grTensorPure (M := I) (cutEl (cutZero hp) r.1 hε₁) x₁)
                                       (grTensorPure (M := I) (cutEl (cutZero hp) r.1 hε₁) x₂) :=
            Quot.sound (.pure_add_right _ x₁ x₂)
          exact (congrArg (heq ▸ ·) hq).trans (grMod_cast_add (grTensor I M) heq _ _))
      (fun {α β} c r y => by
        by_cases hα : zInvPLt hp zInvPZero α
        · rcases zInvP_split_pos hp hα with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          rw [hinvPure_spec (I.smul c r) y hε₁ hε₂ hsum x hx heq,
              hinvPure_spec r y hε₁ hε₂ hsum x hx heq]
          have hsmul_el : cutEl (cutZero hp) (I.smul c r).1 hε₁ =
                          I.smul c (cutEl (cutZero hp) r.1 hε₁) := Subtype.ext rfl
          rw [hsmul_el]
          have hq : grTensorPure (I.smul c (cutEl (cutZero hp) r.1 hε₁)) x =
                    (grTensor I M).smul c (grTensorPure (cutEl (cutZero hp) r.1 hε₁) x) :=
            Quot.sound (.pure_smul_left c _ x)
          rw [hq, grMod_cast_smul]
        · have h1 : r.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r.2 hne)
          have h2 : (I.smul c r).1 = 0 := by show c * r.1 = 0; rw [h1, mul_zero]
          simp only [invPure, h1, h2, ↓reduceDIte]
          exact (grMod_smul_zero (grTensor I M) c).symm)
      (fun {α β} c r y => by
        by_cases hr : r.1 = 0
        · simp only [invPure, hr, ↓reduceDIte]
          exact (grMod_smul_zero (grTensor I M) c).symm
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          have hcx : f.f (M.smul c x) = N.act hε₂.1 (N.smul c y) := by
            rw [f.map_smul, hx, N.act_smul]
          rw [hinvPure_spec r (N.smul c y) hε₁ hε₂ hsum (M.smul c x) hcx heq,
              hinvPure_spec r y hε₁ hε₂ hsum x hx heq]
          have hq : grTensorPure (M := I) (cutEl (cutZero hp) r.1 hε₁) (M.smul c x) =
                    (grTensor I M).smul c (grTensorPure (M := I) (cutEl (cutZero hp) r.1 hε₁) x) :=
            Quot.sound (.pure_smul_right c _ x)
          exact (congrArg (heq ▸ ·) hq).trans (grMod_cast_smul (grTensor I M) heq c _))
      (fun {α β δ} hδ r y => by
        by_cases hr : r.1 = 0
        · simp only [invPure, hr, ↓reduceDIte, grMod_cast_zero, grMod_act_zero_el]
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have hε₂δ : zInvPLt hp zInvPZero (zInvPAdd ε₂ δ) :=
            zInvPLt_of_lt_of_le hp hε₂ (zInvPLe_add_right hp hδ)
          have hdeg : zInvPAdd (zInvPAdd β ε₂) δ = zInvPAdd (zInvPAdd β δ) ε₂ := by
            rw [zInvPAdd_assoc, zInvPAdd_comm ε₂ δ, ← zInvPAdd_assoc]
          have hfx_r' : f.f (hdeg ▸ M.act hδ x) = N.act hε₂.1 (N.act hδ y) := by
            rw [grMod_hom_cast, f.map_act, hx]
            have h1 := N.act_comp hε₂.1 hδ hε₂δ.1 y (zInvPAdd_assoc β ε₂ δ)
            have h2 := N.act_comp hδ hε₂.1 (zInvPAdd_le_add hp hδ hε₂.1) y (zInvPAdd_assoc β δ ε₂)
            have h3 := grMod_act_eq_deg N hε₂δ.1 (zInvPAdd_le_add hp hδ hε₂.1) (zInvPAdd_comm ε₂ δ) y
            rw [← h2, ← h1, grMod_cast_merge] at h3
            have h4 := congrArg (fun w => (zInvPAdd_assoc β δ ε₂).symm ▸ w) h3
            rw [grMod_cast_merge, grMod_cast_merge] at h4
            exact h4
          have heq1 : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          have heq2 : zInvPAdd ε₁ (zInvPAdd (zInvPAdd β δ) ε₂) = zInvPAdd α (zInvPAdd β δ) := by
            rw [← hsum, zInvPAdd_comm (zInvPAdd β δ) ε₂, ← zInvPAdd_assoc]
          rw [hinvPure_spec r (N.act hδ y) hε₁ hε₂ hsum _ hfx_r' heq2,
              hinvPure_spec r y hε₁ hε₂ hsum x hx heq1,
              grMod_act_cast (grTensor I M) heq1 hδ]
          let r' : I.V ε₁ := cutEl (cutZero hp) r.1 hε₁
          have hcr := grTensorPure_cast_right (M := I) hdeg r' (M.act hδ x)
          have hact := grTensor_act_pure_right (M := I) hδ r' x
            (zInvPAdd_assoc ε₁ (zInvPAdd β ε₂) δ).symm
          rw [← hcr, ← hact, grMod_cast_merge, grMod_cast_merge, grMod_cast_merge])
      (fun {α β δ} hδ r y heq => by
        by_cases hr : r.1 = 0
        · have hr' : (I.act hδ r).1 = 0 := hr
          simp only [invPure, hr, hr', ↓reduceDIte, grMod_cast_zero]
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have hε₂δ : zInvPLt hp zInvPZero (zInvPAdd ε₂ δ) :=
            zInvPLt_of_lt_of_le hp hε₂ (zInvPLe_add_right hp hδ)
          have hsum' : zInvPAdd ε₁ (zInvPAdd ε₂ δ) = zInvPAdd α δ := by
            rw [← zInvPAdd_assoc, hsum]
          have heqL : zInvPAdd ε₁ (zInvPAdd β (zInvPAdd ε₂ δ)) = zInvPAdd (zInvPAdd α δ) β := by
            rw [← hsum', zInvPAdd_assoc, zInvPAdd_comm (zInvPAdd ε₂ δ) β, ← zInvPAdd_assoc]
          have hfx_δ : f.f (zInvPAdd_assoc β ε₂ δ ▸ M.act hδ x) = N.act hε₂δ.1 y := by
            rw [grMod_hom_cast, f.map_act, hx]
            exact N.act_comp hε₂.1 hδ hε₂δ.1 y (zInvPAdd_assoc β ε₂ δ)
          have hdeg : zInvPAdd (zInvPAdd β ε₂) δ = zInvPAdd (zInvPAdd β δ) ε₂ := by
            rw [zInvPAdd_assoc, zInvPAdd_comm ε₂ δ, ← zInvPAdd_assoc]
          have hfx_r' : f.f (hdeg ▸ M.act hδ x) = N.act hε₂.1 (N.act hδ y) := by
            rw [grMod_hom_cast, f.map_act, hx]
            have h1 := N.act_comp hε₂.1 hδ hε₂δ.1 y (zInvPAdd_assoc β ε₂ δ)
            have h2 := N.act_comp hδ hε₂.1 (zInvPAdd_le_add hp hδ hε₂.1) y (zInvPAdd_assoc β δ ε₂)
            have h3 := grMod_act_eq_deg N hε₂δ.1 (zInvPAdd_le_add hp hδ hε₂.1) (zInvPAdd_comm ε₂ δ) y
            rw [← h2, ← h1, grMod_cast_merge] at h3
            have h4 := congrArg (fun w => (zInvPAdd_assoc β δ ε₂).symm ▸ w) h3
            rw [grMod_cast_merge, grMod_cast_merge] at h4
            exact h4
          have heqR : zInvPAdd ε₁ (zInvPAdd (zInvPAdd β δ) ε₂) = zInvPAdd α (zInvPAdd β δ) := by
            rw [← hsum, zInvPAdd_comm (zInvPAdd β δ) ε₂, ← zInvPAdd_assoc]
          rw [hinvPure_spec (I.act hδ r) y hε₁ hε₂δ hsum' _ hfx_δ heqL,
              hinvPure_spec r (N.act hδ y) hε₁ hε₂ hsum _ hfx_r' heqR]
          have hr_val : (I.act hδ r).1 = r.1 := rfl
          let r' : I.V ε₁ := cutEl (cutZero hp) r.1 hε₁
          rw [hr_val]
          change heq ▸ heqL ▸ grTensorPure (M := I) r' (zInvPAdd_assoc β ε₂ δ ▸ M.act hδ x) =
                 heqR ▸ grTensorPure (M := I) r' (hdeg ▸ M.act hδ x)
          rw [← grTensorPure_cast_right (M := I) (zInvPAdd_assoc β ε₂ δ),
              ← grTensorPure_cast_right (M := I) hdeg,
              grMod_cast_merge, grMod_cast_merge, grMod_cast_merge])
  refine ⟨grTensorIMap f, invHom, ?_, ?_⟩
  · intro γ z
    refine grTensor_elim (P := fun {γ} z => invHom.f ((grTensorIMap f).f z) = z)
      (by exact (congrArg invHom.f (grMod_hom_zero _)).trans (grMod_hom_zero _))
      (fun u v ihu ihv => by rw [(grTensorIMap f).map_add, invHom.map_add, ihu, ihv])
      (fun u ihu => by rw [grMod_hom_neg, grMod_hom_neg, ihu])
      (fun c u ihu => by rw [(grTensorIMap f).map_smul, invHom.map_smul, ihu])
      (fun {α β} r x => by
        show invPure r (f.f x) = grTensorPure r x
        by_cases hr : r.1 = 0
        · simp only [invPure, hr, ↓reduceDIte]
          have hr0 : r = I.zero := Subtype.ext hr
          rw [hr0, grTensor_pure_zero_left]
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          rw [hinvPure_spec r (f.f x) hε₁ hε₂ hsum (M.act hε₂.1 x) (f.map_act hε₂.1 x) heq]
          have hbal_eq : zInvPAdd (zInvPAdd ε₁ ε₂) β = zInvPAdd ε₁ (zInvPAdd β ε₂) := by
            rw [zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          have hbal := grTensorPure_balance (M := I) hε₂.1 (cutEl (cutZero hp) r.1 hε₁) x hbal_eq
          have hr_eq : hsum ▸ I.act hε₂.1 (cutEl (cutZero hp) r.1 hε₁) = r := by
            apply Subtype.ext
            have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁), (e ▸ w : I.V g₂).1 = w.1 := by
              intro _ _ e _; cases e; rfl
            rw [hcast]; rfl
          have h3 : grTensorPure (M := I) r x =
              congrArg (fun g => zInvPAdd g β) hsum ▸ grTensorPure (M := I) (I.act hε₂.1 (cutEl (cutZero hp) r.1 hε₁)) x := by
            have h := congrArg (fun w => grTensorPure (M := I) w x) hr_eq.symm
            rw [← grTensorPure_cast_left (M := I)] at h
            exact h
          rw [← hbal, grMod_cast_merge, h3]) z
  · intro γ z
    refine grTensor_elim (P := fun {γ} z => (grTensorIMap f).f (invHom.f z) = z)
      (by exact (congrArg (grTensorIMap f).f (grMod_hom_zero _)).trans (grMod_hom_zero _))
      (fun u v ihu ihv => by rw [invHom.map_add, (grTensorIMap f).map_add, ihu, ihv])
      (fun u ihu => by rw [grMod_hom_neg, grMod_hom_neg, ihu])
      (fun c u ihu => by rw [invHom.map_smul, (grTensorIMap f).map_smul, ihu])
      (fun {α β} r y => by
        show (grTensorIMap f).f (invPure r y) = grTensorPure r y
        by_cases hr : r.1 = 0
        · simp only [invPure, hr, ↓reduceDIte]
          have hr0 : r = I.zero := Subtype.ext hr
          rw [hr0, grMod_hom_zero, grTensor_pure_zero_left]
        · rcases zInvP_split_pos hp (r.2 hr) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
          rcases hf.2 y hε₂ with ⟨x, hx⟩
          have heq : zInvPAdd ε₁ (zInvPAdd β ε₂) = zInvPAdd α β := by
            rw [← hsum, zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          rw [hinvPure_spec r y hε₁ hε₂ hsum x hx heq, grMod_hom_cast]
          show heq ▸ grTensorPure (cutEl (cutZero hp) r.1 hε₁) (f.f x) = grTensorPure r y
          rw [hx]
          have hbal_eq : zInvPAdd (zInvPAdd ε₁ ε₂) β = zInvPAdd ε₁ (zInvPAdd β ε₂) := by
            rw [zInvPAdd_assoc, zInvPAdd_comm ε₂ β, ← zInvPAdd_assoc]
          have hbal := grTensorPure_balance (M := I) hε₂.1 (cutEl (cutZero hp) r.1 hε₁) y hbal_eq
          have hr_eq : hsum ▸ I.act hε₂.1 (cutEl (cutZero hp) r.1 hε₁) = r := by
            apply Subtype.ext
            have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁), (e ▸ w : I.V g₂).1 = w.1 := by
              intro _ _ e _; cases e; rfl
            rw [hcast]; rfl
          have h3 : grTensorPure (M := I) r y =
              congrArg (fun g => zInvPAdd g β) hsum ▸ grTensorPure (M := I) (I.act hε₂.1 (cutEl (cutZero hp) r.1 hε₁)) y := by
            have h := congrArg (fun w => grTensorPure (M := I) w y) hr_eq.symm
            rw [← grTensorPure_cast_left (M := I)] at h
            exact h
          rw [← hbal, grMod_cast_merge, h3]) z

private def ideal_tensor_unit_iso (k : Type) [Field k] [DecidableEq k]
    {p : Nat} (hp : 2 ≤ p) :
    GrModIso (grTensor (idealGrMod k hp) (unitGrMod k hp)) (idealGrMod k hp) := by
  let I := idealGrMod k hp
  let R := unitGrMod k hp
  let toHom : GrModHom (grTensor I R) I :=
    grTensorLift
      (fun {α β} (r : I.V α) (s : R.V β) =>
        ⟨r.1 * s.1, fun hne => by
          have hr : r.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
          have hs : s.1 ≠ 0 := fun h => hne (by rw [h, mul_zero])
          have h1 : zInvPLt hp zInvPZero α := r.2 hr
          have h2 : zInvPLe hp zInvPZero β := s.2 hs
          exact zInvPLt_of_lt_of_le hp h1 (zInvPLe_add_right hp h2)⟩)
      (fun r₁ r₂ s => Subtype.ext (add_mul r₁.1 r₂.1 s.1))
      (fun r s₁ s₂ => Subtype.ext (mul_add r.1 s₁.1 s₂.1))
      (fun c r s => Subtype.ext (mul_assoc c r.1 s.1))
      (fun c r s => Subtype.ext (by show r.1 * (c * s.1) = c * (r.1 * s.1); rw [← mul_assoc, mul_comm r.1 c, mul_assoc]))
      (fun hδ r s => Subtype.ext (cutGrMod_cast_val _ _))
      (fun hδ r s heq => Subtype.ext (cutGrMod_cast_val _ _))
  let rOne : R.V zInvPZero := ⟨(1 : k), fun _ => zInvPLe_refl hp zInvPZero⟩
  let invHom : GrModHom I (grTensor I R) :=
    { f := fun {γ} r => zInvPAdd_zero γ ▸ grTensorPure r rOne
      map_add := fun {γ} r₁ r₂ => by
        have hq : grTensorPure (I.add r₁ r₂) rOne =
                  (grTensor I R).add (grTensorPure r₁ rOne) (grTensorPure r₂ rOne) :=
          Quot.sound (.pure_add_left r₁ r₂ rOne)
        rw [hq, grMod_cast_add]
      map_smul := fun {γ} c r => by
        have hq : grTensorPure (I.smul c r) rOne =
                  (grTensor I R).smul c (grTensorPure r rOne) :=
          Quot.sound (.pure_smul_left c r rOne)
        rw [hq, grMod_cast_smul]
      map_act := fun {γ δ} hδ r => by
        have heq : zInvPAdd (zInvPAdd γ δ) zInvPZero = zInvPAdd (zInvPAdd γ zInvPZero) δ := by
          rw [zInvPAdd_zero, zInvPAdd_zero]
        have h1 := grTensor_act_pure_left (M := I) (N := R) hδ r rOne heq
        rw [grMod_act_cast (grTensor I R) (zInvPAdd_zero γ) hδ, ← h1, grMod_cast_merge] }
  refine ⟨toHom, invHom, ?_, ?_⟩
  · intro γ z
    refine grTensor_elim (P := fun {γ} z => invHom.f (toHom.f z) = z)
      (by exact (congrArg invHom.f (grMod_hom_zero _)).trans (grMod_hom_zero _))
      (fun u v ihu ihv => by rw [toHom.map_add, invHom.map_add, ihu, ihv])
      (fun u ihu => by rw [grMod_hom_neg, grMod_hom_neg, ihu])
      (fun c u ihu => by rw [toHom.map_smul, invHom.map_smul, ihu])
      (fun {α β} r s => by
        by_cases hs : s.1 = 0
        · have hs0 : s = R.zero := Subtype.ext hs
          rw [hs0, grTensor_pure_zero_right, grMod_hom_zero, grMod_hom_zero]
        · have hβ : zInvPLe hp zInvPZero β := s.2 hs
          have hs_eq : zInvPZero_add β ▸ R.act hβ (R.smul s.1 rOne) = s := by
            apply Subtype.ext
            have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : R.V g₁), (e ▸ w : R.V g₂).1 = w.1 := by
              intro _ _ e _; cases e; rfl
            rw [hcast]
            show s.1 * (1 : k) = s.1
            rw [mul_one]
          have h1 : grTensorPure r s =
              congrArg (zInvPAdd α) (zInvPZero_add β) ▸
                grTensorPure r (R.act hβ (R.smul s.1 rOne)) := by
            have h := congrArg (grTensorPure (M := I) (N := R) r) hs_eq.symm
            rw [← grTensorPure_cast_right (M := I) (N := R)] at h
            exact h
          have hbal_eq : zInvPAdd (zInvPAdd α β) zInvPZero = zInvPAdd α (zInvPAdd zInvPZero β) := by
            rw [zInvPAdd_zero, zInvPZero_add]
          have hbal := grTensorPure_balance hβ r (R.smul s.1 rOne) hbal_eq
          have hsmul : grTensorPure (I.act hβ r) (R.smul s.1 rOne) =
                       grTensorPure (I.smul s.1 (I.act hβ r)) rOne := by
            have hL : grTensorPure (I.smul s.1 (I.act hβ r)) rOne =
                      (grTensor I R).smul s.1 (grTensorPure (I.act hβ r) rOne) :=
              Quot.sound (.pure_smul_left s.1 _ rOne)
            have hR : grTensorPure (I.act hβ r) (R.smul s.1 rOne) =
                      (grTensor I R).smul s.1 (grTensorPure (I.act hβ r) rOne) :=
              Quot.sound (.pure_smul_right s.1 _ rOne)
            rw [hL, hR]
          have hto_eq : toHom.f (grTensorPure r s) = I.smul s.1 (I.act hβ r) := by
            apply Subtype.ext
            show r.1 * s.1 = s.1 * r.1
            rw [mul_comm]
          rw [hto_eq, h1, ← hbal, hsmul, grMod_cast_merge]) z
  · intro γ r
    apply Subtype.ext
    rw [grMod_hom_cast]
    have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁), (e ▸ w : I.V g₂).1 = w.1 := by
      intro _ _ e _; cases e; rfl
    rw [hcast]
    show r.1 * (1 : k) = r.1
    rw [mul_one]

private def grModIsoComp {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {L M N : GrMod k hp} (e₁ : GrModIso L M) (e₂ : GrModIso M N) : GrModIso L N where
  toHom := grModHomComp e₂.toHom e₁.toHom
  invHom := grModHomComp e₁.invHom e₂.invHom
  left_inv x := by show e₁.invHom.f (e₂.invHom.f (e₂.toHom.f (e₁.toHom.f x))) = x; rw [e₂.left_inv, e₁.left_inv]
  right_inv y := by show e₂.toHom.f (e₁.toHom.f (e₁.invHom.f (e₂.invHom.f y))) = y; rw [e₁.right_inv, e₂.right_inv]

private def grModIsoSymm {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : GrMod k hp} (e : GrModIso M N) : GrModIso N M where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def shiftGrMod {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) (α₀ : ZInvP p) : GrMod k hp where
  V γ := M.V (zInvPAdd γ α₀)
  zero := M.zero
  add := M.add
  neg := M.neg
  smul := M.smul
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_neg_cancel := M.add_neg_cancel
  smul_add := M.smul_add
  add_smul := M.add_smul
  smul_smul := M.smul_smul
  one_smul := M.one_smul
  act {γ δ} hδ x :=
    (by rw [zInvPAdd_assoc, zInvPAdd_comm α₀ δ, ← zInvPAdd_assoc] :
        zInvPAdd (zInvPAdd γ α₀) δ = zInvPAdd (zInvPAdd γ δ) α₀) ▸ M.act hδ x
  act_add {γ δ} hδ x y := by rw [M.act_add, grMod_cast_add]
  act_smul {γ δ} hδ c x := by rw [M.act_smul, grMod_cast_smul]
  act_zero {γ} h0 x heq := by
    have h1 : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : M.V (zInvPAdd g₁ α₀)),
        (e ▸ w : M.V (zInvPAdd g₂ α₀)) = congrArg (fun g => zInvPAdd g α₀) e ▸ w := by
      intro _ _ e _; cases e; rfl
    rw [h1, grMod_cast_merge]
    exact M.act_zero h0 x (zInvPAdd_zero (zInvPAdd γ α₀))
  act_comp {γ δ₁ δ₂} h₁ h₂ h₁₂ x heq := by
    have h1 : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : M.V (zInvPAdd g₁ α₀)),
        (e ▸ w : M.V (zInvPAdd g₂ α₀)) = congrArg (fun g => zInvPAdd g α₀) e ▸ w := by
      intro _ _ e _; cases e; rfl
    rw [h1, grMod_act_cast, grMod_cast_merge, grMod_cast_merge]
    have hcomp := M.act_comp h₁ h₂ h₁₂ x (zInvPAdd_assoc (zInvPAdd γ α₀) δ₁ δ₂)
    rw [← hcomp, grMod_cast_merge]

private lemma grMod_cast_add_right {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) (α₀ : ZInvP p) {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
    (w : M.V (zInvPAdd g₁ α₀)) :
    (@Eq.rec (ZInvP p) g₁ (fun g _ => M.V (zInvPAdd g α₀)) w g₂ e) =
      (congrArg (fun g => zInvPAdd g α₀) e ▸ w) := by
  cases e; rfl

private lemma grMod_add_add_comm {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (a b c d : M.V γ) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc M.add (M.add a b) (M.add c d)
      = M.add a (M.add b (M.add c d)) := M.add_assoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c b d]
    _ = M.add (M.add a c) (M.add b d) := (M.add_assoc a c (M.add b d)).symm

private lemma grMod_neg_add_distrib {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : GrMod k hp) {γ : ZInvP p} (a b : M.V γ) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  rw [← grMod_neg_one_smul M (M.add a b), ← grMod_neg_one_smul M a, ← grMod_neg_one_smul M b, M.smul_add]

private def zInvPNatMul {p : Nat} : Nat → ZInvP p → ZInvP p
  | 0, _ => zInvPZero
  | n + 1, ε => zInvPAdd (zInvPNatMul n ε) ε

private lemma zInvP_archimedean {p : Nat} (hp : 2 ≤ p) {ε : ZInvP p}
    (hε : zInvPLt hp zInvPZero ε) (x y : ZInvP p) :
    ∃ n : Nat, zInvPLt hp y (zInvPAdd x (zInvPNatMul n ε)) := by
  have hmul : ∀ (n : Nat) (r : ZInvPRaw p),
      zInvPNatMul n (Quot.mk (zInvPRel p) r) = Quot.mk (zInvPRel p) ⟨(n : Int) * r.num, r.exp⟩ := by
    intro n r
    induction n with
    | zero =>
        apply Quot.sound
        show 0 * (p : Int) ^ r.exp = ((0 : Nat) : Int) * r.num * (p : Int) ^ 0
        simp
    | succ m ih =>
        show zInvPAdd (zInvPNatMul m (Quot.mk _ r)) (Quot.mk _ r) = _
        rw [ih]
        apply Quot.sound
        show ((m : Int) * r.num * (p : Int) ^ r.exp + r.num * (p : Int) ^ r.exp) * (p : Int) ^ r.exp =
             ((m + 1 : Nat) : Int) * r.num * (p : Int) ^ (r.exp + r.exp)
        have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [Int.pow_add, hm1, Int.add_mul (m : Int) 1 r.num, Int.one_mul, ← Int.add_mul, Int.mul_assoc]
  revert hε
  refine Quot.inductionOn ε fun rε => Quot.inductionOn x fun rx => Quot.inductionOn y fun ry hε => ?_
  have hpos_p : (0 : Int) < (p : Int) := by omega
  have hpos_pow : ∀ e : Nat, (0 : Int) < (p : Int) ^ e := fun e => Int.pow_pos hpos_p
  have hrε_pos : 0 < rε.num := by
    have hle : 0 * (p : Int) ^ rε.exp ≤ rε.num * (p : Int) ^ 0 := hε.1
    have hne : rε.num ≠ 0 := by
      intro h0
      apply hε.2
      apply Quot.sound
      show 0 * (p : Int) ^ rε.exp = rε.num * (p : Int) ^ 0
      rw [h0]; simp
    simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hle
    omega
  let A : Int := ry.num * (p : Int) ^ (rx.exp + rε.exp) - rx.num * (p : Int) ^ (rε.exp + ry.exp)
  let n : Nat := A.toNat + 1
  refine ⟨n, ?_⟩
  rw [hmul n rε]
  have hlt : ry.num * (p : Int) ^ (rx.exp + rε.exp) <
      (rx.num * (p : Int) ^ rε.exp + (n : Int) * rε.num * (p : Int) ^ rx.exp) * (p : Int) ^ ry.exp := by
    have h1 : (rx.num * (p : Int) ^ rε.exp + (n : Int) * rε.num * (p : Int) ^ rx.exp) * (p : Int) ^ ry.exp =
              rx.num * (p : Int) ^ (rε.exp + ry.exp) + (n : Int) * rε.num * (p : Int) ^ (rx.exp + ry.exp) := by
      rw [Int.add_mul, Int.pow_add, Int.pow_add, Int.mul_assoc, Int.mul_assoc]
    rw [h1]
    have h2 : A < (n : Int) := by
      have : A ≤ (A.toNat : Int) := by cases A <;> simp <;> omega
      omega
    have h3 : (1 : Int) ≤ rε.num * (p : Int) ^ (rx.exp + ry.exp) := by
      have hp1 : (1 : Int) ≤ (p : Int) ^ (rx.exp + ry.exp) := by have := hpos_pow (rx.exp + ry.exp); omega
      have hmul1 : (1 : Int) * 1 ≤ rε.num * (p : Int) ^ (rx.exp + ry.exp) :=
        Int.mul_le_mul (by omega) hp1 (by omega) (by omega)
      omega
    have h4 : (n : Int) * 1 ≤ (n : Int) * (rε.num * (p : Int) ^ (rx.exp + ry.exp)) :=
      Int.mul_le_mul_of_nonneg_left h3 (by omega)
    rw [Int.mul_one, ← Int.mul_assoc] at h4
    omega
  exact ⟨Int.le_of_lt hlt, fun heq => by
    have hle : zInvPLe hp (zInvPAdd (Quot.mk (zInvPRel p) rx) (Quot.mk (zInvPRel p) ⟨(n : Int) * rε.num, rε.exp⟩)) (Quot.mk (zInvPRel p) ry) :=
      heq ▸ zInvPLe_refl hp (Quot.mk (zInvPRel p) ry)
    change (rx.num * (p : Int) ^ rε.exp + (n : Int) * rε.num * (p : Int) ^ rx.exp) * (p : Int) ^ ry.exp ≤
           ry.num * (p : Int) ^ (rx.exp + rε.exp) at hle
    omega⟩

private lemma located_of_upward {p : Nat} (hp : 2 ≤ p) (P : ZInvP p → Prop)
    (hne : ∃ a, P a) (hpr : ∃ b, ¬ P b)
    (hup : ∀ a b, P a → zInvPLe hp a b → P b) :
    ∀ ε, zInvPLt hp zInvPZero ε → ∃ a b, P a ∧ ¬ P b ∧ zInvPLt hp a (zInvPAdd b ε) := by
  intro ε hε
  rcases zInvP_split_pos hp hε with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
  rcases hne with ⟨a₀, ha₀⟩
  rcases hpr with ⟨b₀, hb₀⟩
  rcases zInvP_archimedean hp hε₁ b₀ a₀ with ⟨n, hn⟩
  have hPn : P (zInvPAdd b₀ (zInvPNatMul n ε₁)) := hup a₀ _ ha₀ hn.1
  have hfind : ∀ m : Nat, P (zInvPAdd b₀ (zInvPNatMul m ε₁)) →
      ∃ k : Nat, ¬ P (zInvPAdd b₀ (zInvPNatMul k ε₁)) ∧
                 P (zInvPAdd b₀ (zInvPNatMul (k + 1) ε₁)) := by
    intro m
    induction m with
    | zero =>
        intro h0
        rw [show zInvPNatMul 0 ε₁ = zInvPZero from rfl, zInvPAdd_zero] at h0
        exact False.elim (hb₀ h0)
    | succ k ih =>
        intro hk1
        by_cases hk : P (zInvPAdd b₀ (zInvPNatMul k ε₁))
        · exact ih hk
        · exact ⟨k, hk, hk1⟩
  rcases hfind n hPn with ⟨k, hnk, hk1⟩
  refine ⟨zInvPAdd b₀ (zInvPNatMul (k + 1) ε₁), zInvPAdd b₀ (zInvPNatMul k ε₁), hk1, hnk, ?_⟩
  show zInvPLt hp (zInvPAdd b₀ (zInvPAdd (zInvPNatMul k ε₁) ε₁))
                  (zInvPAdd (zInvPAdd b₀ (zInvPNatMul k ε₁)) ε)
  rw [← zInvPAdd_assoc, ← hsum, ← zInvPAdd_assoc]
  exact zInvPLt_add_right hp hε₂

private lemma invertible_eq_cut {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (L : GrMod k hp) (hL : IsGrAlmostInvertible L) :
    ∃ U : Cut hp, GrAlmostIso L (cutGrMod k U) ∧
      ∀ V : Cut hp, GrAlmostIso L (cutGrMod k V) → V = U := by
  let I := idealGrMod k hp
  rcases hL with ⟨L', P, f, g, hf, hg⟩
  let evIso : GrModIso (grTensor I (grTensor L L')) I :=
    grModIsoComp (grModIsoSymm (grTensorI_iso_of_isAlmostIso hf))
      (grModIsoComp (grTensorI_iso_of_isAlmostIso hg) (ideal_tensor_unit_iso k hp))
  let evalPair : ∀ {α β γ : ZInvP p}, I.V α → L.V β → L'.V γ → I.V (zInvPAdd α (zInvPAdd β γ)) :=
    fun r x y => evIso.toHom.f (grTensorPure r (grTensorPure x y))
  let actI : ∀ {α β : ZInvP p}, I.V α → L.V β → L.V (zInvPAdd β α) :=
    fun r x => if h : r.1 = 0 then L.zero else L.smul r.1 (L.act (r.2 h).1 x)
  have hactI_zero_left : ∀ {α β : ZInvP p} (r : I.V α) (x : L.V β),
      r.1 = 0 → actI r x = L.zero := fun r x hr => dif_pos hr
  have hactI_add_left : ∀ {α β : ZInvP p} (r₁ r₂ : I.V α) (x : L.V β),
      actI (I.add r₁ r₂) x = L.add (actI r₁ x) (actI r₂ x) := by
    intro α β r₁ r₂ x
    by_cases hα : zInvPLt hp zInvPZero α
    · have hact : ∀ r : I.V α, actI r x = L.smul r.1 (L.act hα.1 x) := by
        intro r
        by_cases hr : r.1 = 0
        · simp only [actI, hr, ↓reduceDIte, grMod_zero_smul]
        · simp only [actI, hr, ↓reduceDIte]
      rw [hact (I.add r₁ r₂), hact r₁, hact r₂]
      exact L.add_smul r₁.1 r₂.1 (L.act hα.1 x)
    · have h1 : r₁.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r₁.2 hne)
      have h2 : r₂.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r₂.2 hne)
      have h12 : (I.add r₁ r₂).1 = 0 := by show r₁.1 + r₂.1 = 0; rw [h1, h2, add_zero]
      rw [hactI_zero_left _ _ h12, hactI_zero_left _ _ h1, hactI_zero_left _ _ h2, L.zero_add]
  have hactI_add_right : ∀ {α β : ZInvP p} (r : I.V α) (x₁ x₂ : L.V β),
      actI r (L.add x₁ x₂) = L.add (actI r x₁) (actI r x₂) := by
    intro α β r x₁ x₂
    by_cases hr : r.1 = 0
    · simp only [actI, hr, ↓reduceDIte, L.zero_add]
    · simp only [actI, hr, ↓reduceDIte, L.act_add, L.smul_add]
  have hactI_smul_left : ∀ {α β : ZInvP p} (c : k) (r : I.V α) (x : L.V β),
      actI (I.smul c r) x = L.smul c (actI r x) := by
    intro α β c r x
    by_cases hα : zInvPLt hp zInvPZero α
    · have hact : ∀ w : I.V α, actI w x = L.smul w.1 (L.act hα.1 x) := by
        intro w
        by_cases hw : w.1 = 0
        · simp only [actI, hw, ↓reduceDIte, grMod_zero_smul]
        · simp only [actI, hw, ↓reduceDIte]
      rw [hact (I.smul c r), hact r]
      exact L.smul_smul c r.1 (L.act hα.1 x)
    · have h1 : r.1 = 0 := by apply Classical.byContradiction; intro hne; exact hα (r.2 hne)
      have h2 : (I.smul c r).1 = 0 := by show c * r.1 = 0; rw [h1, mul_zero]
      rw [hactI_zero_left _ _ h2, hactI_zero_left _ _ h1, grMod_smul_zero]
  have hactI_smul_right : ∀ {α β : ZInvP p} (c : k) (r : I.V α) (x : L.V β),
      actI r (L.smul c x) = L.smul c (actI r x) := by
    intro α β c r x
    by_cases hr : r.1 = 0
    · simp only [actI, hr, ↓reduceDIte, grMod_smul_zero]
    · simp only [actI, hr, ↓reduceDIte, L.act_smul, ← L.smul_smul, mul_comm r.1 c]
  have hactI_act_left : ∀ {α β δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
      (r : I.V α) (x : L.V β) (heq : zInvPAdd (zInvPAdd β α) δ = zInvPAdd β (zInvPAdd α δ)),
      heq ▸ L.act hδ (actI r x) = actI (I.act hδ r) x := by
    intro α β δ hδ r x heq
    by_cases hr : r.1 = 0
    · have hr' : (I.act hδ r).1 = 0 := hr
      simp only [actI, hr, hr', ↓reduceDIte, grMod_act_zero_el, grMod_cast_zero]
    · have hr' : (I.act hδ r).1 ≠ 0 := hr
      simp only [actI, hr, hr', ↓reduceDIte]
      rw [L.act_smul, grMod_cast_smul]
      exact congrArg (L.smul r.1) (L.act_comp (r.2 hr).1 hδ ((I.act hδ r).2 hr').1 x heq)
  have hactI_act_right : ∀ {α β δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
      (r : I.V α) (x : L.V β) (heq : zInvPAdd (zInvPAdd β α) δ = zInvPAdd (zInvPAdd β δ) α),
      heq ▸ L.act hδ (actI r x) = actI r (L.act hδ x) := by
    intro α β δ hδ r x heq
    by_cases hr : r.1 = 0
    · simp only [actI, hr, ↓reduceDIte, grMod_act_zero_el, grMod_cast_zero]
    · simp only [actI, hr, ↓reduceDIte]
      rw [L.act_smul, grMod_cast_smul]
      apply congrArg (L.smul r.1)
      have h1 := L.act_comp (r.2 hr).1 hδ (zInvPAdd_le_add hp (r.2 hr).1 hδ) x (zInvPAdd_assoc β α δ)
      have h2 := L.act_comp hδ (r.2 hr).1 (zInvPAdd_le_add hp hδ (r.2 hr).1) x (zInvPAdd_assoc β δ α)
      have h3 := grMod_act_eq_deg L (zInvPAdd_le_add hp (r.2 hr).1 hδ) (zInvPAdd_le_add hp hδ (r.2 hr).1)
                   (zInvPAdd_comm α δ) x
      rw [← h1, ← h2, grMod_cast_merge] at h3
      have h4 := congrArg (fun w => (zInvPAdd_assoc β δ α).symm ▸ w) h3
      rw [grMod_cast_merge, grMod_cast_merge] at h4
      exact h4
  have htrace_kill : ∀ {δ α β γ : ZInvP p} (d : I.V δ) (a : L.V α) (b : L'.V β) (u : L.V γ),
      (evalPair d u b).1 = 0 → actI (evalPair d a b) u = L.zero := by
    intro δ α β γ d a b u hu0
    have hdeg_in : ∀ (αr βx γy : ZInvP p),
        zInvPAdd βx (zInvPAdd αr (zInvPAdd α γy)) = zInvPAdd (zInvPAdd βx γy) (zInvPAdd αr α) := by
      intro αr βx γy
      calc zInvPAdd βx (zInvPAdd αr (zInvPAdd α γy))
          = zInvPAdd βx (zInvPAdd (zInvPAdd αr α) γy) := by rw [zInvPAdd_assoc]
        _ = zInvPAdd βx (zInvPAdd γy (zInvPAdd αr α)) := by rw [zInvPAdd_comm (zInvPAdd αr α) γy]
        _ = zInvPAdd (zInvPAdd βx γy) (zInvPAdd αr α) := by rw [← zInvPAdd_assoc]
    have hdeg_out : ∀ (αr η : ZInvP p),
        zInvPAdd η (zInvPAdd αr α) = zInvPAdd (zInvPAdd αr η) α := by
      intro αr η
      rw [← zInvPAdd_assoc, zInvPAdd_comm η αr]
    have heval_act_r : ∀ {αr γy δ' : ZInvP p} (hδ' : zInvPLe hp zInvPZero δ') (r : I.V αr) (y : L'.V γy),
        evalPair r a (L'.act hδ' y) =
        (by rw [zInvPAdd_assoc, zInvPAdd_assoc] :
            zInvPAdd (zInvPAdd αr (zInvPAdd α γy)) δ' = zInvPAdd αr (zInvPAdd α (zInvPAdd γy δ'))) ▸
          I.act hδ' (evalPair r a y) := by
      intro αr γy δ' hδ' r y
      show evIso.toHom.f (grTensorPure r (grTensorPure a (L'.act hδ' y))) = _
      have h1 := grTensor_act_pure_right (M := L) (N := L') hδ' a y (zInvPAdd_assoc α γy δ').symm
      have h2 := grTensor_act_pure_right (M := I) (N := grTensor L L') hδ' r (grTensorPure a y)
        (zInvPAdd_assoc αr (zInvPAdd α γy) δ').symm
      have h3 : grTensorPure r (grTensorPure a (L'.act hδ' y)) =
          (by rw [zInvPAdd_assoc, zInvPAdd_assoc] :
              zInvPAdd (zInvPAdd αr (zInvPAdd α γy)) δ' = zInvPAdd αr (zInvPAdd α (zInvPAdd γy δ'))) ▸
            (grTensor I (grTensor L L')).act hδ' (grTensorPure r (grTensorPure a y)) := by
        have h4 : grTensorPure a (L'.act hδ' y) =
            (zInvPAdd_assoc α γy δ') ▸ (grTensor L L').act hδ' (grTensorPure a y) := by
          rw [← h1, grMod_cast_merge]
        rw [h4, ← grTensorPure_cast_right, ← h2, grMod_cast_merge]
      rw [h3, grMod_hom_cast, evIso.toHom.map_act]
    let innerMap : ∀ {αr : ZInvP p}, I.V αr →
        GrModHom (grTensor L L') (shiftGrMod L (zInvPAdd αr α)) := fun {αr} r =>
      grTensorLift
        (fun {βx γy} (x : L.V βx) (y : L'.V γy) =>
          (hdeg_in αr βx γy ▸ actI (evalPair r a y) x : L.V _))
        (fun {βx γy} x₁ x₂ y => by dsimp only [shiftGrMod]; rw [hactI_add_right, grMod_cast_add])
        (fun {βx γy} x y₁ y₂ => by
          dsimp only [shiftGrMod]
          have hev : evalPair r a (L'.add y₁ y₂) = I.add (evalPair r a y₁) (evalPair r a y₂) := by
            show evIso.toHom.f (grTensorPure r (grTensorPure a (L'.add y₁ y₂))) = _
            have h1 : grTensorPure a (L'.add y₁ y₂) = (grTensor L L').add (grTensorPure a y₁) (grTensorPure a y₂) :=
              Quot.sound (.pure_add_right a y₁ y₂)
            have h2 : grTensorPure r ((grTensor L L').add (grTensorPure a y₁) (grTensorPure a y₂)) =
                      (grTensor I (grTensor L L')).add (grTensorPure r (grTensorPure a y₁)) (grTensorPure r (grTensorPure a y₂)) :=
              Quot.sound (.pure_add_right r _ _)
            rw [h1, h2, evIso.toHom.map_add]
          rw [hev, hactI_add_left, grMod_cast_add])
        (fun {βx γy} c x y => by dsimp only [shiftGrMod]; rw [hactI_smul_right, grMod_cast_smul])
        (fun {βx γy} c x y => by
          dsimp only [shiftGrMod]
          have hev : evalPair r a (L'.smul c y) = I.smul c (evalPair r a y) := by
            show evIso.toHom.f (grTensorPure r (grTensorPure a (L'.smul c y))) = _
            have h1 : grTensorPure a (L'.smul c y) = (grTensor L L').smul c (grTensorPure a y) :=
              Quot.sound (.pure_smul_right c a y)
            have h2 : grTensorPure r ((grTensor L L').smul c (grTensorPure a y)) =
                      (grTensor I (grTensor L L')).smul c (grTensorPure r (grTensorPure a y)) :=
              Quot.sound (.pure_smul_right c r _)
            rw [h1, h2, evIso.toHom.map_smul]
          rw [hev, hactI_smul_left, grMod_cast_smul])
        (fun {βx γy δ'} hδ' x y => by
          have hstepR := hactI_act_left hδ' (evalPair r a y) x (zInvPAdd_assoc βx _ δ')
          have hcast_actI : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁),
              congrArg (zInvPAdd βx) e ▸ actI w x = actI (e ▸ w) x := by
            intro _ _ e _; cases e; rfl
          dsimp only [shiftGrMod]
          rw [grMod_cast_add_right L (zInvPAdd αr α)]
          rw [heval_act_r hδ' r y, ← hcast_actI, ← hstepR, grMod_act_cast,
              grMod_cast_merge, grMod_cast_merge, grMod_cast_merge, grMod_cast_merge])
        (fun {βx γy δ'} hδ' x y heq => by
          have hstepL := hactI_act_right hδ' (evalPair r a y) x
            (by rw [zInvPAdd_assoc, zInvPAdd_comm _ δ', ← zInvPAdd_assoc])
          have hstepR := hactI_act_left hδ' (evalPair r a y) x (zInvPAdd_assoc βx _ δ')
          have hcast_actI : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁),
              congrArg (zInvPAdd βx) e ▸ actI w x = actI (e ▸ w) x := by
            intro _ _ e _; cases e; rfl
          dsimp only [shiftGrMod]
          rw [grMod_cast_add_right L (zInvPAdd αr α)]
          rw [heval_act_r hδ' r y, ← hcast_actI, ← hstepR, ← hstepL,
              grMod_cast_merge, grMod_cast_merge, grMod_cast_merge, grMod_cast_merge])
    let outerMap : GrModHom (grTensor I (grTensor L L')) (shiftGrMod L α) :=
      grTensorLift
        (fun {αr η} (r : I.V αr) (z : (grTensor L L').V η) =>
          (hdeg_out αr η ▸ ((innerMap r).f z : L.V _) : L.V _))
        (fun {αr η} r₁ r₂ z => by
          have hinner_add : (innerMap (I.add r₁ r₂)).f z =
              L.add ((innerMap r₁).f z) ((innerMap r₂).f z) := by
            refine grTensor_elim (P := fun {η} z => (innerMap (I.add r₁ r₂)).f z = L.add ((innerMap r₁).f z) ((innerMap r₂).f z))
              (by
                intro γ
                rw [grMod_hom_zero (innerMap (I.add r₁ r₂)), grMod_hom_zero (innerMap r₁), grMod_hom_zero (innerMap r₂)]
                exact (L.zero_add L.zero).symm)
              (fun u v ihu ihv => by
                rw [(innerMap (I.add r₁ r₂)).map_add, (innerMap r₁).map_add, (innerMap r₂).map_add]
                dsimp only [shiftGrMod]
                rw [ihu, ihv]
                exact grMod_add_add_comm L _ _ _ _)
              (fun u ihu => by
                rw [grMod_hom_neg (innerMap (I.add r₁ r₂)), grMod_hom_neg (innerMap r₁), grMod_hom_neg (innerMap r₂)]
                dsimp only [shiftGrMod]
                rw [ihu]
                exact grMod_neg_add_distrib L _ _)
              (fun c u ihu => by
                rw [(innerMap (I.add r₁ r₂)).map_smul, (innerMap r₁).map_smul, (innerMap r₂).map_smul]
                dsimp only [shiftGrMod]
                rw [ihu]
                exact L.smul_add c _ _)
              (fun {βx γy} x y => by
                change (hdeg_in αr βx γy ▸ actI (evalPair (I.add r₁ r₂) a y) x : L.V _) =
                       L.add (hdeg_in αr βx γy ▸ actI (evalPair r₁ a y) x : L.V _)
                             (hdeg_in αr βx γy ▸ actI (evalPair r₂ a y) x : L.V _)
                have hev : evalPair (I.add r₁ r₂) a y = I.add (evalPair r₁ a y) (evalPair r₂ a y) := by
                  show evIso.toHom.f (grTensorPure (I.add r₁ r₂) (grTensorPure a y)) = _
                  have hq : grTensorPure (I.add r₁ r₂) (grTensorPure a y) =
                            (grTensor I (grTensor L L')).add (grTensorPure r₁ (grTensorPure a y)) (grTensorPure r₂ (grTensorPure a y)) :=
                    Quot.sound (.pure_add_left r₁ r₂ _)
                  rw [hq, evIso.toHom.map_add]
                rw [hev, hactI_add_left, grMod_cast_add]) z
          dsimp only [shiftGrMod]; rw [hinner_add]; exact grMod_cast_add L _ _ _)
        (fun {αr η} r z₁ z₂ => by dsimp only [shiftGrMod]; rw [(innerMap r).map_add]; exact grMod_cast_add L _ _ _)
        (fun {αr η} c r z => by
          have hinner_smul : (innerMap (I.smul c r)).f z = L.smul c ((innerMap r).f z) := by
            refine grTensor_elim (P := fun {η} z => (innerMap (I.smul c r)).f z = L.smul c ((innerMap r).f z))
              (by
                intro γ
                rw [grMod_hom_zero (innerMap (I.smul c r)), grMod_hom_zero (innerMap r)]
                exact (grMod_smul_zero L c).symm)
              (fun u v ihu ihv => by
                rw [(innerMap (I.smul c r)).map_add, (innerMap r).map_add]
                dsimp only [shiftGrMod]
                rw [ihu, ihv, L.smul_add])
              (fun u ihu => by
                rw [grMod_hom_neg (innerMap (I.smul c r)), grMod_hom_neg (innerMap r)]
                dsimp only [shiftGrMod]
                rw [ihu, ← grMod_neg_one_smul L (L.smul c ((innerMap r).f u)),
                    ← grMod_neg_one_smul L ((innerMap r).f u),
                    ← L.smul_smul (-1 : k) c ((innerMap r).f u : L.V _),
                    ← L.smul_smul c (-1 : k) ((innerMap r).f u : L.V _),
                    mul_comm (-1 : k) c])
              (fun c' u ihu => by
                rw [(innerMap (I.smul c r)).map_smul, (innerMap r).map_smul]
                dsimp only [shiftGrMod]
                rw [ihu, ← L.smul_smul c' c ((innerMap r).f u : L.V _),
                    ← L.smul_smul c c' ((innerMap r).f u : L.V _), mul_comm c' c])
              (fun {βx γy} x y => by
                change (hdeg_in αr βx γy ▸ actI (evalPair (I.smul c r) a y) x : L.V _) =
                       L.smul c (hdeg_in αr βx γy ▸ actI (evalPair r a y) x : L.V _)
                have hev : evalPair (I.smul c r) a y = I.smul c (evalPair r a y) := by
                  show evIso.toHom.f (grTensorPure (I.smul c r) (grTensorPure a y)) = _
                  have hq : grTensorPure (I.smul c r) (grTensorPure a y) =
                            (grTensor I (grTensor L L')).smul c (grTensorPure r (grTensorPure a y)) :=
                    Quot.sound (.pure_smul_left c r _)
                  rw [hq, evIso.toHom.map_smul]
                rw [hev, hactI_smul_left, grMod_cast_smul]) z
          dsimp only [shiftGrMod]; rw [hinner_smul]; exact grMod_cast_smul L _ c _)
        (fun {αr η} c r z => by dsimp only [shiftGrMod]; rw [(innerMap r).map_smul]; exact grMod_cast_smul L _ c _)
        (fun {αr η δ'} hδ' r z => by
          rw [(innerMap r).map_act]
          dsimp only [shiftGrMod]
          rw [grMod_cast_add_right L α, grMod_act_cast, grMod_cast_merge, grMod_cast_merge, grMod_cast_merge])
        (fun {αr η δ'} hδ' r z heq => by
          have hdeg_act : ∀ (η' : ZInvP p),
              zInvPAdd η' (zInvPAdd (zInvPAdd αr δ') α) = zInvPAdd (zInvPAdd η' δ') (zInvPAdd αr α) := by
            intro η'
            calc zInvPAdd η' (zInvPAdd (zInvPAdd αr δ') α)
                = zInvPAdd η' (zInvPAdd (zInvPAdd δ' αr) α) := by rw [zInvPAdd_comm αr δ']
              _ = zInvPAdd η' (zInvPAdd δ' (zInvPAdd αr α)) := by rw [zInvPAdd_assoc]
              _ = zInvPAdd (zInvPAdd η' δ') (zInvPAdd αr α) := by rw [← zInvPAdd_assoc]
          have hinner_act : ∀ {η'} (w : (grTensor L L').V η'),
              (hdeg_act η' ▸ ((innerMap (I.act hδ' r)).f w : L.V _) : L.V _) =
              ((innerMap r).f ((grTensor L L').act hδ' w) : L.V _) := by
            intro η' w
            refine grTensor_elim (P := fun {η'} w =>
                (hdeg_act η' ▸ ((innerMap (I.act hδ' r)).f w : L.V _) : L.V _) =
                ((innerMap r).f ((grTensor L L').act hδ' w) : L.V _))
              (by
                intro γ
                rw [grMod_hom_zero (innerMap (I.act hδ' r)), grMod_act_zero_el, grMod_hom_zero (innerMap r)]
                exact grMod_cast_zero L (hdeg_act γ))
              (fun u v ihu ihv => by
                rw [(innerMap (I.act hδ' r)).map_add, (grTensor L L').act_add, (innerMap r).map_add]
                dsimp only [shiftGrMod]
                rw [grMod_cast_add, ihu, ihv])
              (fun u ihu => by
                rw [grMod_hom_neg (innerMap (I.act hδ' r)), grMod_act_neg, grMod_hom_neg (innerMap r)]
                dsimp only [shiftGrMod]
                rw [grMod_cast_neg, ihu])
              (fun c u ihu => by
                rw [(innerMap (I.act hδ' r)).map_smul, (grTensor L L').act_smul, (innerMap r).map_smul]
                dsimp only [shiftGrMod]
                rw [grMod_cast_smul, ihu])
              (fun {βx γy} x y => by
                rw [(innerMap r).map_act]
                have hdeg_ev : zInvPAdd (zInvPAdd αr (zInvPAdd α γy)) δ' =
                    zInvPAdd (zInvPAdd αr δ') (zInvPAdd α γy) := by
                  rw [zInvPAdd_assoc, zInvPAdd_comm (zInvPAdd α γy) δ', ← zInvPAdd_assoc]
                have hev : evalPair (I.act hδ' r) a y = hdeg_ev ▸ I.act hδ' (evalPair r a y) := by
                  show evIso.toHom.f (grTensorPure (I.act hδ' r) (grTensorPure a y)) = _
                  have h1 := grTensor_act_pure_left (M := I) (N := grTensor L L') hδ' r (grTensorPure a y) hdeg_ev.symm
                  have h2 : grTensorPure (I.act hδ' r) (grTensorPure a y) =
                      hdeg_ev ▸ (grTensor I (grTensor L L')).act hδ' (grTensorPure r (grTensorPure a y)) := by
                    rw [← h1, grMod_cast_merge]
                  rw [h2, grMod_hom_cast, evIso.toHom.map_act]
                have hcast_actI : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (v : I.V g₁),
                    congrArg (zInvPAdd βx) e ▸ actI v x = actI (e ▸ v) x := by
                  intro _ _ e _; cases e; rfl
                have hstep := hactI_act_left hδ' (evalPair r a y) x (zInvPAdd_assoc βx _ δ')
                have hpure : ∀ {αr'} (r' : I.V αr'), ((innerMap r').f (grTensorPure x y) : L.V _) =
                    (hdeg_in αr' βx γy ▸ actI (evalPair r' a y) x : L.V _) := fun _ => rfl
                dsimp only [shiftGrMod]
                rw [hpure, hpure, hev, ← hcast_actI, ← hstep, grMod_act_cast, grMod_cast_merge, grMod_cast_merge,
                    grMod_cast_merge, grMod_cast_merge]) w
          dsimp only [shiftGrMod]
          rw [grMod_cast_add_right L α, ← hinner_act z, grMod_cast_merge]
          exact (grMod_cast_merge L _ _ ((innerMap (I.act hδ' r)).f z : L.V _)).symm)
    have hzeroI : evalPair d u b = I.zero := Subtype.ext hu0
    have hinv_eq : evIso.invHom.f (evalPair d u b) = grTensorPure d (grTensorPure u b) :=
      evIso.left_inv (grTensorPure d (grTensorPure u b))
    have houter0 : outerMap.f (grTensorPure d (grTensorPure u b)) = (shiftGrMod L α).zero := by
      rw [← hinv_eq, hzeroI, grMod_hom_zero, grMod_hom_zero]
    have hdeg_tot : zInvPAdd γ (zInvPAdd δ (zInvPAdd α β)) = zInvPAdd (zInvPAdd δ (zInvPAdd γ β)) α :=
      (hdeg_in δ γ β).trans (hdeg_out δ (zInvPAdd γ β))
    have houter_val : (outerMap.f (grTensorPure d (grTensorPure u b)) : L.V _) =
        (hdeg_tot ▸ actI (evalPair d a b) u : L.V _) := by
      change (hdeg_out δ (zInvPAdd γ β) ▸ (hdeg_in δ γ β ▸ actI (evalPair d a b) u) : L.V _) = _
      rw [grMod_cast_merge]
    have houter0' : (outerMap.f (grTensorPure d (grTensorPure u b)) : L.V _) = L.zero := houter0
    rw [houter_val] at houter0'
    have hcast0 := congrArg (fun v : L.V _ => hdeg_tot.symm ▸ v) houter0'
    rw [grMod_cast_merge, grMod_cast_zero] at hcast0
    exact hcast0
  have hexists_triple : ∀ {ε : ZInvP p} (hε : zInvPLt hp zInvPZero ε),
      ∃ (δ α β : ZInvP p) (hdeg : zInvPAdd δ (zInvPAdd α β) = ε)
        (d : I.V δ) (a : L.V α) (b : L'.V β), (evalPair d a b).1 ≠ 0 := by
    intro ε hε
    let target : I.V ε := cutEl (cutZero hp) (1 : k) hε
    let z := evIso.invHom.f target
    have hz : (evIso.toHom.f z).1 ≠ 0 := by
      rw [evIso.right_inv]
      exact field_one_ne_zero
    have hstep1 : ∀ {γ} (u : (grTensor I (grTensor L L')).V γ), (evIso.toHom.f u).1 ≠ 0 →
        ∃ (δ η : ZInvP p) (heq : zInvPAdd δ η = γ) (d : I.V δ) (w : (grTensor L L').V η),
          (evIso.toHom.f (grTensorPure d w)).1 ≠ 0 := by
      intro γ u
      refine grTensor_elim (P := fun {γ} u => (evIso.toHom.f u).1 ≠ 0 →
          ∃ (δ η : ZInvP p) (heq : zInvPAdd δ η = γ) (d : I.V δ) (w : (grTensor L L').V η),
            (evIso.toHom.f (grTensorPure d w)).1 ≠ 0)
        (fun h => False.elim (h (by rw [grMod_hom_zero]; rfl)))
        (fun u₁ u₂ ih₁ ih₂ h => by
          rw [evIso.toHom.map_add] at h
          by_cases h1 : (evIso.toHom.f u₁).1 = 0
          · apply ih₂
            intro h2; apply h
            show (evIso.toHom.f u₁).1 + (evIso.toHom.f u₂).1 = 0
            rw [h1, h2, add_zero]
          · exact ih₁ h1)
        (fun u₁ ih₁ h => by
          rw [grMod_hom_neg] at h
          apply ih₁
          intro h1; apply h
          show -(evIso.toHom.f u₁).1 = 0
          rw [h1, neg_zero])
        (fun c u₁ ih₁ h => by
          rw [evIso.toHom.map_smul] at h
          apply ih₁
          intro h1; apply h
          show c * (evIso.toHom.f u₁).1 = 0
          rw [h1, mul_zero])
        (fun {δ η} d w h => ⟨δ, η, rfl, d, w, h⟩) u
    rcases hstep1 z hz with ⟨δ, η, hδη, d, w, hdw⟩
    have hstep2 : ∀ {η'} (w' : (grTensor L L').V η'), (evIso.toHom.f (grTensorPure d w')).1 ≠ 0 →
        ∃ (α β : ZInvP p) (heq : zInvPAdd α β = η') (a : L.V α) (b : L'.V β),
          (evalPair d a b).1 ≠ 0 := by
      intro η' w'
      refine grTensor_elim (P := fun {η'} w' => (evIso.toHom.f (grTensorPure d w')).1 ≠ 0 →
          ∃ (α β : ZInvP p) (heq : zInvPAdd α β = η') (a : L.V α) (b : L'.V β),
            (evalPair d a b).1 ≠ 0)
        (fun h => False.elim (h (by rw [grTensor_pure_zero_right, grMod_hom_zero]; rfl)))
        (fun w₁ w₂ ih₁ ih₂ h => by
          have hq : grTensorPure d ((grTensor L L').add w₁ w₂) =
                    (grTensor I (grTensor L L')).add (grTensorPure d w₁) (grTensorPure d w₂) :=
            Quot.sound (.pure_add_right d w₁ w₂)
          rw [hq, evIso.toHom.map_add] at h
          by_cases h1 : (evIso.toHom.f (grTensorPure d w₁)).1 = 0
          · apply ih₂
            intro h2; apply h
            show (evIso.toHom.f (grTensorPure d w₁)).1 + (evIso.toHom.f (grTensorPure d w₂)).1 = 0
            rw [h1, h2, add_zero]
          · exact ih₁ h1)
        (fun w₁ ih₁ h => by
          rw [grTensor_pure_neg_right, grMod_hom_neg] at h
          apply ih₁
          intro h1; apply h
          show -(evIso.toHom.f (grTensorPure d w₁)).1 = 0
          rw [h1, neg_zero])
        (fun c w₁ ih₁ h => by
          have hq : grTensorPure d ((grTensor L L').smul c w₁) =
                    (grTensor I (grTensor L L')).smul c (grTensorPure d w₁) :=
            Quot.sound (.pure_smul_right c d w₁)
          rw [hq, evIso.toHom.map_smul] at h
          apply ih₁
          intro h1; apply h
          show c * (evIso.toHom.f (grTensorPure d w₁)).1 = 0
          rw [h1, mul_zero])
        (fun {α β} a b h => ⟨α, β, rfl, a, b, h⟩) w'
    rcases hstep2 w hdw with ⟨α, β, hαβ, a, b, hab⟩
    exact ⟨δ, α, β, by rw [hαβ, hδη], d, a, b, hab⟩
  have hL_torsion_free : ∀ {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) (u : L.V γ),
      L.act hδ u = L.zero → ∀ {ε : ZInvP p} (hε : zInvPLt hp zInvPZero ε), L.act hε.1 u = L.zero := by
    intro γ δ hδ u hu0 ε hε
    rcases hexists_triple hε with ⟨δ₁, α₁, β₁, hdeg, d₁, a₁, b₁, hne⟩
    have hev0 : (evalPair d₁ u b₁).1 = 0 := by
      have h1 : (I.act hδ (evalPair d₁ u b₁)).1 = (evalPair d₁ u b₁).1 := rfl
      rw [← h1]
      have hdeg2 : zInvPAdd (zInvPAdd γ δ) β₁ = zInvPAdd (zInvPAdd γ β₁) δ := by
        rw [zInvPAdd_assoc, zInvPAdd_comm δ β₁, ← zInvPAdd_assoc]
      have h2 : (grTensor L L').act hδ (grTensorPure u b₁) =
                hdeg2 ▸ grTensorPure (L.act hδ u) b₁ :=
        (grTensor_act_pure_left hδ u b₁ hdeg2).symm
      rw [hu0, grTensor_pure_zero_left, grMod_cast_zero] at h2
      have h3 : (grTensor I (grTensor L L')).act hδ (grTensorPure d₁ (grTensorPure u b₁)) =
                (grTensor I (grTensor L L')).zero := by
        have h4 := grTensor_act_pure_right hδ d₁ (grTensorPure u b₁) (zInvPAdd_assoc δ₁ (zInvPAdd γ β₁) δ).symm
        rw [← h4, h2, grTensor_pure_zero_right, grMod_cast_zero]
      have h5 : I.act hδ (evalPair d₁ u b₁) = I.zero := by
        show I.act hδ (evIso.toHom.f (grTensorPure d₁ (grTensorPure u b₁))) = I.zero
        rw [← evIso.toHom.map_act, h3, grMod_hom_zero]
      exact congrArg (fun v => v.1) h5
    have hkill := htrace_kill d₁ a₁ b₁ u hev0
    simp only [actI, hne, ↓reduceDIte] at hkill
    have hkill' : L.act ((evalPair d₁ a₁ b₁).2 hne).1 u = L.zero := by
      have h1 := congrArg (L.smul (evalPair d₁ a₁ b₁).1⁻¹) hkill
      rw [grMod_smul_zero, ← L.smul_smul, field_inv_mul_cancel hne, L.one_smul] at h1
      exact h1
    have h2 := grMod_act_eq_deg L ((evalPair d₁ a₁ b₁).2 hne).1 hε.1 hdeg u
    rw [hkill', grMod_cast_zero] at h2
    exact h2.symm
  rcases hexists_triple (zInvP_one_pos hp) with ⟨δ₀, α₀, β₀, hdeg₀, d₀, x₀, y₀, hc₀⟩
  let Pmem : ZInvP p → Prop := fun γ =>
    ∃ a, zInvPLt hp a γ ∧ ∃ x : L.V a, (evalPair d₀ x y₀).1 ≠ 0
  have hP_ne : ∃ a, Pmem a :=
    ⟨zInvPAdd α₀ (zInvPMk 1 0), α₀, zInvPLt_add_right hp (zInvP_one_pos hp), x₀, hc₀⟩
  have hP_pr : ∃ b, ¬ Pmem b := by
    refine ⟨zInvPNeg (zInvPAdd δ₀ β₀), ?_⟩
    rintro ⟨a, ha, x, hx⟩
    have hpos : zInvPLt hp zInvPZero (zInvPAdd δ₀ (zInvPAdd a β₀)) := (evalPair d₀ x y₀).2 hx
    have hlt : zInvPLt hp (zInvPAdd δ₀ (zInvPAdd a β₀)) zInvPZero := by
      have h1 : zInvPAdd δ₀ (zInvPAdd (zInvPNeg (zInvPAdd δ₀ β₀)) β₀) = zInvPZero := by
        rw [zInvPAdd_comm (zInvPNeg _), ← zInvPAdd_assoc, zInvPAdd_neg]
      rw [← h1]
      have h2 := zInvPAdd_lt_add_right hp β₀ ha
      rw [zInvPAdd_comm δ₀, zInvPAdd_comm δ₀]
      exact zInvPAdd_lt_add_right hp δ₀ h2
    exact zInvPLt_irrefl hp (zInvPLt_trans hp hpos hlt)
  have hP_up : ∀ a b, Pmem a → zInvPLe hp a b → Pmem b := by
    rintro a b ⟨a', ha'a, x, hx⟩ hab
    exact ⟨a', zInvPLt_of_lt_of_le hp ha'a hab, x, hx⟩
  have hP_open : ∀ a, Pmem a → ∃ a', Pmem a' ∧ zInvPLt hp a' a := by
    rintro a ⟨a', ha'a, x, hx⟩
    rcases zInvP_split_pos hp (zInvP_sub_pos hp ha'a) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
    refine ⟨zInvPAdd a' ε₁, ⟨a', zInvPLt_add_right hp hε₁, x, hx⟩, ?_⟩
    have h1 : zInvPAdd (zInvPAdd a' ε₁) ε₂ = a := by
      rw [zInvPAdd_assoc, hsum, zInvPAdd_comm a, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    rw [← h1]
    exact zInvPLt_add_right hp hε₂
  let U : Cut hp :=
    { mem := Pmem
      nonempty := hP_ne
      proper := hP_pr
      upward := hP_up
      open_cut := hP_open
      located := located_of_upward hp Pmem hP_ne hP_pr hP_up }
  have heval_act : ∀ {γ δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) (x : L.V γ),
      (evalPair d₀ (L.act hδ x) y₀).1 = (evalPair d₀ x y₀).1 := by
    intro γ δ hδ x
    have hdeg1 : zInvPAdd (zInvPAdd γ δ) β₀ = zInvPAdd (zInvPAdd γ β₀) δ := by
      rw [zInvPAdd_assoc, zInvPAdd_comm δ β₀, ← zInvPAdd_assoc]
    have h1 := grTensor_act_pure_left (M := L) (N := L') hδ x y₀ hdeg1
    have h2 := grTensor_act_pure_right (M := I) (N := grTensor L L') hδ d₀ (grTensorPure x y₀)
      (zInvPAdd_assoc δ₀ (zInvPAdd γ β₀) δ).symm
    have hdeg3 : zInvPAdd (zInvPAdd δ₀ (zInvPAdd γ β₀)) δ = zInvPAdd δ₀ (zInvPAdd (zInvPAdd γ δ) β₀) := by
      rw [zInvPAdd_assoc δ₀, zInvPAdd_assoc γ, zInvPAdd_comm β₀ δ, ← zInvPAdd_assoc γ]
    have h3 : grTensorPure d₀ (grTensorPure (L.act hδ x) y₀) =
        hdeg3 ▸ (grTensor I (grTensor L L')).act hδ (grTensorPure d₀ (grTensorPure x y₀)) := by
      have h4 : grTensorPure (L.act hδ x) y₀ = hdeg1.symm ▸ (grTensor L L').act hδ (grTensorPure x y₀) := by
        rw [← h1, grMod_cast_merge]
      rw [h4, ← grTensorPure_cast_right, ← h2, grMod_cast_merge]
    have h4 : evalPair d₀ (L.act hδ x) y₀ = hdeg3 ▸ I.act hδ (evalPair d₀ x y₀) := by
      show evIso.toHom.f (grTensorPure d₀ (grTensorPure (L.act hδ x) y₀)) = _
      rw [h3, grMod_hom_cast, evIso.toHom.map_act]
    rw [h4]
    have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : I.V g₁), (e ▸ w : I.V g₂).1 = w.1 := by
      intro _ _ e _; cases e; rfl
    rw [hcast]; rfl
  have heval_add : ∀ {γ : ZInvP p} (x₁ x₂ : L.V γ),
      (evalPair d₀ (L.add x₁ x₂) y₀).1 = (evalPair d₀ x₁ y₀).1 + (evalPair d₀ x₂ y₀).1 := by
    intro γ x₁ x₂
    have h1 : grTensorPure (L.add x₁ x₂) y₀ = (grTensor L L').add (grTensorPure x₁ y₀) (grTensorPure x₂ y₀) :=
      Quot.sound (.pure_add_left x₁ x₂ y₀)
    have h2 : grTensorPure d₀ ((grTensor L L').add (grTensorPure x₁ y₀) (grTensorPure x₂ y₀)) =
              (grTensor I (grTensor L L')).add (grTensorPure d₀ (grTensorPure x₁ y₀)) (grTensorPure d₀ (grTensorPure x₂ y₀)) :=
      Quot.sound (.pure_add_right d₀ _ _)
    show (evIso.toHom.f (grTensorPure d₀ (grTensorPure (L.add x₁ x₂) y₀))).1 = _
    rw [h1, h2, evIso.toHom.map_add]; rfl
  have heval_smul : ∀ {γ : ZInvP p} (c : k) (x : L.V γ),
      (evalPair d₀ (L.smul c x) y₀).1 = c * (evalPair d₀ x y₀).1 := by
    intro γ c x
    have h1 : grTensorPure (L.smul c x) y₀ = (grTensor L L').smul c (grTensorPure x y₀) :=
      Quot.sound (.pure_smul_left c x y₀)
    have h2 : grTensorPure d₀ ((grTensor L L').smul c (grTensorPure x y₀)) =
              (grTensor I (grTensor L L')).smul c (grTensorPure d₀ (grTensorPure x y₀)) :=
      Quot.sound (.pure_smul_right c d₀ _)
    show (evIso.toHom.f (grTensorPure d₀ (grTensorPure (L.smul c x) y₀))).1 = _
    rw [h1, h2, evIso.toHom.map_smul]; rfl
  have heval_zero : ∀ {γ : ZInvP p}, (evalPair d₀ (L.zero (γ := γ)) y₀).1 = 0 := by
    intro γ
    show (evIso.toHom.f (grTensorPure d₀ (grTensorPure L.zero y₀))).1 = 0
    rw [grTensor_pure_zero_left, grTensor_pure_zero_right, grMod_hom_zero]; rfl
  have heval_neg : ∀ {γ : ZInvP p} (x : L.V γ),
      (evalPair d₀ (L.neg x) y₀).1 = -(evalPair d₀ x y₀).1 := by
    intro γ x
    rw [← grMod_neg_one_smul L x, heval_smul, neg_one_mul]
  let Qopen : GrMod k hp :=
    { V := fun γ => { x : L.V γ // (evalPair d₀ x y₀).1 ≠ 0 → U.mem γ }
      zero := ⟨L.zero, fun h => False.elim (h heval_zero)⟩
      add := fun x y => ⟨L.add x.1 y.1, fun hne => by
        rw [heval_add] at hne
        by_cases hx : (evalPair d₀ x.1 y₀).1 = 0
        · apply y.2; intro hy; apply hne; rw [hx, hy, add_zero]
        · exact x.2 hx⟩
      neg := fun x => ⟨L.neg x.1, fun hne => by
        rw [heval_neg] at hne
        exact x.2 (fun hx => hne (by rw [hx, neg_zero]))⟩
      smul := fun c x => ⟨L.smul c x.1, fun hne => by
        rw [heval_smul] at hne
        exact x.2 (fun hx => hne (by rw [hx, mul_zero]))⟩
      add_assoc := fun x y z => Subtype.ext (L.add_assoc x.1 y.1 z.1)
      add_comm := fun x y => Subtype.ext (L.add_comm x.1 y.1)
      zero_add := fun x => Subtype.ext (L.zero_add x.1)
      add_neg_cancel := fun x => Subtype.ext (L.add_neg_cancel x.1)
      smul_add := fun c x y => Subtype.ext (L.smul_add c x.1 y.1)
      add_smul := fun a b x => Subtype.ext (L.add_smul a b x.1)
      smul_smul := fun a b x => Subtype.ext (L.smul_smul a b x.1)
      one_smul := fun x => Subtype.ext (L.one_smul x.1)
      act := fun hδ x => ⟨L.act hδ x.1, fun hne => by
        rw [heval_act] at hne
        exact U.upward _ _ (x.2 hne) (zInvPLe_add_right hp hδ)⟩
      act_add := fun hδ x y => Subtype.ext (L.act_add hδ x.1 y.1)
      act_smul := fun hδ c x => Subtype.ext (L.act_smul hδ c x.1)
      act_zero := fun h0 x heq => by
        apply Subtype.ext
        have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
            (w : { v : L.V g₁ // (evalPair d₀ v y₀).1 ≠ 0 → U.mem g₁ }),
            (e ▸ w : { v : L.V g₂ // (evalPair d₀ v y₀).1 ≠ 0 → U.mem g₂ }).1 = e ▸ w.1 := by
          intro _ _ e _; cases e; rfl
        rw [hcast]
        exact L.act_zero h0 x.1 heq
      act_comp := fun h₁ h₂ h₁₂ x heq => by
        apply Subtype.ext
        have hcast : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂)
            (w : { v : L.V g₁ // (evalPair d₀ v y₀).1 ≠ 0 → U.mem g₁ }),
            (e ▸ w : { v : L.V g₂ // (evalPair d₀ v y₀).1 ≠ 0 → U.mem g₂ }).1 = e ▸ w.1 := by
          intro _ _ e _; cases e; rfl
        rw [hcast]
        exact L.act_comp h₁ h₂ h₁₂ x.1 heq }
  let ι : GrModHom Qopen L :=
    { f := fun x => x.1
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_act := fun _ _ => rfl }
  have hι : IsAlmostIso ι := by
    refine ⟨fun {_} x hx {ε} hε => Subtype.ext (by show L.act hε.1 x.1 = L.zero; change x.1 = L.zero at hx; rw [hx, grMod_act_zero_el]),
            fun {γ} y {ε} hε => ?_⟩
    refine ⟨⟨L.act hε.1 y, fun hne => ?_⟩, rfl⟩
    rw [heval_act] at hne
    exact ⟨γ, zInvPLt_add_right hp hε, y, hne⟩
  let π₂ : GrModHom Qopen (cutGrMod k U) :=
    { f := fun x => ⟨(evalPair d₀ x.1 y₀).1, x.2⟩
      map_add := fun x y => Subtype.ext (heval_add x.1 y.1)
      map_smul := fun c x => Subtype.ext (heval_smul c x.1)
      map_act := fun hδ x => Subtype.ext (heval_act hδ x.1) }
  have hπ₂ : IsAlmostIso π₂ := by
    constructor
    · intro γ x hx ε hε
      have hx0 : (evalPair d₀ x.1 y₀).1 = 0 := congrArg (fun v => v.1) hx
      have hkill := htrace_kill d₀ x₀ y₀ x.1 hx0
      simp only [actI, hc₀, ↓reduceDIte] at hkill
      have hkill' : L.act ((evalPair d₀ x₀ y₀).2 hc₀).1 x.1 = L.zero := by
        have h1 := congrArg (L.smul (evalPair d₀ x₀ y₀).1⁻¹) hkill
        rw [grMod_smul_zero, ← L.smul_smul, field_inv_mul_cancel hc₀, L.one_smul] at h1
        exact h1
      exact Subtype.ext (hL_torsion_free ((evalPair d₀ x₀ y₀).2 hc₀).1 x.1 hkill' hε)
    · intro γ y ε hε
      by_cases hy : y.1 = 0
      · refine ⟨Qopen.zero, Subtype.ext ?_⟩
        show (evalPair d₀ L.zero y₀).1 = y.1
        rw [heval_zero, hy]
      · rcases y.2 hy with ⟨a, haγ, u, hu⟩
        have hlt : zInvPLt hp a (zInvPAdd γ ε) :=
          zInvPLt_trans hp haγ (zInvPLt_add_right hp hε)
        have hδ : zInvPLt hp zInvPZero (zInvPAdd (zInvPAdd γ ε) (zInvPNeg a)) :=
          zInvP_sub_pos hp hlt
        have heq_deg : zInvPAdd a (zInvPAdd (zInvPAdd γ ε) (zInvPNeg a)) = zInvPAdd γ ε := by
          rw [zInvPAdd_comm (zInvPAdd γ ε), ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
        let v : L.V (zInvPAdd γ ε) :=
          heq_deg ▸ L.smul (y.1 * (evalPair d₀ u y₀).1⁻¹) (L.act hδ.1 u)
        have hv_eval : (evalPair d₀ v y₀).1 = y.1 := by
          have hcast_ev : ∀ {g₁ g₂ : ZInvP p} (e : g₁ = g₂) (w : L.V g₁),
              (evalPair d₀ (e ▸ w) y₀).1 = (evalPair d₀ w y₀).1 := by
            intro _ _ e _; cases e; rfl
          rw [hcast_ev, heval_smul, heval_act, mul_assoc, field_inv_mul_cancel hu, mul_one]
        have hUγε : U.mem (zInvPAdd γ ε) := U.upward _ _ (y.2 hy) (zInvPLe_add_right hp hε.1)
        refine ⟨⟨v, fun _ => hUγε⟩, Subtype.ext ?_⟩
        exact hv_eval
  have hL_iso : GrAlmostIso L (cutGrMod k U) := ⟨Qopen, ι, π₂, hι, hπ₂⟩
  refine ⟨U, hL_iso, fun V hV => ?_⟩
  exact (cut_almostIso_iff k V U).mp (grAlmostIso_trans (grAlmostIso_symm hV) hL_iso)


/-! ### Section 4: Ungraded almost Picard group (`ℝ / ℤ[1/p] ↪ Pic(Mod^a(R, I))`) -/

private lemma zInvPRel_cancel_pow {p : Nat} (hp : 2 ≤ p) {a b : Int} {e : Nat}
    (h : a * (p : Int) ^ e = b * (p : Int) ^ e) : a = b := by
  have hpos : (0 : Int) < (p : Int) ^ e := Int.pow_pos (by omega)
  have hne : (p : Int) ^ e ≠ 0 := by omega
  exact Int.eq_of_mul_eq_mul_right hne h

private def zInvPEqBool {p : Nat} (hp : 2 ≤ p) : ZInvP p → ZInvP p → Bool :=
  Quot.lift
    (fun r₁ => Quot.lift
      (fun r₂ => decide (r₁.num * (p : Int) ^ r₂.exp = r₂.num * (p : Int) ^ r₁.exp))
      (fun a b hab => by
        have hiff : r₁.num * (p : Int) ^ a.exp = a.num * (p : Int) ^ r₁.exp ↔
                    r₁.num * (p : Int) ^ b.exp = b.num * (p : Int) ^ r₁.exp := by
          constructor <;> intro h
          · apply zInvPRel_cancel_pow hp (e := a.exp)
            calc r₁.num * (p : Int) ^ b.exp * (p : Int) ^ a.exp
                = r₁.num * (p : Int) ^ a.exp * (p : Int) ^ b.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ b.exp), ← Int.mul_assoc]
              _ = a.num * (p : Int) ^ r₁.exp * (p : Int) ^ b.exp := by rw [h]
              _ = a.num * (p : Int) ^ b.exp * (p : Int) ^ r₁.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ r₁.exp), ← Int.mul_assoc]
              _ = b.num * (p : Int) ^ a.exp * (p : Int) ^ r₁.exp := by rw [hab]
              _ = b.num * (p : Int) ^ r₁.exp * (p : Int) ^ a.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ a.exp), ← Int.mul_assoc]
          · apply zInvPRel_cancel_pow hp (e := b.exp)
            calc r₁.num * (p : Int) ^ a.exp * (p : Int) ^ b.exp
                = r₁.num * (p : Int) ^ b.exp * (p : Int) ^ a.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ a.exp), ← Int.mul_assoc]
              _ = b.num * (p : Int) ^ r₁.exp * (p : Int) ^ a.exp := by rw [h]
              _ = b.num * (p : Int) ^ a.exp * (p : Int) ^ r₁.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ r₁.exp), ← Int.mul_assoc]
              _ = a.num * (p : Int) ^ b.exp * (p : Int) ^ r₁.exp := by rw [hab]
              _ = a.num * (p : Int) ^ r₁.exp * (p : Int) ^ b.exp := by
                    rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ b.exp), ← Int.mul_assoc]
        exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; exact hiff)))
    (fun a b hab => funext fun q => Quot.inductionOn q fun r₂ => by
      have hiff : a.num * (p : Int) ^ r₂.exp = r₂.num * (p : Int) ^ a.exp ↔
                  b.num * (p : Int) ^ r₂.exp = r₂.num * (p : Int) ^ b.exp := by
        constructor <;> intro h
        · apply zInvPRel_cancel_pow hp (e := a.exp)
          calc b.num * (p : Int) ^ r₂.exp * (p : Int) ^ a.exp
              = b.num * (p : Int) ^ a.exp * (p : Int) ^ r₂.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ r₂.exp), ← Int.mul_assoc]
            _ = a.num * (p : Int) ^ b.exp * (p : Int) ^ r₂.exp := by rw [hab]
            _ = a.num * (p : Int) ^ r₂.exp * (p : Int) ^ b.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ b.exp), ← Int.mul_assoc]
            _ = r₂.num * (p : Int) ^ a.exp * (p : Int) ^ b.exp := by rw [h]
            _ = r₂.num * (p : Int) ^ b.exp * (p : Int) ^ a.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ a.exp), ← Int.mul_assoc]
        · apply zInvPRel_cancel_pow hp (e := b.exp)
          calc a.num * (p : Int) ^ r₂.exp * (p : Int) ^ b.exp
              = a.num * (p : Int) ^ b.exp * (p : Int) ^ r₂.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ r₂.exp), ← Int.mul_assoc]
            _ = b.num * (p : Int) ^ a.exp * (p : Int) ^ r₂.exp := by rw [hab]
            _ = b.num * (p : Int) ^ r₂.exp * (p : Int) ^ a.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ a.exp), ← Int.mul_assoc]
            _ = r₂.num * (p : Int) ^ b.exp * (p : Int) ^ a.exp := by rw [h]
            _ = r₂.num * (p : Int) ^ a.exp * (p : Int) ^ b.exp := by
                  rw [Int.mul_assoc, Int.mul_comm ((p : Int) ^ b.exp), ← Int.mul_assoc]
      exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_eq]; exact hiff))

private lemma zInvPEqBool_eq_true_iff {p : Nat} (hp : 2 ≤ p) (α β : ZInvP p) :
    zInvPEqBool hp α β = true ↔ α = β := by
  refine Quot.inductionOn α fun r₁ => Quot.inductionOn β fun r₂ => ?_
  constructor
  · intro h
    have heq : r₁.num * (p : Int) ^ r₂.exp = r₂.num * (p : Int) ^ r₁.exp := of_decide_eq_true h
    exact Quot.sound heq
  · intro h
    have hle1 : zInvPLe hp (Quot.mk (zInvPRel p) r₁) (Quot.mk (zInvPRel p) r₂) := h ▸ zInvPLe_refl hp _
    have hle2 : zInvPLe hp (Quot.mk (zInvPRel p) r₂) (Quot.mk (zInvPRel p) r₁) := h ▸ zInvPLe_refl hp _
    have heq : r₁.num * (p : Int) ^ r₂.exp = r₂.num * (p : Int) ^ r₁.exp := Int.le_antisymm hle1 hle2
    exact decide_eq_true heq

private lemma zInvPEqBool_refl {p : Nat} (hp : 2 ≤ p) (α : ZInvP p) :
    zInvPEqBool hp α α = true :=
  (zInvPEqBool_eq_true_iff hp α α).2 rfl

private def evalCutRaw {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) : GrSumRaw (cutGrMod k U) → ZInvP p → k
  | .zero => fun _ => 0
  | .add x y => fun α => evalCutRaw U x α + evalCutRaw U y α
  | .neg x => fun α => - evalCutRaw U x α
  | .smul c x => fun α => c * evalCutRaw U x α
  | .inj (γ := γ) x => fun α => if zInvPEqBool hp γ α then x.1 else 0

private lemma evalCutRaw_wd {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {u v : GrSumRaw (cutGrMod k U)} (h : GrSumRel (cutGrMod k U) u v) :
    evalCutRaw U u = evalCutRaw U v := by
  induction h with
  | add_assoc _ _ _ => funext α; exact add_assoc _ _ _
  | add_comm _ _ => funext α; exact add_comm _ _
  | zero_add _ => funext α; exact zero_add _
  | add_neg_cancel _ => funext α; exact add_neg_cancel _
  | smul_add c _ _ => funext α; exact mul_add c _ _
  | add_smul a b _ => funext α; exact add_mul a b _
  | smul_smul a b _ => funext α; exact mul_assoc a b _
  | one_smul _ => funext α; exact one_mul _
  | @inj_zero γ =>
      funext α
      show (if zInvPEqBool hp γ α then (0 : k) else 0) = 0
      cases zInvPEqBool hp γ α <;> rfl
  | @inj_add γ x y =>
      funext α
      show (if zInvPEqBool hp γ α then x.1 + y.1 else 0) =
           (if zInvPEqBool hp γ α then x.1 else 0) + (if zInvPEqBool hp γ α then y.1 else 0)
      cases zInvPEqBool hp γ α
      · exact (add_zero (0 : k)).symm
      · rfl
  | @inj_smul γ c x =>
      funext α
      show (if zInvPEqBool hp γ α then c * x.1 else 0) =
           c * (if zInvPEqBool hp γ α then x.1 else 0)
      cases zInvPEqBool hp γ α
      · exact (mul_zero c).symm
      · rfl
  | congr_add_left _ _ ih => funext α; show evalCutRaw U _ α + _ = evalCutRaw U _ α + _; rw [ih]
  | congr_add_right _ _ ih => funext α; show _ + evalCutRaw U _ α = _ + evalCutRaw U _ α; rw [ih]
  | congr_neg _ ih => funext α; show - evalCutRaw U _ α = - evalCutRaw U _ α; rw [ih]
  | congr_smul c _ ih => funext α; show c * evalCutRaw U _ α = c * evalCutRaw U _ α; rw [ih]

private def evalCut {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) : (forgetGr (cutGrMod k U)).V → ZInvP p → k :=
  Quot.lift (evalCutRaw U) (fun _ _ h => evalCutRaw_wd U h)

private lemma evalCut_zero {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (α : ZInvP p) :
    evalCut U (forgetGr (cutGrMod k U)).zero α = 0 := rfl

private lemma evalCut_add {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (x y : (forgetGr (cutGrMod k U)).V) (α : ZInvP p) :
    evalCut U ((forgetGr (cutGrMod k U)).add x y) α = evalCut U x α + evalCut U y α :=
  Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl

private lemma evalCut_neg {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (x : (forgetGr (cutGrMod k U)).V) (α : ZInvP p) :
    evalCut U ((forgetGr (cutGrMod k U)).neg x) α = - evalCut U x α :=
  Quot.inductionOn x fun _ => rfl

private lemma evalCut_smul {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (c : k) (x : (forgetGr (cutGrMod k U)).V) (α : ZInvP p) :
    evalCut U ((forgetGr (cutGrMod k U)).smul c x) α = c * evalCut U x α :=
  Quot.inductionOn x fun _ => rfl

private lemma evalCut_inj {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {γ : ZInvP p} (x : (cutGrMod k U).V γ) (α : ZInvP p) :
    evalCut U (Quot.mk (GrSumRel (cutGrMod k U)) (.inj x)) α =
      if zInvPEqBool hp γ α then x.1 else 0 := rfl

private lemma evalCutRaw_mem {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {rx : GrSumRaw (cutGrMod k U)} {α : ZInvP p}
    (h : evalCutRaw U rx α ≠ 0) : U.mem α := by
  induction rx with
  | zero => exact False.elim (h rfl)
  | add u v ihu ihv =>
      by_cases hu : evalCutRaw U u α = 0
      · apply ihv
        intro hv
        apply h
        show evalCutRaw U u α + evalCutRaw U v α = 0
        rw [hu, hv, add_zero]
      · exact ihu hu
  | neg u ihu =>
      apply ihu
      intro hu
      apply h
      show - evalCutRaw U u α = 0
      rw [hu, neg_zero]
  | smul c u ihu =>
      apply ihu
      intro hu
      apply h
      show c * evalCutRaw U u α = 0
      rw [hu, mul_zero]
  | @inj γ a =>
      cases hEq : zInvPEqBool hp γ α
      · exfalso; apply h; show (if zInvPEqBool hp γ α then a.1 else 0) = 0; rw [hEq]; rfl
      · have hγα : γ = α := (zInvPEqBool_eq_true_iff hp γ α).1 hEq
        have ha : a.1 ≠ 0 := by
          intro h0; apply h; show (if zInvPEqBool hp γ α then a.1 else 0) = 0; rw [hEq]; exact h0
        exact hγα ▸ a.2 ha

private lemma evalCut_mem {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {x : (forgetGr (cutGrMod k U)).V} {α : ZInvP p}
    (h : evalCut U x α ≠ 0) : U.mem α :=
  Quot.inductionOn x (fun _ hr => evalCutRaw_mem U hr) h

private lemma evalCut_act {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    (x : (forgetGr (cutGrMod k U)).V) (β : ZInvP p) :
    evalCut U ((forgetGr (cutGrMod k U)).act hδ x) β =
      evalCut U x (zInvPAdd β (zInvPNeg δ)) := by
  refine Quot.inductionOn x fun rx => ?_
  induction rx with
  | zero => rfl
  | add u v ihu ihv => exact congrArg₂ (· + ·) ihu ihv
  | neg u ihu => exact congrArg (- ·) ihu
  | smul c u ihu => exact congrArg (c * ·) ihu
  | @inj γ a =>
      show (if zInvPEqBool hp (zInvPAdd γ δ) β then a.1 else 0) =
           (if zInvPEqBool hp γ (zInvPAdd β (zInvPNeg δ)) then a.1 else 0)
      have hbool : zInvPEqBool hp (zInvPAdd γ δ) β =
                   zInvPEqBool hp γ (zInvPAdd β (zInvPNeg δ)) := by
        cases h1 : zInvPEqBool hp (zInvPAdd γ δ) β <;>
        cases h2 : zInvPEqBool hp γ (zInvPAdd β (zInvPNeg δ))
        · rfl
        · exfalso
          have heq : γ = zInvPAdd β (zInvPNeg δ) := (zInvPEqBool_eq_true_iff hp _ _).1 h2
          have heq' : zInvPAdd γ δ = β := by
            rw [heq, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg δ) δ, zInvPAdd_neg, zInvPAdd_zero]
          have h1' := (zInvPEqBool_eq_true_iff hp _ _).2 heq'
          rw [h1] at h1'; exact Bool.noConfusion h1'
        · exfalso
          have heq : zInvPAdd γ δ = β := (zInvPEqBool_eq_true_iff hp _ _).1 h1
          have heq' : γ = zInvPAdd β (zInvPNeg δ) := by
            rw [← heq, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
          have h2' := (zInvPEqBool_eq_true_iff hp _ _).2 heq'
          rw [h2] at h2'; exact Bool.noConfusion h2'
        · rfl
      rw [hbool]

private lemma evalCut_act_add {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ)
    (x : (forgetGr (cutGrMod k U)).V) (α : ZInvP p) :
    evalCut U ((forgetGr (cutGrMod k U)).act hδ x) (zInvPAdd α δ) = evalCut U x α := by
  rw [evalCut_act, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]

private def suppRaw {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) : GrSumRaw (cutGrMod k U) → List (ZInvP p)
  | .zero => []
  | .add x y => suppRaw U x ++ suppRaw U y
  | .neg x => suppRaw U x
  | .smul _ x => suppRaw U x
  | .inj (γ := γ) _ => [γ]

private lemma mem_suppRaw_of_ne_zero {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (r : GrSumRaw (cutGrMod k U)) {α : ZInvP p}
    (h : evalCutRaw U r α ≠ 0) : α ∈ suppRaw U r := by
  induction r with
  | zero => exact False.elim (h rfl)
  | add u v ihu ihv =>
      by_cases hu : evalCutRaw U u α = 0
      · have hv : evalCutRaw U v α ≠ 0 := fun hv => h (by show evalCutRaw U u α + evalCutRaw U v α = 0; rw [hu, hv, add_zero])
        exact List.mem_append.2 (Or.inr (ihv hv))
      · exact List.mem_append.2 (Or.inl (ihu hu))
  | neg u ihu =>
      exact ihu (fun hu => h (by show - evalCutRaw U u α = 0; rw [hu, neg_zero]))
  | smul c u ihu =>
      exact ihu (fun hu => h (by show c * evalCutRaw U u α = 0; rw [hu, mul_zero]))
  | @inj γ a =>
      cases hEq : zInvPEqBool hp γ α
      · exfalso; apply h; show (if zInvPEqBool hp γ α then a.1 else 0) = 0; rw [hEq]; rfl
      · have hγα : γ = α := (zInvPEqBool_eq_true_iff hp γ α).1 hEq
        rw [← hγα]; exact List.Mem.head []

private def listMemBool {p : Nat} (hp : 2 ≤ p) (x : ZInvP p) : List (ZInvP p) → Bool
  | [] => false
  | y :: ys => zInvPEqBool hp x y || listMemBool hp x ys

private lemma listMemBool_eq_true_iff {p : Nat} (hp : 2 ≤ p) (x : ZInvP p) (L : List (ZInvP p)) :
    listMemBool hp x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [listMemBool]
  | cons y ys ih =>
      simp only [listMemBool, Bool.or_eq_true, zInvPEqBool_eq_true_iff hp, ih, List.mem_cons]

private def listDedup {p : Nat} (hp : 2 ≤ p) : List (ZInvP p) → List (ZInvP p)
  | [] => []
  | x :: xs => if listMemBool hp x (listDedup hp xs) then listDedup hp xs else x :: listDedup hp xs

private def ListNoDup {p : Nat} : List (ZInvP p) → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNoDup xs

private lemma listDedup_mem_iff {p : Nat} (hp : 2 ≤ p) (L : List (ZInvP p)) (x : ZInvP p) :
    x ∈ listDedup hp L ↔ x ∈ L := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
      simp only [listDedup]
      by_cases hm : listMemBool hp y (listDedup hp ys) = true
      · rw [if_pos hm]
        constructor
        · intro hx; exact List.mem_cons_of_mem y (ih.1 hx)
        · intro hx
          cases hx with
          | head => exact (listMemBool_eq_true_iff hp x _).1 hm
          | tail _ hxs => exact ih.2 hxs
      · rw [if_neg hm]
        simp only [List.mem_cons, ih]

private lemma listDedup_nodup {p : Nat} (hp : 2 ≤ p) (L : List (ZInvP p)) :
    ListNoDup (listDedup hp L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
      simp only [listDedup]
      by_cases hm : listMemBool hp y (listDedup hp ys) = true
      · rw [if_pos hm]; exact ih
      · rw [if_neg hm]
        refine ⟨fun hy => hm ((listMemBool_eq_true_iff hp y _).2 hy), ih⟩

private def sumOverCut {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) : List (ZInvP p) → (forgetGr (cutGrMod k U)).V → (forgetGr (cutGrMod k U)).V
  | [], _ => (forgetGr (cutGrMod k U)).zero
  | α :: rest, y =>
      (forgetGr (cutGrMod k U)).add
        (if h : evalCut U y α = 0 then (forgetGr (cutGrMod k U)).zero
         else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U y α) (evalCut_mem U h))))
        (sumOverCut U rest y)

private lemma ungrMod_add_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) (x : M.V) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma ungrMod_neg_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) : M.neg M.zero = M.zero := by
  have h := M.add_neg_cancel M.zero
  rw [M.zero_add] at h
  exact h

private lemma ungrMod_smul_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) (c : k) : M.smul c M.zero = M.zero := by
  have h1 : M.add (M.smul c M.zero) (M.smul c M.zero) = M.smul c M.zero := by
    rw [← M.smul_add, M.zero_add]
  have h2 := congrArg (fun z => M.add z (M.neg (M.smul c M.zero))) h1
  rw [M.add_assoc, M.add_neg_cancel, ungrMod_add_zero] at h2
  exact h2

private lemma ungrMod_act_zero_el {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) {δ : ZInvP p} (hδ : zInvPLe hp zInvPZero δ) :
    M.act hδ M.zero = M.zero := by
  have h1 : M.add (M.act hδ M.zero) (M.act hδ M.zero) = M.act hδ M.zero := by
    rw [← M.act_add, M.zero_add]
  have h2 := congrArg (fun z => M.add z (M.neg (M.act hδ M.zero))) h1
  rw [M.add_assoc, M.add_neg_cancel, ungrMod_add_zero] at h2
  exact h2

private lemma ungrMod_hom_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : UngrMod k hp} (f : UngrModHom M N) : f.f M.zero = N.zero := by
  have h1 : N.add (f.f M.zero) (f.f M.zero) = f.f M.zero := by
    rw [← f.map_add, M.zero_add]
  have h2 := congrArg (fun z => N.add z (N.neg (f.f M.zero))) h1
  rw [N.add_assoc, N.add_neg_cancel, ungrMod_add_zero] at h2
  exact h2

private lemma ungrMod_hom_neg {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    {M N : UngrMod k hp} (f : UngrModHom M N) (x : M.V) :
    f.f (M.neg x) = N.neg (f.f x) := by
  have h1 : N.add (f.f x) (f.f (M.neg x)) = N.zero := by
    rw [← f.map_add, M.add_neg_cancel, ungrMod_hom_zero]
  have h2 := congrArg (fun z => N.add (N.neg (f.f x)) z) h1
  rw [← N.add_assoc, N.add_comm (N.neg (f.f x)), N.add_neg_cancel, N.zero_add, ungrMod_add_zero] at h2
  exact h2

private lemma ungrMod_eq_of_add_neg_zero {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) {x y : M.V} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun z => M.add z y) h
  rw [M.zero_add, M.add_assoc, M.add_comm (M.neg y) y, M.add_neg_cancel, ungrMod_add_zero] at h1
  exact h1

private lemma ungrMod_neg_one_smul {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) (x : M.V) : M.smul (-1 : k) x = M.neg x := by
  have h1 : M.add x (M.smul (-1 : k) x) = M.zero := by
    have hstep : M.add x (M.smul (-1 : k) x) = M.add (M.smul (1 : k) x) (M.smul (-1 : k) x) := by
      rw [M.one_smul]
    rw [hstep, ← M.add_smul, add_neg_cancel]
    have h0 : M.add (M.smul (0 : k) x) (M.smul (0 : k) x) = M.smul (0 : k) x := by
      rw [← M.add_smul, zero_add]
    have h2 := congrArg (fun z => M.add z (M.neg (M.smul (0 : k) x))) h0
    rw [M.add_assoc, M.add_neg_cancel, ungrMod_add_zero] at h2
    exact h2
  have h2 := congrArg (fun z => M.add (M.neg x) z) h1
  rw [← M.add_assoc, M.add_comm (M.neg x) x, M.add_neg_cancel, M.zero_add, ungrMod_add_zero] at h2
  exact h2

private lemma ungrMod_add_add_comm {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (M : UngrMod k hp) (a b c d : M.V) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc M.add (M.add a b) (M.add c d)
      = M.add a (M.add b (M.add c d)) := M.add_assoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) := by rw [← M.add_assoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.add_comm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.add_assoc c b d]
    _ = M.add (M.add a c) (M.add b d) := (M.add_assoc a c (M.add b d)).symm

private lemma sumOverCut_zero_of_eval_zero {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p))
    (y : (forgetGr (cutGrMod k U)).V) (hy : ∀ α ∈ L, evalCut U y α = 0) :
    sumOverCut U L y = (forgetGr (cutGrMod k U)).zero := by
  induction L with
  | nil => rfl
  | cons α rest ih =>
      have hα : evalCut U y α = 0 := hy α (List.Mem.head rest)
      have hrest : sumOverCut U rest y = (forgetGr (cutGrMod k U)).zero :=
        ih (fun β hβ => hy β (List.Mem.tail α hβ))
      simp only [sumOverCut, hα, ↓reduceDIte, hrest]
      exact (forgetGr (cutGrMod k U)).zero_add _

private lemma sumOverCut_add {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p))
    (x y : (forgetGr (cutGrMod k U)).V) :
    sumOverCut U L ((forgetGr (cutGrMod k U)).add x y) =
      (forgetGr (cutGrMod k U)).add (sumOverCut U L x) (sumOverCut U L y) := by
  let M := forgetGr (cutGrMod k U)
  induction L with
  | nil => exact (M.zero_add M.zero).symm
  | cons α rest ih =>
      simp only [sumOverCut]
      rw [ih]
      have hterm :
          (if h : evalCut U (M.add x y) α = 0 then M.zero
           else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U (M.add x y) α) (evalCut_mem U h)))) =
          M.add
            (if hx : evalCut U x α = 0 then M.zero
             else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U x α) (evalCut_mem U hx))))
            (if hy : evalCut U y α = 0 then M.zero
             else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U y α) (evalCut_mem U hy)))) := by
        by_cases hx : evalCut U x α = 0 <;> by_cases hy : evalCut U y α = 0
        · have hxy : evalCut U (M.add x y) α = 0 := by rw [evalCut_add, hx, hy, add_zero]
          simp only [hx, hy, hxy, ↓reduceDIte]
          exact (M.zero_add M.zero).symm
        · have hxy : evalCut U (M.add x y) α ≠ 0 := by rw [evalCut_add, hx, zero_add]; exact hy
          simp only [hx, hy, hxy, ↓reduceDIte]
          refine Eq.trans ?_ (M.zero_add _).symm
          congr 1; congr 1; apply Subtype.ext; show evalCut U (M.add x y) α = evalCut U y α; rw [evalCut_add, hx, zero_add]
        · have hxy : evalCut U (M.add x y) α ≠ 0 := by rw [evalCut_add, hy, add_zero]; exact hx
          simp only [hx, hy, hxy, ↓reduceDIte]
          refine Eq.trans ?_ (ungrMod_add_zero M _).symm
          congr 1; congr 1; apply Subtype.ext; show evalCut U (M.add x y) α = evalCut U x α; rw [evalCut_add, hy, add_zero]
        · have hmem : U.mem α := evalCut_mem U hx
          by_cases hxy : evalCut U (M.add x y) α = 0
          · simp only [hx, hy, hxy, ↓reduceDIte]
            have hadd : (cutGrMod k U).add (cutEl U (evalCut U x α) hmem) (cutEl U (evalCut U y α) (evalCut_mem U hy)) =
                        (cutGrMod k U).zero := by
              apply Subtype.ext
              show evalCut U x α + evalCut U y α = 0
              rw [← evalCut_add]; exact hxy
            have hq : M.add (Quot.mk _ (.inj (cutEl U (evalCut U x α) hmem)))
                            (Quot.mk _ (.inj (cutEl U (evalCut U y α) (evalCut_mem U hy)))) =
                      Quot.mk _ (.inj ((cutGrMod k U).add (cutEl U (evalCut U x α) hmem) (cutEl U (evalCut U y α) (evalCut_mem U hy)))) :=
              (Quot.sound (.inj_add _ _)).symm
            rw [hq, hadd]
            exact (Quot.sound .inj_zero).symm
          · simp only [hx, hy, hxy, ↓reduceDIte]
            have hadd : cutEl U (evalCut U (M.add x y) α) (evalCut_mem U hxy) =
                        (cutGrMod k U).add (cutEl U (evalCut U x α) (evalCut_mem U hx)) (cutEl U (evalCut U y α) (evalCut_mem U hy)) := by
              apply Subtype.ext; exact evalCut_add U x y α
            rw [hadd]
            exact Quot.sound (.inj_add _ _)
      change M.add _ (M.add _ _) = M.add (M.add _ _) (M.add _ _)
      rw [hterm]
      exact ungrMod_add_add_comm M _ _ _ _

private lemma sumOverCut_smul {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p))
    (c : k) (x : (forgetGr (cutGrMod k U)).V) :
    sumOverCut U L ((forgetGr (cutGrMod k U)).smul c x) =
      (forgetGr (cutGrMod k U)).smul c (sumOverCut U L x) := by
  let M := forgetGr (cutGrMod k U)
  induction L with
  | nil => exact (ungrMod_smul_zero M c).symm
  | cons α rest ih =>
      simp only [sumOverCut]
      rw [ih]
      have hterm :
          (if h : evalCut U (M.smul c x) α = 0 then M.zero
           else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U (M.smul c x) α) (evalCut_mem U h)))) =
          M.smul c
            (if hx : evalCut U x α = 0 then M.zero
             else Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (evalCut U x α) (evalCut_mem U hx)))) := by
        by_cases hx : evalCut U x α = 0
        · have hcx : evalCut U (M.smul c x) α = 0 := by rw [evalCut_smul, hx, mul_zero]
          simp only [hx, hcx, ↓reduceDIte]
          exact (ungrMod_smul_zero M c).symm
        · by_cases hc : c = 0
          · have hcx : evalCut U (M.smul c x) α = 0 := by rw [evalCut_smul, hc, zero_mul]
            simp only [hx, hcx, ↓reduceDIte]
            have h0 : (cutGrMod k U).smul c (cutEl U (evalCut U x α) (evalCut_mem U hx)) = (cutGrMod k U).zero := by
              apply Subtype.ext; show c * evalCut U x α = 0; rw [hc, zero_mul]
            have hq : M.smul c (Quot.mk _ (.inj (cutEl U (evalCut U x α) (evalCut_mem U hx)))) =
                      Quot.mk _ (.inj ((cutGrMod k U).smul c (cutEl U (evalCut U x α) (evalCut_mem U hx)))) :=
              (Quot.sound (.inj_smul c _)).symm
            rw [hq, h0]
            exact (Quot.sound .inj_zero).symm
          · have hcx : evalCut U (M.smul c x) α ≠ 0 := by
              rw [evalCut_smul]
              intro hmul
              have h1 := congrArg (c⁻¹ * ·) hmul
              rw [← mul_assoc, field_inv_mul_cancel hc, one_mul, mul_zero] at h1
              exact hx h1
            simp only [hx, hcx, ↓reduceDIte]
            have hsm : cutEl U (evalCut U (M.smul c x) α) (evalCut_mem U hcx) =
                       (cutGrMod k U).smul c (cutEl U (evalCut U x α) (evalCut_mem U hx)) := by
              apply Subtype.ext; exact evalCut_smul U c x α
            rw [hsm]
            exact Quot.sound (.inj_smul c _)
      change M.add _ (M.smul c _) = M.smul c (M.add _ _)
      rw [hterm, M.smul_add]

private lemma sumOverCut_neg {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p))
    (x : (forgetGr (cutGrMod k U)).V) :
    sumOverCut U L ((forgetGr (cutGrMod k U)).neg x) =
      (forgetGr (cutGrMod k U)).neg (sumOverCut U L x) := by
  let M := forgetGr (cutGrMod k U)
  rw [← ungrMod_neg_one_smul M x, ← ungrMod_neg_one_smul M (sumOverCut U L x)]
  exact sumOverCut_smul U L (-1 : k) x

private lemma sumOverCut_inj {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p)) (hnd : ListNoDup L)
    {γ : ZInvP p} (hγ : γ ∈ L) (a : (cutGrMod k U).V γ) :
    sumOverCut U L (Quot.mk (GrSumRel (cutGrMod k U)) (.inj a)) =
      Quot.mk (GrSumRel (cutGrMod k U)) (.inj a) := by
  let M := forgetGr (cutGrMod k U)
  induction L with
  | nil => cases hγ
  | cons α rest ih =>
      cases hγ with
      | head =>
          have hrest0 : sumOverCut U rest (Quot.mk _ (.inj a)) = M.zero := by
            apply sumOverCut_zero_of_eval_zero
            intro β hβ
            rw [evalCut_inj]
            cases hEq : zInvPEqBool hp γ β
            · rfl
            · exfalso
              have heq := (zInvPEqBool_eq_true_iff hp γ β).1 hEq
              exact hnd.1 (heq ▸ hβ)
          simp only [sumOverCut, hrest0]
          rw [ungrMod_add_zero]
          have hev : evalCut U (Quot.mk _ (.inj a)) γ = a.1 := by
            rw [evalCut_inj, zInvPEqBool_refl]; rfl
          by_cases ha : a.1 = 0
          · have h0 : evalCut U (Quot.mk _ (.inj a)) γ = 0 := by rw [hev, ha]
            simp only [h0, ↓reduceDIte]
            have ha0 : a = (cutGrMod k U).zero := Subtype.ext ha
            rw [ha0]; exact (Quot.sound .inj_zero).symm
          · have hne : evalCut U (Quot.mk _ (.inj a)) γ ≠ 0 := by rw [hev]; exact ha
            simp only [hne, ↓reduceDIte]
            congr 1; congr 1; apply Subtype.ext; exact hev
      | tail _ hγrest =>
          have hα0 : evalCut U (Quot.mk _ (.inj a)) α = 0 := by
            rw [evalCut_inj]
            cases hEq : zInvPEqBool hp γ α
            · rfl
            · exfalso
              have heq := (zInvPEqBool_eq_true_iff hp γ α).1 hEq
              exact hnd.1 (heq ▸ hγrest)
          simp only [sumOverCut, hα0, ↓reduceDIte]
          rw [M.zero_add]
          exact ih hnd.2 hγrest

private lemma sumOverCut_reconstruct {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) (L : List (ZInvP p)) (hnd : ListNoDup L)
    (r : GrSumRaw (cutGrMod k U)) (hsub : ∀ α ∈ suppRaw U r, α ∈ L) :
    sumOverCut U L (Quot.mk (GrSumRel (cutGrMod k U)) r) =
      Quot.mk (GrSumRel (cutGrMod k U)) r := by
  induction r with
  | zero =>
      exact sumOverCut_zero_of_eval_zero U L _ (fun _ _ => rfl)
  | add u v ihu ihv =>
      have hu : ∀ α ∈ suppRaw U u, α ∈ L := fun α hα => hsub α (List.mem_append.2 (Or.inl hα))
      have hv : ∀ α ∈ suppRaw U v, α ∈ L := fun α hα => hsub α (List.mem_append.2 (Or.inr hα))
      exact (sumOverCut_add U L (Quot.mk _ u) (Quot.mk _ v)).trans (by rw [ihu hu, ihv hv]; rfl)
  | neg u ihu =>
      exact (sumOverCut_neg U L (Quot.mk _ u)).trans (by rw [ihu hsub]; rfl)
  | smul c u ihu =>
      exact (sumOverCut_smul U L c (Quot.mk _ u)).trans (by rw [ihu hsub]; rfl)
  | @inj γ a =>
      exact sumOverCut_inj U L hnd (hsub γ (List.Mem.head [])) a

private lemma eq_zero_of_evalCut_zero {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) {y : (forgetGr (cutGrMod k U)).V}
    (hy : ∀ α : ZInvP p, evalCut U y α = 0) :
    y = (forgetGr (cutGrMod k U)).zero := by
  revert hy
  refine Quot.inductionOn y fun r hy => ?_
  let L := listDedup hp (suppRaw U r)
  have hrec := sumOverCut_reconstruct U L (listDedup_nodup hp _) r
    (fun α hα => (listDedup_mem_iff hp _ α).2 hα)
  rw [← hrec]
  exact sumOverCut_zero_of_eval_zero U L _ (fun α _ => hy α)

private def HasMinDeg {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) (x : (forgetGr (cutGrMod k U)).V) (α : ZInvP p) : Prop :=
  evalCut U x α ≠ 0 ∧ ∀ β : ZInvP p, evalCut U x β ≠ 0 → zInvPLe hp α β

private lemma hasMinDeg_unique {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {x : (forgetGr (cutGrMod k U)).V} {α₁ α₂ : ZInvP p}
    (h₁ : HasMinDeg U x α₁) (h₂ : HasMinDeg U x α₂) : α₁ = α₂ :=
  zInvPLe_antisymm hp (h₁.2 α₂ h₂.1) (h₂.2 α₁ h₁.1)

private lemma hasMinDeg_act {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    (U : Cut hp) {x : (forgetGr (cutGrMod k U)).V} {α δ : ZInvP p}
    (hδ : zInvPLe hp zInvPZero δ) (h : HasMinDeg U x α) :
    HasMinDeg U ((forgetGr (cutGrMod k U)).act hδ x) (zInvPAdd α δ) := by
  refine ⟨by rw [evalCut_act_add]; exact h.1, ?_⟩
  intro β hβ
  rw [evalCut_act] at hβ
  have hle : zInvPLe hp α (zInvPAdd β (zInvPNeg δ)) := h.2 _ hβ
  have hle' := zInvPAdd_le_add hp hle (zInvPLe_refl hp δ)
  rw [zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg δ) δ, zInvPAdd_neg, zInvPAdd_zero] at hle'
  exact hle'

private lemma list_min_exists {p : Nat} (hp : 2 ≤ p) (P : ZInvP p → Prop) (L : List (ZInvP p))
    (hex : ∃ β ∈ L, P β) : ∃ α ∈ L, P α ∧ ∀ β ∈ L, P β → zInvPLe hp α β := by
  induction L with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons x xs ih =>
      by_cases hxs : ∃ β ∈ xs, P β
      · rcases ih hxs with ⟨m, hm_mem, hmP, hm_min⟩
        by_cases hxP : P x
        · rcases zInvPLe_total hp x m with hxm | hmx
          · refine ⟨x, List.Mem.head xs, hxP, fun β hβ hβP => ?_⟩
            cases hβ with
            | head => exact zInvPLe_refl hp x
            | tail _ hβxs => exact zInvPLe_trans hp hxm (hm_min β hβxs hβP)
          · refine ⟨m, List.Mem.tail x hm_mem, hmP, fun β hβ hβP => ?_⟩
            cases hβ with
            | head => exact hmx
            | tail _ hβxs => exact hm_min β hβxs hβP
        · refine ⟨m, List.Mem.tail x hm_mem, hmP, fun β hβ hβP => ?_⟩
          cases hβ with
          | head => exact False.elim (hxP hβP)
          | tail _ hβxs => exact hm_min β hβxs hβP
      · rcases hex with ⟨β, hβ, hβP⟩
        cases hβ with
        | head =>
            refine ⟨x, List.Mem.head xs, hβP, fun γ hγ hγP => ?_⟩
            cases hγ with
            | head => exact zInvPLe_refl hp x
            | tail _ hγxs => exact False.elim (hxs ⟨γ, hγxs, hγP⟩)
        | tail _ hβxs => exact False.elim (hxs ⟨β, hβxs, hβP⟩)

private lemma hasMinDeg_of_ne_zero {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U : Cut hp) {x : (forgetGr (cutGrMod k U)).V}
    (hx : x ≠ (forgetGr (cutGrMod k U)).zero) :
    ∃ α : ZInvP p, HasMinDeg U x α := by
  have hex : ∃ β : ZInvP p, evalCut U x β ≠ 0 := by
    apply Classical.byContradiction
    intro hall
    apply hx
    apply eq_zero_of_evalCut_zero U
    intro β
    apply Classical.byContradiction
    intro hne
    exact hall ⟨β, hne⟩
  revert hex
  refine Quot.inductionOn x fun r hex => ?_
  rcases hex with ⟨β₀, hβ₀⟩
  have hexL : ∃ β ∈ suppRaw U r, evalCutRaw U r β ≠ 0 :=
    ⟨β₀, mem_suppRaw_of_ne_zero U r hβ₀, hβ₀⟩
  rcases list_min_exists hp (fun β => evalCutRaw U r β ≠ 0) (suppRaw U r) hexL with
    ⟨α, _, hαne, hαmin⟩
  refine ⟨α, hαne, fun β hβ => hαmin β (mem_suppRaw_of_ne_zero U r hβ) hβ⟩

private lemma ungrAlmostIso_shift_forward {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (U V : Cut hp)
    {P : UngrMod k hp} (f : UngrModHom P (forgetGr (cutGrMod k U)))
    (g : UngrModHom P (forgetGr (cutGrMod k V)))
    (hf : IsUngrAlmostIso f) (hg : IsUngrAlmostIso g) :
    ∃ γ : ZInvP p,
      (∀ {a ε : ZInvP p} (ha : U.mem a) (hε : zInvPLt hp zInvPZero ε) (x : P.V),
        f.f x = (forgetGr (cutGrMod k U)).act hε.1
          (Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (1 : k) ha))) →
        HasMinDeg V (g.f x) (zInvPAdd (zInvPAdd a ε) γ)) ∧
      (∀ z : ZInvP p, (cutAdd hp U (principalCut hp γ)).mem z → V.mem z) := by
  let MU := forgetGr (cutGrMod k U)
  let MV := forgetGr (cutGrMod k V)
  let inj1 : ∀ {a : ZInvP p}, U.mem a → MU.V := fun {a} ha =>
    Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (1 : k) ha))
  have hne_g : ∀ {a ε : ZInvP p} (ha : U.mem a) (hε : zInvPLt hp zInvPZero ε) (x : P.V),
      f.f x = MU.act hε.1 (inj1 ha) → g.f x ≠ MV.zero := by
    intro a ε ha hε x hfx hgx0
    have hact0 : P.act (zInvP_one_pos hp).1 x = P.zero := hg.1 x hgx0 (zInvP_one_pos hp)
    have hf0 : MU.act (zInvP_one_pos hp).1 (f.f x) = MU.zero := by
      rw [← f.map_act, hact0, ungrMod_hom_zero]
    have hev := congrArg (fun v => evalCut U v (zInvPAdd (zInvPAdd a ε) (zInvPMk 1 0))) hf0
    rw [hfx, evalCut_act_add, evalCut_act_add, evalCut_inj, zInvPEqBool_refl] at hev
    simp only [ite_true] at hev
    exact field_one_ne_zero hev
  have hshift_eq : ∀ {a₁ a₂ ε₁ ε₂ b₁ b₂ : ZInvP p}
      (ha₁ : U.mem a₁) (ha₂ : U.mem a₂)
      (hε₁ : zInvPLt hp zInvPZero ε₁) (hε₂ : zInvPLt hp zInvPZero ε₂)
      (x₁ x₂ : P.V),
      f.f x₁ = MU.act hε₁.1 (inj1 ha₁) →
      f.f x₂ = MU.act hε₂.1 (inj1 ha₂) →
      HasMinDeg V (g.f x₁) b₁ → HasMinDeg V (g.f x₂) b₂ →
      zInvPAdd b₁ (zInvPNeg (zInvPAdd a₁ ε₁)) = zInvPAdd b₂ (zInvPNeg (zInvPAdd a₂ ε₂)) := by
    have hle_case : ∀ {a₁ a₂ ε₁ ε₂ b₁ b₂ : ZInvP p}
        (ha₁ : U.mem a₁) (ha₂ : U.mem a₂)
        (hε₁ : zInvPLt hp zInvPZero ε₁) (hε₂ : zInvPLt hp zInvPZero ε₂)
        (x₁ x₂ : P.V),
        zInvPLe hp (zInvPAdd a₁ ε₁) (zInvPAdd a₂ ε₂) →
        f.f x₁ = MU.act hε₁.1 (inj1 ha₁) →
        f.f x₂ = MU.act hε₂.1 (inj1 ha₂) →
        HasMinDeg V (g.f x₁) b₁ → HasMinDeg V (g.f x₂) b₂ →
        zInvPAdd b₁ (zInvPNeg (zInvPAdd a₁ ε₁)) = zInvPAdd b₂ (zInvPNeg (zInvPAdd a₂ ε₂)) := by
      intro a₁ a₂ ε₁ ε₂ b₁ b₂ ha₁ ha₂ hε₁ hε₂ x₁ x₂ hle hfx₁ hfx₂ hb₁ hb₂
      let δ := zInvPAdd (zInvPAdd a₂ ε₂) (zInvPNeg (zInvPAdd a₁ ε₁))
      have hδ : zInvPLe hp zInvPZero δ := zInvP_sub_nonneg hp hle
      have hδ_sum : zInvPAdd (zInvPAdd a₁ ε₁) δ = zInvPAdd a₂ ε₂ := by
        show zInvPAdd (zInvPAdd a₁ ε₁) (zInvPAdd (zInvPAdd a₂ ε₂) (zInvPNeg (zInvPAdd a₁ ε₁))) = _
        rw [zInvPAdd_comm (zInvPAdd a₂ ε₂), ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
      have hfeq : f.f (P.act hδ x₁) = f.f x₂ := by
        apply ungrMod_eq_of_add_neg_zero MU
        apply eq_zero_of_evalCut_zero U
        intro α
        rw [evalCut_add, evalCut_neg, f.map_act, hfx₁, hfx₂]
        have hL : evalCut U (MU.act hδ (MU.act hε₁.1 (inj1 ha₁))) α =
                  if zInvPEqBool hp (zInvPAdd a₂ ε₂) α then (1 : k) else 0 := by
          rw [evalCut_act, evalCut_act, evalCut_inj]
          have hbool : zInvPEqBool hp a₁ (zInvPAdd (zInvPAdd α (zInvPNeg δ)) (zInvPNeg ε₁)) =
                       zInvPEqBool hp (zInvPAdd a₂ ε₂) α := by
            have h1 : zInvPAdd (zInvPAdd α (zInvPNeg δ)) (zInvPNeg ε₁) =
                      zInvPAdd α (zInvPNeg (zInvPAdd ε₁ δ)) := by
              rw [zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg δ), ← zInvPNeg_add_distrib]
            have hiff : a₁ = zInvPAdd α (zInvPNeg (zInvPAdd ε₁ δ)) ↔ zInvPAdd a₂ ε₂ = α := by
              rw [← hδ_sum, zInvPAdd_assoc]
              constructor <;> intro heq
              · rw [heq, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg _), zInvPAdd_neg, zInvPAdd_zero]
              · rw [← heq, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
            rw [h1]
            cases hbL : zInvPEqBool hp a₁ (zInvPAdd α (zInvPNeg (zInvPAdd ε₁ δ))) <;>
            cases hbR : zInvPEqBool hp (zInvPAdd a₂ ε₂) α
            · rfl
            · exfalso
              have h := hiff.2 ((zInvPEqBool_eq_true_iff hp _ _).1 hbR)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [hbL] at h'; exact Bool.noConfusion h'
            · exfalso
              have h := hiff.1 ((zInvPEqBool_eq_true_iff hp _ _).1 hbL)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [hbR] at h'; exact Bool.noConfusion h'
            · rfl
          rw [hbool]; rfl
        have hR : evalCut U (MU.act hε₂.1 (inj1 ha₂)) α =
                  if zInvPEqBool hp (zInvPAdd a₂ ε₂) α then (1 : k) else 0 := by
          rw [evalCut_act, evalCut_inj]
          have hiff : a₂ = zInvPAdd α (zInvPNeg ε₂) ↔ zInvPAdd a₂ ε₂ = α := by
            constructor <;> intro heq
            · rw [heq, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg ε₂) ε₂, zInvPAdd_neg, zInvPAdd_zero]
            · rw [← heq, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
          have hbool : zInvPEqBool hp a₂ (zInvPAdd α (zInvPNeg ε₂)) =
                       zInvPEqBool hp (zInvPAdd a₂ ε₂) α := by
            cases hbL : zInvPEqBool hp a₂ (zInvPAdd α (zInvPNeg ε₂)) <;>
            cases hbR : zInvPEqBool hp (zInvPAdd a₂ ε₂) α
            · rfl
            · exfalso
              have h := hiff.2 ((zInvPEqBool_eq_true_iff hp _ _).1 hbR)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [hbL] at h'; exact Bool.noConfusion h'
            · exfalso
              have h := hiff.1 ((zInvPEqBool_eq_true_iff hp _ _).1 hbL)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [hbR] at h'; exact Bool.noConfusion h'
            · rfl
          rw [hbool]; rfl
        rw [hL, hR, add_neg_cancel]
      have hker : f.f (P.add (P.act hδ x₁) (P.neg x₂)) = MU.zero := by
        rw [f.map_add, ungrMod_hom_neg, hfeq, MU.add_neg_cancel]
      have hPeq : P.act (zInvP_one_pos hp).1 (P.act hδ x₁) = P.act (zInvP_one_pos hp).1 x₂ := by
        have h0 := hf.1 _ hker (zInvP_one_pos hp)
        rw [P.act_add, ← ungrMod_neg_one_smul P x₂, P.act_smul, ungrMod_neg_one_smul P] at h0
        exact ungrMod_eq_of_add_neg_zero P h0
      have hgeq : MV.act (zInvP_one_pos hp).1 (MV.act hδ (g.f x₁)) =
                  MV.act (zInvP_one_pos hp).1 (g.f x₂) := by
        rw [← g.map_act, ← g.map_act, ← g.map_act, hPeq]
      have hmin1 := hasMinDeg_act V (zInvP_one_pos hp).1 (hasMinDeg_act V hδ hb₁)
      have hmin2 := hasMinDeg_act V (zInvP_one_pos hp).1 hb₂
      rw [hgeq] at hmin1
      have hdeg := hasMinDeg_unique V hmin1 hmin2
      have hdeg' : zInvPAdd b₁ δ = b₂ := by
        have h := congrArg (fun z => zInvPAdd z (zInvPNeg (zInvPMk 1 0))) hdeg
        rw [zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero] at h
        exact h
      have hfinal := congrArg (fun z => zInvPAdd z (zInvPNeg (zInvPAdd a₂ ε₂))) hdeg'
      rw [zInvPAdd_assoc] at hfinal
      have hδ_simp : zInvPAdd δ (zInvPNeg (zInvPAdd a₂ ε₂)) = zInvPNeg (zInvPAdd a₁ ε₁) := by
        show zInvPAdd (zInvPAdd (zInvPAdd a₂ ε₂) (zInvPNeg (zInvPAdd a₁ ε₁))) (zInvPNeg (zInvPAdd a₂ ε₂)) = _
        rw [zInvPAdd_comm (zInvPAdd a₂ ε₂), zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
      rw [hδ_simp] at hfinal
      exact hfinal
    intro a₁ a₂ ε₁ ε₂ b₁ b₂ ha₁ ha₂ hε₁ hε₂ x₁ x₂ hfx₁ hfx₂ hb₁ hb₂
    rcases zInvPLe_total hp (zInvPAdd a₁ ε₁) (zInvPAdd a₂ ε₂) with hle | hle
    · exact hle_case ha₁ ha₂ hε₁ hε₂ x₁ x₂ hle hfx₁ hfx₂ hb₁ hb₂
    · exact (hle_case ha₂ ha₁ hε₂ hε₁ x₂ x₁ hle hfx₂ hfx₁ hb₂ hb₁).symm
  rcases U.nonempty with ⟨a₀, ha₀⟩
  rcases hf.2 (inj1 ha₀) (zInvP_one_pos hp) with ⟨x₀, hx₀⟩
  rcases hasMinDeg_of_ne_zero V (hne_g ha₀ (zInvP_one_pos hp) x₀ hx₀) with ⟨b₀, hb₀⟩
  let γ := zInvPAdd b₀ (zInvPNeg (zInvPAdd a₀ (zInvPMk 1 0)))
  have hmin_all : ∀ {a ε : ZInvP p} (ha : U.mem a) (hε : zInvPLt hp zInvPZero ε) (x : P.V),
      f.f x = MU.act hε.1 (inj1 ha) →
      HasMinDeg V (g.f x) (zInvPAdd (zInvPAdd a ε) γ) := by
    intro a ε ha hε x hfx
    rcases hasMinDeg_of_ne_zero V (hne_g ha hε x hfx) with ⟨b, hb⟩
    have heq := hshift_eq ha ha₀ hε (zInvP_one_pos hp) x x₀ hfx hx₀ hb hb₀
    have hb_eq : b = zInvPAdd (zInvPAdd a ε) γ := by
      have h := congrArg (fun z => zInvPAdd (zInvPAdd a ε) z) heq
      rw [zInvPAdd_comm b, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add] at h
      exact h
    exact hb_eq ▸ hb
  refine ⟨γ, hmin_all, ?_⟩
  rintro z ⟨a, w, ha, hw, rfl⟩
  have hε : zInvPLt hp zInvPZero (zInvPAdd w (zInvPNeg γ)) := zInvP_sub_pos hp hw
  rcases hf.2 (inj1 ha) hε with ⟨x, hx⟩
  have hmin := hmin_all ha hε x hx
  have hmem := evalCut_mem V hmin.1
  have heq : zInvPAdd (zInvPAdd a (zInvPAdd w (zInvPNeg γ))) γ = zInvPAdd a w := by
    rw [zInvPAdd_assoc, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPAdd_zero]
  exact heq ▸ hmem

private def shiftRawCut {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    {U V : Cut hp} (δ : ZInvP p) (hmem : ∀ {α}, U.mem α → V.mem (zInvPAdd α δ)) :
    GrSumRaw (cutGrMod k U) → GrSumRaw (cutGrMod k V)
  | .zero => .zero
  | .add x y => .add (shiftRawCut δ hmem x) (shiftRawCut δ hmem y)
  | .neg x => .neg (shiftRawCut δ hmem x)
  | .smul c x => .smul c (shiftRawCut δ hmem x)
  | .inj (γ := α) x =>
      GrSumRaw.inj (⟨x.1, fun hne => hmem (x.2 hne)⟩ : (cutGrMod k V).V (zInvPAdd α δ))

private lemma shiftRawCut_wd {k : Type} [Field k] [DecidableEq k] {p : Nat} {hp : 2 ≤ p}
    {U V : Cut hp} (δ : ZInvP p) (hmem : ∀ {α}, U.mem α → V.mem (zInvPAdd α δ))
    {u v : GrSumRaw (cutGrMod k U)} (h : GrSumRel (cutGrMod k U) u v) :
    Quot.mk (GrSumRel (cutGrMod k V)) (shiftRawCut δ hmem u) =
    Quot.mk (GrSumRel (cutGrMod k V)) (shiftRawCut δ hmem v) := by
  induction h with
  | add_assoc _ _ _ => exact Quot.sound (.add_assoc _ _ _)
  | add_comm _ _ => exact Quot.sound (.add_comm _ _)
  | zero_add _ => exact Quot.sound (.zero_add _)
  | add_neg_cancel _ => exact Quot.sound (.add_neg_cancel _)
  | smul_add _ _ _ => exact Quot.sound (.smul_add _ _ _)
  | add_smul _ _ _ => exact Quot.sound (.add_smul _ _ _)
  | smul_smul _ _ _ => exact Quot.sound (.smul_smul _ _ _)
  | one_smul _ => exact Quot.sound (.one_smul _)
  | inj_zero => exact Quot.sound .inj_zero
  | inj_add x y =>
      let x' : (cutGrMod k V).V _ := ⟨x.1, fun h => hmem (x.2 h)⟩
      let y' : (cutGrMod k V).V _ := ⟨y.1, fun h => hmem (y.2 h)⟩
      have hxy : (⟨((cutGrMod k U).add x y).1, fun h => hmem (((cutGrMod k U).add x y).2 h)⟩ : (cutGrMod k V).V _) =
                 (cutGrMod k V).add x' y' := Subtype.ext rfl
      show Quot.mk _ (GrSumRaw.inj _) = Quot.mk _ (.add (GrSumRaw.inj x') (GrSumRaw.inj y'))
      rw [hxy]
      exact Quot.sound (.inj_add x' y')
  | inj_smul c x =>
      let x' : (cutGrMod k V).V _ := ⟨x.1, fun h => hmem (x.2 h)⟩
      have hcx : (⟨((cutGrMod k U).smul c x).1, fun h => hmem (((cutGrMod k U).smul c x).2 h)⟩ : (cutGrMod k V).V _) =
                 (cutGrMod k V).smul c x' := Subtype.ext rfl
      show Quot.mk _ (GrSumRaw.inj _) = Quot.mk _ (.smul c (GrSumRaw.inj x'))
      rw [hcx]
      exact Quot.sound (.inj_smul c x')
  | congr_add_left y _ ih =>
      let F := Quot.lift (fun a => Quot.mk (GrSumRel (cutGrMod k V)) (.add a (shiftRawCut δ hmem y)))
        (fun _ _ r => Quot.sound (.congr_add_left _ r))
      exact congrArg F ih
  | congr_add_right x _ ih =>
      let F := Quot.lift (fun b => Quot.mk (GrSumRel (cutGrMod k V)) (.add (shiftRawCut δ hmem x) b))
        (fun _ _ r => Quot.sound (.congr_add_right _ r))
      exact congrArg F ih
  | congr_neg _ ih =>
      let F := Quot.lift (fun a => Quot.mk (GrSumRel (cutGrMod k V)) (.neg a))
        (fun _ _ r => Quot.sound (.congr_neg r))
      exact congrArg F ih
  | congr_smul c _ ih =>
      let F := Quot.lift (fun a => Quot.mk (GrSumRel (cutGrMod k V)) (.smul c a))
        (fun _ _ r => Quot.sound (.congr_smul c r))
      exact congrArg F ih

private lemma ungr_almostIso_iff {k : Type} [Field k] [DecidableEq k]
    {p : Nat} (hp : 2 ≤ p) (U V : Cut hp) :
    UngrAlmostIso (forgetGr (cutGrMod k U)) (forgetGr (cutGrMod k V)) ↔
    ∃ γ : ZInvP p, cutAdd hp U (principalCut hp γ) = V := by
  constructor
  · rintro ⟨P, f, g, hf, hg⟩
    rcases ungrAlmostIso_shift_forward U V f g hf hg with ⟨γ, hmin_fg, hsub_UV⟩
    rcases ungrAlmostIso_shift_forward V U g f hg hf with ⟨γ', hmin_gf, hsub_VU⟩
    let MU := forgetGr (cutGrMod k U)
    let MV := forgetGr (cutGrMod k V)
    rcases U.nonempty with ⟨a₀, ha₀⟩
    let injU1 : MU.V := Quot.mk (GrSumRel (cutGrMod k U)) (.inj (cutEl U (1 : k) ha₀))
    rcases hf.2 injU1 (zInvP_one_pos hp) with ⟨p₀, hp₀⟩
    let bmin := zInvPAdd (zInvPAdd a₀ (zInvPMk 1 0)) γ
    have hmin_p0 : HasMinDeg V (g.f p₀) bmin :=
      hmin_fg ha₀ (zInvP_one_pos hp) p₀ hp₀
    -- Obtain a finite deduplicated list L containing the support of g.f p₀
    have hexL : ∃ L : List (ZInvP p), ListNoDup L ∧
        sumOverCut V L (g.f p₀) = g.f p₀ ∧ bmin ∈ L := by
      have h : ∀ y : MV.V, y = g.f p₀ →
          ∃ L : List (ZInvP p), ListNoDup L ∧ sumOverCut V L y = y ∧ bmin ∈ L := by
        intro y
        refine Quot.inductionOn y fun r hr => ?_
        let L := listDedup hp (suppRaw V r)
        refine ⟨L, listDedup_nodup hp _,
          sumOverCut_reconstruct V L (listDedup_nodup hp _) r (fun α hα => (listDedup_mem_iff hp _ α).2 hα),
          (listDedup_mem_iff hp _ bmin).2 (mem_suppRaw_of_ne_zero V r (by change evalCut V (Quot.mk _ r) bmin ≠ 0; rw [hr]; exact hmin_p0.1))⟩
      exact h (g.f p₀) rfl
    rcases hexL with ⟨L, hnd, hrec, hbmin_mem⟩
    -- For each list L' of degrees, build a lift q ∈ P of t^1 · (sumOverCut V L' (g.f p₀))
    -- and track its evalCut U at target = bmin + 1 + γ'
    let target := zInvPAdd (zInvPAdd bmin (zInvPMk 1 0)) γ'
    have hbuild : ∀ (L' : List (ZInvP p)), ListNoDup L' →
        (∀ β ∈ L', evalCut V (g.f p₀) β ≠ 0 → zInvPLe hp bmin β) →
        ∃ q : P.V,
          g.f q = MV.act (zInvP_one_pos hp).1 (sumOverCut V L' (g.f p₀)) ∧
          (bmin ∈ L' → evalCut U (f.f q) target ≠ 0) ∧
          (bmin ∉ L' → evalCut U (f.f q) target = 0) := by
      intro L'
      induction L' with
      | nil =>
          intro _ _
          refine ⟨P.zero, by rw [ungrMod_hom_zero]; exact (ungrMod_act_zero_el MV _).symm,
            (fun h => by cases h), (fun _ => by rw [ungrMod_hom_zero]; rfl)⟩
      | cons β rest ih =>
          intro hnd' hmin'
          rcases ih hnd'.2 (fun α hα => hmin' α (List.Mem.tail β hα)) with ⟨qrest, hgrest, hmem_r, hnot_r⟩
          by_cases hβ0 : evalCut V (g.f p₀) β = 0
          · refine ⟨qrest, ?_, ?_, ?_⟩
            · simp only [sumOverCut, hβ0, ↓reduceDIte]
              rw [MV.zero_add]; exact hgrest
            · intro hmem
              rcases List.mem_cons.1 hmem with hhead | h
              · exact False.elim (hmin_p0.1 (hhead ▸ hβ0))
              · exact hmem_r h
            · intro hnot
              exact hnot_r (fun h => hnot (List.Mem.tail β h))
          · have hβV : V.mem β := evalCut_mem V hβ0
            let cβ : k := evalCut V (g.f p₀) β
            let injV1 : MV.V := Quot.mk (GrSumRel (cutGrMod k V)) (.inj (cutEl V (1 : k) hβV))
            rcases hg.2 injV1 (zInvP_one_pos hp) with ⟨qβ, hqβ⟩
            have hmin_qβ : HasMinDeg U (f.f qβ) (zInvPAdd (zInvPAdd β (zInvPMk 1 0)) γ') :=
              hmin_gf hβV (zInvP_one_pos hp) qβ hqβ
            refine ⟨P.add (P.smul cβ qβ) qrest, ?_, ?_, ?_⟩
            · simp only [sumOverCut, hβ0, ↓reduceDIte]
              have hsc : MV.smul cβ injV1 =
                         Quot.mk (GrSumRel (cutGrMod k V)) (.inj (cutEl V cβ hβV)) := by
                have hq : MV.smul cβ injV1 = Quot.mk _ (.inj ((cutGrMod k V).smul cβ (cutEl V (1 : k) hβV))) :=
                  (Quot.sound (.inj_smul cβ _)).symm
                rw [hq]
                congr 1; congr 1; apply Subtype.ext; show cβ * (1 : k) = cβ; rw [mul_one]
              have h1 : g.f (P.add (P.smul cβ qβ) qrest) =
                        MV.add (MV.smul cβ (MV.act (zInvP_one_pos hp).1 injV1))
                               (MV.act (zInvP_one_pos hp).1 (sumOverCut V rest (g.f p₀))) := by
                rw [g.map_add, g.map_smul, hqβ, hgrest]
              rw [h1, ← MV.act_smul, hsc]
              exact (MV.act_add (zInvP_one_pos hp).1 _ _).symm
            · intro hmem
              rw [f.map_add, f.map_smul, evalCut_add, evalCut_smul]
              rcases List.mem_cons.1 hmem with hhead | h
              · have hr0 : evalCut U (f.f qrest) target = 0 := hnot_r (hhead ▸ hnd'.1)
                rw [hr0, add_zero]
                intro hmul
                have h1 := congrArg (cβ⁻¹ * ·) hmul
                rw [← mul_assoc, field_inv_mul_cancel hβ0, one_mul, mul_zero] at h1
                have hmin_t : HasMinDeg U (f.f qβ) target := by
                  change HasMinDeg U (f.f qβ) (zInvPAdd (zInvPAdd bmin (zInvPMk 1 0)) γ')
                  rw [hhead]; exact hmin_qβ
                exact hmin_t.1 h1
              · have hβne : β ≠ bmin := fun heq => hnd'.1 (heq ▸ h)
                have hlt : zInvPLt hp bmin β :=
                  ⟨hmin' β (List.Mem.head rest) hβ0, fun heq => hβne heq.symm⟩
                have hlt' : zInvPLt hp target (zInvPAdd (zInvPAdd β (zInvPMk 1 0)) γ') :=
                  zInvPAdd_lt_add_right hp γ' (zInvPAdd_lt_add_right hp (zInvPMk 1 0) hlt)
                have hqβ0 : evalCut U (f.f qβ) target = 0 := by
                  apply Classical.byContradiction
                  intro hne
                  have hle := hmin_qβ.2 target hne
                  exact zInvPLt_irrefl hp (zInvPLt_of_lt_of_le hp hlt' hle)
                rw [hqβ0, mul_zero, zero_add]
                exact hmem_r h
            · intro hnot
              rw [f.map_add, f.map_smul, evalCut_add, evalCut_smul]
              have hβne : β ≠ bmin := fun heq => hnot (heq ▸ List.Mem.head rest)
              have hlt : zInvPLt hp bmin β :=
                ⟨hmin' β (List.Mem.head rest) hβ0, fun heq => hβne heq.symm⟩
              have hlt' : zInvPLt hp target (zInvPAdd (zInvPAdd β (zInvPMk 1 0)) γ') :=
                zInvPAdd_lt_add_right hp γ' (zInvPAdd_lt_add_right hp (zInvPMk 1 0) hlt)
              have hqβ0 : evalCut U (f.f qβ) target = 0 := by
                apply Classical.byContradiction
                intro hne
                have hle := hmin_qβ.2 target hne
                exact zInvPLt_irrefl hp (zInvPLt_of_lt_of_le hp hlt' hle)
              have hr0 : evalCut U (f.f qrest) target = 0 := hnot_r (fun h => hnot (List.Mem.tail β h))
              rw [hqβ0, mul_zero, hr0, add_zero]
    rcases hbuild L hnd (fun β _ hne => hmin_p0.2 β hne) with ⟨q, hgq, hfq_ne, _⟩
    rw [hrec] at hgq
    have hker : g.f (P.add q (P.neg (P.act (zInvP_one_pos hp).1 p₀))) = MV.zero := by
      rw [g.map_add, ungrMod_hom_neg, g.map_act, hgq, MV.add_neg_cancel]
    have hPeq : P.act (zInvP_one_pos hp).1 q =
                P.act (zInvP_one_pos hp).1 (P.act (zInvP_one_pos hp).1 p₀) := by
      have h0 := hg.1 _ hker (zInvP_one_pos hp)
      rw [P.act_add, ← ungrMod_neg_one_smul P _, P.act_smul, ungrMod_neg_one_smul P] at h0
      exact ungrMod_eq_of_add_neg_zero P h0
    have hfeq : MU.act (zInvP_one_pos hp).1 (f.f q) =
                MU.act (zInvP_one_pos hp).1 (MU.act (zInvP_one_pos hp).1 (f.f p₀)) := by
      rw [← f.map_act, ← f.map_act, ← f.map_act, hPeq]
    have hne_lhs : evalCut U (MU.act (zInvP_one_pos hp).1 (f.f q)) (zInvPAdd target (zInvPMk 1 0)) ≠ 0 := by
      rw [evalCut_act_add]; exact hfq_ne hbmin_mem
    rw [hfeq, hp₀] at hne_lhs
    have h1 := evalCut_act U (zInvP_one_pos hp).1 (MU.act (zInvP_one_pos hp).1 (MU.act (zInvP_one_pos hp).1 injU1))
      (zInvPAdd target (zInvPMk 1 0))
    rw [evalCut_act_add, evalCut_act, evalCut_act, evalCut_inj] at hne_lhs
    have hbool_eq : zInvPEqBool hp a₀ (zInvPAdd (zInvPAdd target (zInvPNeg (zInvPMk 1 0))) (zInvPNeg (zInvPMk 1 0))) = true := by
      cases hEq : zInvPEqBool hp a₀ (zInvPAdd (zInvPAdd target (zInvPNeg (zInvPMk 1 0))) (zInvPNeg (zInvPMk 1 0)))
      · exfalso; apply hne_lhs; rw [hEq]; rfl
      · rfl
    have heq_a0 := (zInvPEqBool_eq_true_iff hp _ _).1 hbool_eq
    have hγsum : zInvPAdd γ γ' = zInvPZero := by
      have h2 : zInvPAdd (zInvPAdd target (zInvPNeg (zInvPMk 1 0))) (zInvPNeg (zInvPMk 1 0)) =
                zInvPAdd a₀ (zInvPAdd γ γ') := by
        show zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd a₀ (zInvPMk 1 0)) γ) (zInvPMk 1 0)) γ')
               (zInvPNeg (zInvPMk 1 0))) (zInvPNeg (zInvPMk 1 0)) = _
        let one := zInvPMk (p := p) 1 0
        have hstep1 : zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd a₀ one) γ) one) γ') (zInvPNeg one) =
                      zInvPAdd (zInvPAdd (zInvPAdd a₀ one) γ) γ' := by
          rw [zInvPAdd_assoc (zInvPAdd (zInvPAdd a₀ one) γ) one γ',
              zInvPAdd_comm one γ',
              ← zInvPAdd_assoc (zInvPAdd (zInvPAdd a₀ one) γ) γ' one,
              zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
        have hstep2 : zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd a₀ one) γ) γ') (zInvPNeg one) =
                      zInvPAdd a₀ (zInvPAdd γ γ') := by
          rw [zInvPAdd_assoc a₀ one γ, zInvPAdd_comm one γ, ← zInvPAdd_assoc a₀ γ one,
              zInvPAdd_assoc (zInvPAdd a₀ γ) one γ', zInvPAdd_comm one γ',
              ← zInvPAdd_assoc (zInvPAdd a₀ γ) γ' one,
              zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero, zInvPAdd_assoc]
        show zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd (zInvPAdd a₀ one) γ) one) γ') (zInvPNeg one)) (zInvPNeg one) = _
        rw [hstep1, hstep2]
      rw [h2] at heq_a0
      have h3 := congrArg (fun z => zInvPAdd (zInvPNeg a₀) z) heq_a0.symm
      rw [← zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg a₀) a₀, zInvPAdd_neg, zInvPZero_add] at h3
      exact h3
    refine ⟨γ, cut_ext (fun z => ⟨hsub_UV z, fun hzV => ?_⟩)⟩
    rcases V.open_cut z hzV with ⟨z', hz'V, hz'lt⟩
    rcases zInvP_split_pos hp (zInvP_sub_pos hp hz'lt) with ⟨ε₁, ε₂, hε₁, hε₂, hsum⟩
    have hγ'_eq : γ' = zInvPNeg γ := by
      have h := congrArg (fun w => zInvPAdd (zInvPNeg γ) w) hγsum
      rw [← zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPZero_add, zInvPAdd_zero] at h
      exact h
    have hu_mem : U.mem (zInvPAdd z' (zInvPAdd γ' ε₁)) :=
      hsub_VU _ ⟨z', zInvPAdd γ' ε₁, hz'V, zInvPLt_add_right hp hε₁, rfl⟩
    refine ⟨zInvPAdd z' (zInvPAdd γ' ε₁), zInvPAdd γ ε₂, hu_mem, zInvPLt_add_right hp hε₂, ?_⟩
    calc zInvPAdd (zInvPAdd z' (zInvPAdd γ' ε₁)) (zInvPAdd γ ε₂)
        = zInvPAdd z' (zInvPAdd (zInvPAdd γ' γ) (zInvPAdd ε₁ ε₂)) := by
            rw [zInvPAdd_assoc, zInvPAdd_assoc γ', zInvPAdd_comm ε₁ (zInvPAdd γ ε₂),
                zInvPAdd_assoc γ ε₂ ε₁, zInvPAdd_comm ε₂ ε₁, ← zInvPAdd_assoc γ' γ]
      _ = zInvPAdd z' (zInvPAdd z (zInvPNeg z')) := by
            rw [hγ'_eq, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPZero_add, hsum]
      _ = z := by
            rw [zInvPAdd_comm z (zInvPNeg z'), ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
  · rintro ⟨γ, rfl⟩
    let MU := forgetGr (cutGrMod k U)
    let MV := forgetGr (cutGrMod k (cutAdd hp U (principalCut hp γ)))
    have hmem_fwd : ∀ {α : ZInvP p}, U.mem α → (cutAdd hp U (principalCut hp γ)).mem (zInvPAdd α γ) := by
      intro α hα
      rcases U.open_cut α hα with ⟨a', ha', hlt⟩
      have hε := zInvP_sub_pos hp hlt
      refine ⟨a', zInvPAdd γ (zInvPAdd α (zInvPNeg a')), ha', zInvPLt_add_right hp hε, ?_⟩
      rw [zInvPAdd_comm γ, ← zInvPAdd_assoc, zInvPAdd_comm α, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
    have hmem_bwd : ∀ {β : ZInvP p}, (cutAdd hp U (principalCut hp γ)).mem β →
        U.mem (zInvPAdd β (zInvPNeg γ)) := by
      rintro β ⟨a, w, ha, hw, rfl⟩
      have hε : zInvPLt hp zInvPZero (zInvPAdd w (zInvPNeg γ)) := zInvP_sub_pos hp hw
      have hle : zInvPLe hp a (zInvPAdd (zInvPAdd a w) (zInvPNeg γ)) := by
        rw [zInvPAdd_assoc]
        exact zInvPLe_add_right hp hε.1
      exact U.upward a _ ha hle
    let gFn : MU.V → MV.V :=
      Quot.lift (fun x => Quot.mk (GrSumRel _) (shiftRawCut γ hmem_fwd x)) (fun _ _ h => shiftRawCut_wd γ hmem_fwd h)
    let gInvFn : MV.V → MU.V :=
      Quot.lift (fun x => Quot.mk (GrSumRel _) (shiftRawCut (zInvPNeg γ) hmem_bwd x)) (fun _ _ h => shiftRawCut_wd (zInvPNeg γ) hmem_bwd h)
    have hgFn_eval : ∀ (x : MU.V) (β : ZInvP p),
        evalCut (cutAdd hp U (principalCut hp γ)) (gFn x) β = evalCut U x (zInvPAdd β (zInvPNeg γ)) := by
      intro x β
      refine Quot.inductionOn x fun rx => ?_
      induction rx with
      | zero => rfl
      | add u v ihu ihv => exact congrArg₂ (· + ·) ihu ihv
      | neg u ihu => exact congrArg (- ·) ihu
      | smul c u ihu => exact congrArg (c * ·) ihu
      | @inj α a =>
          show (if zInvPEqBool hp (zInvPAdd α γ) β then a.1 else 0) =
               (if zInvPEqBool hp α (zInvPAdd β (zInvPNeg γ)) then a.1 else 0)
          have hiff : zInvPAdd α γ = β ↔ α = zInvPAdd β (zInvPNeg γ) := by
            constructor <;> intro heq
            · rw [← heq, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
            · rw [heq, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPAdd_zero]
          have hbool : zInvPEqBool hp (zInvPAdd α γ) β = zInvPEqBool hp α (zInvPAdd β (zInvPNeg γ)) := by
            cases h1 : zInvPEqBool hp (zInvPAdd α γ) β <;>
            cases h2 : zInvPEqBool hp α (zInvPAdd β (zInvPNeg γ))
            · rfl
            · exfalso
              have h := hiff.2 ((zInvPEqBool_eq_true_iff hp _ _).1 h2)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [h1] at h'; exact Bool.noConfusion h'
            · exfalso
              have h := hiff.1 ((zInvPEqBool_eq_true_iff hp _ _).1 h1)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [h2] at h'; exact Bool.noConfusion h'
            · rfl
          rw [hbool]
    have hgInv_eval : ∀ (y : MV.V) (α : ZInvP p),
        evalCut U (gInvFn y) α = evalCut (cutAdd hp U (principalCut hp γ)) y (zInvPAdd α γ) := by
      intro y α
      refine Quot.inductionOn y fun ry => ?_
      induction ry with
      | zero => rfl
      | add u v ihu ihv => exact congrArg₂ (· + ·) ihu ihv
      | neg u ihu => exact congrArg (- ·) ihu
      | smul c u ihu => exact congrArg (c * ·) ihu
      | @inj β b =>
          show (if zInvPEqBool hp (zInvPAdd β (zInvPNeg γ)) α then b.1 else 0) =
               (if zInvPEqBool hp β (zInvPAdd α γ) then b.1 else 0)
          have hiff : zInvPAdd β (zInvPNeg γ) = α ↔ β = zInvPAdd α γ := by
            constructor <;> intro heq
            · rw [← heq, zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPAdd_zero]
            · rw [heq, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero]
          have hbool : zInvPEqBool hp (zInvPAdd β (zInvPNeg γ)) α = zInvPEqBool hp β (zInvPAdd α γ) := by
            cases h1 : zInvPEqBool hp (zInvPAdd β (zInvPNeg γ)) α <;>
            cases h2 : zInvPEqBool hp β (zInvPAdd α γ)
            · rfl
            · exfalso
              have h := hiff.2 ((zInvPEqBool_eq_true_iff hp _ _).1 h2)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [h1] at h'; exact Bool.noConfusion h'
            · exfalso
              have h := hiff.1 ((zInvPEqBool_eq_true_iff hp _ _).1 h1)
              have h' := (zInvPEqBool_eq_true_iff hp _ _).2 h
              rw [h2] at h'; exact Bool.noConfusion h'
            · rfl
          rw [hbool]
    let gHom' : UngrModHom MU MV :=
      { f := gFn
        map_add := fun x y => Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
        map_smul := fun c x => Quot.inductionOn x fun _ => rfl
        map_act := fun {δ} hδ x => by
          apply ungrMod_eq_of_add_neg_zero MV
          apply eq_zero_of_evalCut_zero (cutAdd hp U (principalCut hp γ))
          intro β
          rw [evalCut_add, evalCut_neg, hgFn_eval, evalCut_act, evalCut_act, hgFn_eval,
              zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) (zInvPNeg δ), ← zInvPAdd_assoc, add_neg_cancel] }
    have hright_inv : ∀ y : MV.V, gHom'.f (gInvFn y) = y := by
      intro y
      apply ungrMod_eq_of_add_neg_zero MV
      apply eq_zero_of_evalCut_zero (cutAdd hp U (principalCut hp γ))
      intro β
      rw [evalCut_add, evalCut_neg, hgFn_eval, hgInv_eval,
          zInvPAdd_assoc, zInvPAdd_comm (zInvPNeg γ) γ, zInvPAdd_neg, zInvPAdd_zero, add_neg_cancel]
    let idU : UngrModHom MU MU :=
      { f := fun x => x
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl
        map_act := fun _ _ => rfl }
    refine ⟨MU, idU, gHom', ?_, ?_⟩
    · refine ⟨fun x hx {ε} hε => by have hx0 : x = MU.zero := hx; rw [hx0]; exact ungrMod_act_zero_el MU hε.1,
              fun y {ε} hε => ⟨MU.act hε.1 y, rfl⟩⟩
    · refine ⟨fun x hx {ε} hε => ?_, fun y {ε} hε => ?_⟩
      · have hx0 : x = MU.zero := by
          apply eq_zero_of_evalCut_zero U
          intro α
          have h := congrArg (fun v => evalCut (cutAdd hp U (principalCut hp γ)) v (zInvPAdd α γ)) hx
          rw [hgFn_eval, zInvPAdd_assoc, zInvPAdd_neg, zInvPAdd_zero] at h
          exact h
        rw [hx0]; exact ungrMod_act_zero_el MU hε.1
      · refine ⟨MU.act hε.1 (gInvFn y), ?_⟩
        rw [gHom'.map_act, hright_inv]

/-! ### Section 5: Unbounded derived graded Picard group (`ℤ × ℝ ↪ Pic(D(Mod^a_gr(R, I)))`) -/

private def CohomSupport {k : Type} [Field k] {p : Nat} {hp : 2 ≤ p}
    (C : GrComplex k hp) (m : Int) (γ : ZInvP p) : Prop :=
  ∀ {δ : ZInvP p}, zInvPLt hp zInvPZero δ →
    ∃ x : (C.obj (m + 1)).V (zInvPAdd γ δ),
      (C.d (m + 1)).f x = (C.obj (m + 1 + 1)).zero ∧
      ∀ {ε : ZInvP p} (hε : zInvPLt hp zInvPZero ε)
        (z : (C.obj m).V (zInvPAdd (zInvPAdd γ δ) ε)),
        (C.d m).f z ≠ (C.obj (m + 1)).act hε.1 x

private lemma cohomSupport_of_isAlmostQuasiIso {k : Type} [Field k]
    {p : Nat} {hp : 2 ≤ p} {C D : GrComplex k hp}
    (φ : GrComplexHom C D) (hφ : IsAlmostQuasiIso φ) (m : Int) (γ : ZInvP p) :
    CohomSupport C m γ ↔ CohomSupport D m γ := by
  constructor
  · intro hC δ hδ
    rcases hC hδ with ⟨x, hdx, hnb⟩
    refine ⟨(φ.f (m + 1)).f x, ?_, ?_⟩
    · rw [φ.comm, hdx, grMod_hom_zero]
    · intro ε hε w hw
      have hact_dx : (C.d (m + 1)).f ((C.obj (m + 1)).act hε.1 x) = (C.obj (m + 1 + 1)).zero := by
        rw [(C.d (m + 1)).map_act, hdx, grMod_act_zero_el]
      have hw' : (D.d m).f w = (φ.f (m + 1)).f ((C.obj (m + 1)).act hε.1 x) := by
        rw [(φ.f (m + 1)).map_act]; exact hw
      rcases hφ.1 m ((C.obj (m + 1)).act hε.1 x) hact_dx ⟨w, hw'⟩ hε with ⟨z, hz⟩
      have h2ε : zInvPLt hp zInvPZero (zInvPAdd ε ε) :=
        zInvPLt_trans hp hε (zInvPLt_add_right hp hε)
      have hz' : (C.d m).f (zInvPAdd_assoc (zInvPAdd γ δ) ε ε ▸ z) =
                 (C.obj (m + 1)).act h2ε.1 x := by
        rw [grMod_hom_cast, hz]
        exact (C.obj (m + 1)).act_comp hε.1 hε.1 h2ε.1 x (zInvPAdd_assoc (zInvPAdd γ δ) ε ε)
      exact hnb h2ε (zInvPAdd_assoc (zInvPAdd γ δ) ε ε ▸ z) hz'
  · intro hD δ hδ
    rcases zInvP_split_pos hp hδ with ⟨δ₁, δ₂, hδ₁, hδ₂, hsum⟩
    rcases hD hδ₁ with ⟨y, hdy, hnb⟩
    rcases hφ.2 m y hdy hδ₂ with ⟨x, w, hdx, hxw⟩
    have heq : zInvPAdd (zInvPAdd γ δ₁) δ₂ = zInvPAdd γ δ := by
      rw [zInvPAdd_assoc, hsum]
    refine ⟨heq ▸ x, by rw [grMod_hom_cast, hdx]; exact grMod_cast_zero _ heq, ?_⟩
    intro ε hε z hz
    have hcast_z : (C.d m).f (congrArg (fun g => zInvPAdd g ε) heq.symm ▸ z) =
                   (C.obj (m + 1)).act hε.1 x := by
      rw [grMod_hom_cast, hz, grMod_act_cast (C.obj (m + 1)) heq hε.1, grMod_cast_merge]
    let z₀ := congrArg (fun g => zInvPAdd g ε) heq.symm ▸ z
    have hD_bd : (D.d m).f ((D.obj m).add ((φ.f m).f z₀) ((D.obj m).act hε.1 w)) =
                 (D.obj (m + 1)).act hε.1 ((D.obj (m + 1)).act hδ₂.1 y) := by
      rw [(D.d m).map_add, φ.comm, hcast_z, (D.d m).map_act, (φ.f (m + 1)).map_act,
          ← (D.obj (m + 1)).act_add, hxw]
    have hδ₂ε : zInvPLt hp zInvPZero (zInvPAdd δ₂ ε) :=
      zInvPLt_trans hp hδ₂ (zInvPLt_add_right hp hε)
    have hfinal : (D.d m).f (zInvPAdd_assoc (zInvPAdd γ δ₁) δ₂ ε ▸
                    (D.obj m).add ((φ.f m).f z₀) ((D.obj m).act hε.1 w)) =
                  (D.obj (m + 1)).act hδ₂ε.1 y := by
      rw [grMod_hom_cast, hD_bd]
      exact (D.obj (m + 1)).act_comp hδ₂.1 hε.1 hδ₂ε.1 y (zInvPAdd_assoc (zInvPAdd γ δ₁) δ₂ ε)
    exact hnb hδ₂ε _ hfinal

private lemma cohomSupport_of_grAlmostQuasiIso {k : Type} [Field k]
    {p : Nat} {hp : 2 ≤ p} {C D : GrComplex k hp}
    (h : GrAlmostQuasiIso C D) (m : Int) (γ : ZInvP p) :
    CohomSupport C m γ ↔ CohomSupport D m γ := by
  induction h with
  | refl _ => exact Iff.rfl
  | fwd φ hφ => exact cohomSupport_of_isAlmostQuasiIso φ hφ m γ
  | bwd φ hφ => exact (cohomSupport_of_isAlmostQuasiIso φ hφ m γ).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma cohomSupport_shiftCutComplex {k : Type} [Field k] [DecidableEq k]
    {p : Nat} {hp : 2 ≤ p} (n : Int) (U : Cut hp) (m : Int) (γ : ZInvP p) :
    CohomSupport (shiftCutComplex k n U) m γ ↔
    m + 1 = n ∧ ∀ δ : ZInvP p, zInvPLt hp zInvPZero δ → U.mem (zInvPAdd γ δ) := by
  constructor
  · intro hS
    by_cases hmn : m + 1 = n
    · subst hmn
      refine ⟨rfl, fun δ hδ => ?_⟩
      rcases hS hδ with ⟨x, _, hnb⟩
      have hobj : (shiftCutComplex k (m + 1) U).obj (m + 1) = cutGrMod k U := if_pos rfl
      have hx_ne : x ≠ ((shiftCutComplex k (m + 1) U).obj (m + 1)).zero := by
        intro hx0
        have hact0 : ((shiftCutComplex k (m + 1) U).obj (m + 1)).act (zInvP_one_pos hp).1 x =
                     ((shiftCutComplex k (m + 1) U).obj (m + 1)).zero := by
          rw [hx0, grMod_act_zero_el]
        exact hnb (zInvP_one_pos hp) ((shiftCutComplex k (m + 1) U).obj m).zero hact0.symm
      have hmem_of_ne : ∀ (M : GrMod k hp) (hM : M = cutGrMod k U) (y : M.V (zInvPAdd γ δ)),
          y ≠ M.zero → U.mem (zInvPAdd γ δ) := by
        intro M hM y hy; subst hM; exact y.2 (fun h0 => hy (Subtype.ext h0))
      exact hmem_of_ne _ hobj x hx_ne
    · exfalso
      rcases hS (zInvP_one_pos hp) with ⟨x, _, hnb⟩
      have hobj : (shiftCutComplex k n U).obj (m + 1) = zeroGrMod k hp := if_neg hmn
      have htriv : ∀ (M : GrMod k hp) (hM : M = zeroGrMod k hp) (a b : M.V (zInvPAdd (zInvPAdd γ (zInvPMk 1 0)) (zInvPMk 1 0))),
          a = b := by
        intro M hM a b; subst hM; rfl
      exact hnb (zInvP_one_pos hp) ((shiftCutComplex k n U).obj m).zero
        (htriv _ hobj _ _)
  · rintro ⟨hmn, hmem⟩ δ hδ
    have hU : U.mem (zInvPAdd γ δ) := hmem δ hδ
    dsimp only [shiftCutComplex]
    rw [if_pos hmn]
    refine ⟨cutEl U (1 : k) hU, ?_, fun {ε} _hε _ h0 => ?_⟩
    · rfl
    · have h1 : (0 : k) = (1 : k) := congrArg (fun v => v.1) h0
      exact field_one_ne_zero h1.symm

private lemma derived_almostQuasiIso_iff {k : Type} [Field k] [DecidableEq k]
    {p : Nat} (hp : 2 ≤ p) (n m : Int) (U V : Cut hp) :
    GrAlmostQuasiIso (shiftCutComplex k n U) (shiftCutComplex k m V) ↔
    n = m ∧ U = V := by
  constructor
  · intro hq
    have hsupp := cohomSupport_of_grAlmostQuasiIso hq
    rcases U.nonempty with ⟨a₀, ha₀⟩
    have hU0 : CohomSupport (shiftCutComplex k n U) (n - 1) a₀ := by
      rw [cohomSupport_shiftCutComplex]
      refine ⟨by omega, fun δ hδ => U.upward a₀ (zInvPAdd a₀ δ) ha₀ (zInvPLe_add_right hp hδ.1)⟩
    have hV0 : CohomSupport (shiftCutComplex k m V) (n - 1) a₀ := (hsupp (n - 1) a₀).1 hU0
    rw [cohomSupport_shiftCutComplex] at hV0
    have hnm : n = m := by omega
    refine ⟨hnm, cut_ext (fun a => ⟨fun haU => ?_, fun haV => ?_⟩)⟩
    · rcases U.open_cut a haU with ⟨a', ha'U, hlt⟩
      have hU' : CohomSupport (shiftCutComplex k n U) (n - 1) a' := by
        rw [cohomSupport_shiftCutComplex]
        refine ⟨by omega, fun δ hδ => U.upward a' (zInvPAdd a' δ) ha'U (zInvPLe_add_right hp hδ.1)⟩
      have hV' : CohomSupport (shiftCutComplex k m V) (n - 1) a' := (hsupp (n - 1) a').1 hU'
      rw [cohomSupport_shiftCutComplex] at hV'
      have hmem := hV'.2 (zInvPAdd a (zInvPNeg a')) (zInvP_sub_pos hp hlt)
      have heq : zInvPAdd a' (zInvPAdd a (zInvPNeg a')) = a := by
        rw [zInvPAdd_comm a, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
      exact heq ▸ hmem
    · rcases V.open_cut a haV with ⟨a', ha'V, hlt⟩
      have hV' : CohomSupport (shiftCutComplex k m V) (m - 1) a' := by
        rw [cohomSupport_shiftCutComplex]
        refine ⟨by omega, fun δ hδ => V.upward a' (zInvPAdd a' δ) ha'V (zInvPLe_add_right hp hδ.1)⟩
      have hU' : CohomSupport (shiftCutComplex k n U) (m - 1) a' := (hsupp (m - 1) a').2 hV'
      rw [cohomSupport_shiftCutComplex] at hU'
      have hmem := hU'.2 (zInvPAdd a (zInvPNeg a')) (zInvP_sub_pos hp hlt)
      have heq : zInvPAdd a' (zInvPAdd a (zInvPNeg a')) = a := by
        rw [zInvPAdd_comm a, ← zInvPAdd_assoc, zInvPAdd_neg, zInvPZero_add]
      exact heq ▸ hmem
  · rintro ⟨rfl, rfl⟩
    exact GrAlmostQuasiIso.refl _

/-! ### Main Theorem -/

private theorem main_proof : ∀ (k : Type) [Field k] [DecidableEq k] (p : Nat) (hp : 2 ≤ p),
    (∀ U V W : Cut hp, cutAdd hp (cutAdd hp U V) W = cutAdd hp U (cutAdd hp V W)) ∧
    (∀ U V : Cut hp, cutAdd hp U V = cutAdd hp V U) ∧
    (∀ U : Cut hp, cutAdd hp (cutZero hp) U = U) ∧
    (∀ U : Cut hp, cutAdd hp U (cutNeg hp U) = cutZero hp) ∧
    (∀ α β : ZInvP p, cutAdd hp (principalCut hp α) (principalCut hp β) =
      principalCut hp (zInvPAdd α β)) ∧
    (∀ α β : ZInvP p, principalCut hp α = principalCut hp β → α = β) ∧
    Nonempty (GrModIso (grTensor (idealGrMod k hp) (idealGrMod k hp)) (idealGrMod k hp)) ∧
    GrAlmostIso (idealGrMod k hp) (unitGrMod k hp) ∧
    (∀ U V : Cut hp,
      GrAlmostIso (grTensor (cutGrMod k U) (cutGrMod k V)) (cutGrMod k (cutAdd hp U V))) ∧
    (∀ U : Cut hp, IsGrAlmostInvertible (cutGrMod k U)) ∧
    (∀ U V : Cut hp, GrAlmostIso (cutGrMod k U) (cutGrMod k V) ↔ U = V) ∧
    (∀ L : GrMod k hp, IsGrAlmostInvertible L →
      ∃ U : Cut hp, GrAlmostIso L (cutGrMod k U) ∧
        ∀ V : Cut hp, GrAlmostIso L (cutGrMod k V) → V = U) ∧
    (∀ U V : Cut hp,
      UngrAlmostIso (forgetGr (cutGrMod k U)) (forgetGr (cutGrMod k V)) ↔
      ∃ γ : ZInvP p, cutAdd hp U (principalCut hp γ) = V) ∧
    (∀ (n m : Int) (U V : Cut hp),
      GrAlmostQuasiIso (shiftCutComplex k n U) (shiftCutComplex k m V) ↔
      n = m ∧ U = V) := by
  intro k _ _ p hp
  refine ⟨cutAdd_assoc_thm hp, cutAdd_comm_thm hp, cutZero_add_thm hp, cutAdd_neg_cancel_thm hp,
    principalCut_add_thm hp, principalCut_inj_thm hp, ideal_tensor_ideal_iso k hp,
    ideal_almost_iso_unit k hp,
    fun U V => cutTensor_almost_iso k U V,
    fun U => cut_isGrAlmostInvertible k U,
    fun U V => cut_almostIso_iff k U V,
    fun L hL => invertible_eq_cut L hL,
    fun U V => ungr_almostIso_iff hp U V,
    fun n m U V => derived_almostQuasiIso_iff hp n m U V⟩

end OMA.P_mo_471751

theorem OMA.solution : type_of% @OMA.S_mo_471751.main :=
  OMA.P_mo_471751.main_proof
