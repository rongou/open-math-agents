import OMAStatements.S_mo_479359
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_479359

theorem filt_le {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop} (hF : MultDescFilt gR gM F) :
    ∀ d p n (x : M n), F (p + d) n x → F p n x := by
  intro d
  induction d with
  | zero => intro p n x h; exact h
  | succ d ih =>
    intro p n x h
    exact ih p n x (hF.desc (p + d) n h)

theorem filt_mono {R M : Nat → Type} {gR : GrRing R} {gM : GrMod gR M}
    {F : Nat → ∀ n, M n → Prop} (hF : MultDescFilt gR gM F) {p p' n : Nat} (x : M n)
    (hle : p' ≤ p) (h : F p n x) : F p' n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact filt_le hF d p' n x h

theorem cast_add_neg {M : Nat → Type} (A : GrAb M) {a b : Nat} (e : a = b) (u v : M a) :
    A.add (e ▸ u) (A.neg (e ▸ v)) = e ▸ (A.add u (A.neg v)) := by
  subst e; rfl

theorem cast_filt {M : Nat → Type} (F : Nat → ∀ n, M n → Prop) (P : Nat) {a b : Nat}
    (e : a = b) (u : M a) (h : F P a u) : F P b (e ▸ u) := by
  subst e; exact h

theorem part1 : ∀ (R M : Nat → Type) (gR : GrRing R) (gM : GrMod gR M)
        (F : Nat → ∀ n, M n → Prop),
      MultDescFilt gR gM F →
      (∀ q n x, rowFilt F q n x → rowFilt F (q + 1) n x) ∧
      (∀ q n, rowFilt F q n (gM.ab.zero n)) ∧
      (∀ q n x y, rowFilt F q n x → rowFilt F q n y → rowFilt F q n (gM.ab.add x y)) ∧
      (∀ q k n (r : R k) x, rowFilt F q n x → rowFilt F q (k + n) (gM.smul r x)) ∧
      (∀ p q (x : M (p + q)),
        (rowFilt F q (p + q) x ↔ F p (p + q) x) ∧
        (1 ≤ q → (rowFilt F (q - 1) (p + q) x ↔ F (p + 1) (p + q) x))) ∧
      (∀ k p q (r : R k) (x y : M (p + q)),
        GrEquiv gR gM F p q x y →
        GrEquiv gR gM F (k + p) q
          (Nat.add_assoc k p q ▸ gM.smul r x)
          (Nat.add_assoc k p q ▸ gM.smul r y)) ∧
      (∀ n (a : M n), RowNonTorsion gR gM F n a → ModNonTorsion gR gM n a) := by
  intro R M gR gM F hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q n x h
    exact filt_mono hF x (by omega) h
  · intro q n; exact hF.zero_mem _ _
  · intro q n x y hx hy; exact hF.add_mem _ _ hx hy
  · intro q k n r x h
    have := hF.mult k (n - q) n r h
    exact filt_mono hF _ (by omega) this
  · intro p q x
    constructor
    · unfold rowFilt; rw [Nat.add_sub_cancel]
    · intro hq; unfold rowFilt
      have : p + q - (q - 1) = p + 1 := by omega
      rw [this]
  · intro k p q r x y h
    unfold GrEquiv at h ⊢
    have h2 := hF.mult k (p + 1) (p + q) r h
    rw [gM.smul_add, gM.smul_neg] at h2
    rw [cast_add_neg]
    have h3 := cast_filt F (k + (p + 1)) (Nat.add_assoc k p q).symm _ h2
    exact h3
  · intro n a h k r hr heq
    apply h k r hr
    rw [heq]; exact hF.zero_mem _ _

theorem part2 : ∀ (R H B : Nat → Type) (gR : GrRing R) (gH : GrRing H) (gB : GrRing B)
        (piStar : ∀ {n}, R n → H n) (iStar : ∀ {n}, H n → B n),
      (∀ {p q} (x : H p) (y : H q), iStar (gH.mul x y) = gB.mul (iStar x) (iStar y)) →
      (∀ {k} (r : R k), 1 ≤ k → iStar (piStar r) = gB.ab.zero k) →
      (∀ {k n} (r : R k) (a : H n), 1 ≤ k →
        iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n)) ∧
      (∀ (gBMod : GrMod gR B) (k n : Nat) (r : R k) (a : H n),
        1 ≤ k → gBMod.smul r (iStar a) ≠ gB.ab.zero (k + n) →
        ¬ (∀ {k' n'} (r' : R k') (x : H n'),
            iStar (gH.mul (piStar r') x) = gBMod.smul r' (iStar x))) := by
  intro R H B gR gH gB piStar iStar hmul hzero
  have key : ∀ {k n} (r : R k) (a : H n), 1 ≤ k →
      iStar (gH.mul (piStar r) a) = gB.ab.zero (k + n) := by
    intro k n r a hk
    rw [hmul, hzero r hk, gB.zero_mul]
  refine ⟨key, ?_⟩
  intro gBMod k n r a hk hne hlin
  apply hne
  rw [← hlin r a]
  exact key r a hk

theorem part3_gen (R : Nat → Type) (gR : GrRing R) (E : Nat → Nat → Nat → Type)
    (S : SpecSeqData R gR E) (n : Nat) (b : E 2 0 n)
    (hrow : ∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0)
    (hb : b ≠ (S.ab 2 0 n).zero 0) (k : Nat) (c : R k) (hc : c ≠ gR.ab.zero k) :
    ∀ (r : Nat), 2 ≤ r → S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0 := by
  intro r hr
  rw [← S.proj_smul]
  have hx := S.e2_free k n c b hc hb
  induction r, hr using Nat.le_induction with
  | base => rw [S.proj_two]; exact hx
  | succ r hr ih =>
    intro h
    rcases (S.proj_succ_zero_iff r (k + 0) n (S.smul c b) hr).1 h with h1 | h1
    · exact ih h1
    · exact ih (hrow r (k + 0) _ hr h1)

theorem part3 : ∀ (R : Nat → Type) (gR : GrRing R) (E : Nat → Nat → Nat → Type)
        (S : SpecSeqData R gR E),
      (∀ (n : Nat) (b : E 2 0 n),
        (∀ q, n < q → ∀ p' (y : E 2 p' q), y = (S.ab 2 p' q).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : Nat), 2 ≤ r →
        ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0) ∧
      (∀ (n : Nat) (b : E 2 0 n),
        (∀ r p (x : E r p n), 2 ≤ r → S.imD r p n x → x = (S.ab r p n).zero 0) →
        b ≠ (S.ab 2 0 n).zero 0 →
        ∀ (r : Nat), 2 ≤ r →
        ∀ (k : Nat) (c : R k), c ≠ gR.ab.zero k →
          S.smul c (S.proj r 0 n b) ≠ (S.ab r (k + 0) n).zero 0) := by
  intro R gR E S
  refine ⟨?_, ?_⟩
  · intro n b htop hb r hr k c hc
    apply part3_gen R gR E S n b _ hb k c hc r hr
    intro r' p x hr' hx
    apply S.imD_vanish_of_row_zero r' p n x hr' _ hx
    exact S.row_zero_prop r' (n + r' - 1) hr' (htop _ (by omega))
  · intro n b hrow hb r hr k c hc
    exact part3_gen R gR E S n b hrow hb k c hc r hr

theorem borel_ext {n : Nat} (x y : BorelCochain n) (h0 : x.c0 = y.c0) (h2 : x.c2 = y.c2)
    (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp only at h0 h2 h3; subst h0 h2 h3; rfl

theorem borel_cast_c0 {a b : Nat} (e : a = b) (x : BorelCochain a) : (e ▸ x).c0 = x.c0 := by
  subst e; rfl

theorem borel_cast_c2 {a b : Nat} (e : a = b) (x : BorelCochain a) : (e ▸ x).c2 = x.c2 := by
  subst e; rfl

theorem borel_cast_c3 {a b : Nat} (e : a = b) (x : BorelCochain a) : (e ▸ x).c3 = x.c3 := by
  subst e; rfl

theorem part4 : (polyGenT ≠ polyTRing.ab.zero 2 ∧
      (∀ n (x : BorelCochain n), borelD (n + 1) (borelD n x) = borelAb.zero (n + 2)) ∧
      (∀ k n (r : PolyT k) (x : BorelCochain n),
        borelD (k + n) (borelMod.smul r x) =
          (Nat.add_assoc k n 1).symm ▸ borelMod.smul r (borelD n x)) ∧
      (∀ n (r : PolyT n), borelD n (borelPi n r) = borelAb.zero (n + 1)) ∧
      (∀ n (r : PolyT n), r ≠ polyTRing.ab.zero n → ¬ IsBorelCoboundary n (borelPi n r)) ∧
      (borelD 2 borelClassA = borelAb.zero 3 ∧
        borelFiberI2 borelClassA = 1 ∧
        ¬ IsBorelCoboundary 2 borelClassA) ∧
      IsBorelCoboundary 4 (borelMod.smul polyGenT borelClassA)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have := congrArg PolyT.val h
    simp [polyGenT, polyTRing, polyTAb] at this
  · intro n x; rfl
  · intro k n r x
    change _ = borelMod.smul r (borelD n x)
    apply borel_ext <;> simp [borelD, borelMod]
  · intro n r; rfl
  · intro n r hr hcob
    cases n with
    | zero => exact hcob
    | succ m =>
      obtain ⟨y, hy⟩ := hcob
      have h0 := congrArg BorelCochain.c0 hy
      simp [borelD, borelPi] at h0
      apply hr
      cases r with
      | mk v hv =>
        simp only at h0
        subst h0
        rfl
  · rfl
  · rfl
  · rintro ⟨y, hy⟩
    have h2 := congrArg BorelCochain.c2 hy
    simp [borelD, borelClassA] at h2
    have := y.hc3 (Or.inr (by decide))
    omega
  · refine ⟨⟨0, 0, 1, fun _ => rfl, fun _ => rfl, fun h => absurd h (by decide)⟩, ?_⟩
    apply borel_ext <;> simp [borelD, borelMod, polyGenT, borelClassA]

end OMA.S_mo_479359

theorem OMA.solution : type_of% @OMA.S_mo_479359.main :=
  ⟨OMA.S_mo_479359.part1, OMA.S_mo_479359.part2, OMA.S_mo_479359.part3, OMA.S_mo_479359.part4⟩
