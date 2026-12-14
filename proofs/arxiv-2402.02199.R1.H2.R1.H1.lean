import OMAReductions.R_arxiv_2402_02199_R1_H2_R1
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! The exact upper bounds n(2,3) ≤ 6 and n(2,4) ≤ 9 for pairwise 2-neighborly
box families, checked by the kernel from branch-and-colour certificates.

A word over {0, 1, joker} of length D is coded as a base-3 number (digit 0 for the
joker, 1 and 2 for the two bits). Two codes are compatible when they conflict in one
or two digits. A certificate is a tree. A leaf colours the remaining candidate codes
with fewer colours than the family size asked for, and equal colours are never
compatible, so a compatible family takes at most one code per colour. An inner node
splits on one code: families through it, and families that avoid it. The checker
`chk` is proved sound (`chk_sound`), and `decide +kernel` evaluates it on the two
certificates (`cert3`: 6 splits, `cert4`: 84 splits). -/
namespace OMA.NeighborlySearch
open OMA.S_arxiv_2402_02199

/-- Number of conflicting digits of two base-3 codes of length `D`
(digit 0 is the joker, digits 1 and 2 are the two bits). -/
def cf : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | D + 1, a, b => (a % 3) * (b % 3) % 4 / 2 + cf D (a / 3) (b / 3)

/-- Conflict indicator of the lowest digits, written with the bare arithmetic
functions so that the kernel evaluates it in a few steps. -/
def c1 (a b : ℕ) : ℕ := Nat.div (Nat.mod (Nat.mul (Nat.mod a 3) (Nat.mod b 3)) 4) 2

def f1 (a b : ℕ) : ℕ := c1 a b
def f2 (a b : ℕ) : ℕ := Nat.add (c1 a b) (f1 (Nat.div a 3) (Nat.div b 3))
def f3 (a b : ℕ) : ℕ := Nat.add (c1 a b) (f2 (Nat.div a 3) (Nat.div b 3))
def f4 (a b : ℕ) : ℕ := Nat.add (c1 a b) (f3 (Nat.div a 3) (Nat.div b 3))

theorem f1_eq (a b : ℕ) : cf 1 a b = f1 a b := rfl
theorem f2_eq (a b : ℕ) : cf 2 a b = f2 a b := by
  show (a % 3) * (b % 3) % 4 / 2 + cf 1 (a / 3) (b / 3) = _
  rw [f1_eq]; rfl
theorem f3_eq (a b : ℕ) : cf 3 a b = f3 a b := by
  show (a % 3) * (b % 3) % 4 / 2 + cf 2 (a / 3) (b / 3) = _
  rw [f2_eq]; rfl
theorem f4_eq (a b : ℕ) : cf 4 a b = f4 a b := by
  show (a % 3) * (b % 3) % 4 / 2 + cf 3 (a / 3) (b / 3) = _
  rw [f3_eq]; rfl

/-- Two codes are compatible when they conflict in one or two digits. -/
def adf (f : ℕ → ℕ → ℕ) (a b : ℕ) : Bool := Nat.beq (Nat.div (Nat.add (f a b) 1) 2) 1

/-- A branch-and-colour certificate that a list of codes has no large compatible family.
`col cs` colours the current list (in order) so that equal colours are incompatible.
`br v c1 c2` splits on the code `v`: `c1` handles families through `v`, `c2` the others. -/
inductive Cert where
  | col : List ℕ → Cert
  | br : ℕ → Cert → Cert → Cert

/-- Among (code, colour) pairs, equal colours are never compatible (earlier against later). -/
def pw (r : ℕ → ℕ → Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: l => l.all (fun q => !(Nat.beq p.2 q.2) || !(r p.1 q.1)) && pw r l

/-- `chk r c L k` is true only if `L` has no `k` pairwise compatible members. -/
def chk (r : ℕ → ℕ → Bool) : Cert → List ℕ → ℕ → Bool
  | .col cs, L, k =>
    Nat.blt 0 k && (Nat.ble L.length cs.length &&
      (cs.all (fun c => Nat.blt (c + 1) k) && pw r (L.zip cs)))
  | .br v c1 c2, L, k =>
    match k with
    | 0 => false
    | k' + 1 =>
      chk r c1 (L.filter (r v)) k' && chk r c2 (L.filter (fun x => !(Nat.beq x v))) (k' + 1)

theorem pw_mem (r : ℕ → ℕ → Bool) : ∀ (l : List (ℕ × ℕ)), pw r l = true →
    ∀ p ∈ l, ∀ q ∈ l, p ≠ q → p.2 = q.2 → (r p.1 q.1 = false ∨ r q.1 p.1 = false)
  | [], _, p, hp, _, _, _, _ => by simp at hp
  | a :: l, h, p, hp, q, hq, hne, heq => by
    simp only [pw, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    rw [List.mem_cons] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact absurd (hp.trans hq.symm) hne
    · subst hp
      rcases h1 q hq with hb | hr
      · rw [heq, Nat.beq_refl] at hb
        exact Bool.noConfusion hb
      · exact Or.inl hr
    · subst hq
      rcases h1 p hp with hb | hr
      · rw [heq, Nat.beq_refl] at hb
        exact Bool.noConfusion hb
      · exact Or.inr hr
    · exact pw_mem r l h2 p hp q hq hne heq

theorem chk_sound (r : ℕ → ℕ → Bool) : ∀ (c : Cert) (L : List ℕ) (k : ℕ), chk r c L k = true →
    ∀ T : Finset ℕ, (∀ x ∈ T, x ∈ L) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → r x y = true) → T.card < k := by
  intro c
  induction c with
  | col cs =>
    intro L k h T hT hc
    simp only [chk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hk, hlen, hcol, hpw⟩ := h
    have hk' : 0 < k := Nat.blt_eq.mp hk
    have hlen' : L.length ≤ cs.length := Nat.ble_eq.mp hlen
    have hle : T.card ≤ (Finset.range (k - 1)).card := by
      refine Finset.card_le_card_of_forall_subsingleton (fun x c => (x, c) ∈ L.zip cs) ?_ ?_
      · intro x hx
        have hxL : x ∈ (L.zip cs).map Prod.fst := by
          rw [List.map_fst_zip hlen']
          exact hT x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hxL
        refine ⟨p.2, ?_, hp⟩
        have hc2 := hcol p.2 (List.of_mem_zip hp).2
        have hc3 : p.2 + 1 < k := Nat.blt_eq.mp hc2
        exact Finset.mem_range.mpr (by omega)
      · intro c _ x hx y hy
        by_contra hne
        have hx' : x ∈ T ∧ (x, c) ∈ L.zip cs := by simpa using hx
        have hy' : y ∈ T ∧ (y, c) ∈ L.zip cs := by simpa using hy
        have hpair : (x, c) ≠ (y, c) := fun e => hne (congrArg Prod.fst e)
        rcases pw_mem r _ hpw (x, c) hx'.2 (y, c) hy'.2 hpair rfl with hf | hf
        · rw [hc x hx'.1 y hy'.1 hne] at hf
          exact Bool.noConfusion hf
        · rw [hc y hy'.1 x hx'.1 (Ne.symm hne)] at hf
          exact Bool.noConfusion hf
    rw [Finset.card_range] at hle
    omega
  | br v c1 c2 ih1 ih2 =>
    intro L k h T hT hc
    cases k with
    | zero => simp [chk] at h
    | succ k' =>
      simp only [chk, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      by_cases hv : v ∈ T
      · have hsub : ∀ x ∈ T.erase v, x ∈ L.filter (r v) := by
          intro x hx
          obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
          exact List.mem_filter.mpr ⟨hT x hxT, hc v hv x hxT (Ne.symm hne)⟩
        have hc' : ∀ x ∈ T.erase v, ∀ y ∈ T.erase v, x ≠ y → r x y = true :=
          fun x hx y hy hxy =>
            hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
        have hcard := ih1 _ _ h1 (T.erase v) hsub hc'
        have hadd := Finset.card_erase_add_one hv
        omega
      · refine ih2 _ _ h2 T (fun x hx => ?_) hc
        refine List.mem_filter.mpr ⟨hT x hx, ?_⟩
        have hxv : x ≠ v := fun e => hv (e ▸ hx)
        cases hb : Nat.beq x v with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hxv

/-- Digit of a symbol: joker 0, bit false 1, bit true 2. -/
def sym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Base-3 code of a word. -/
def enc : (D : ℕ) → (Fin D → Option Bool) → ℕ
  | 0, _ => 0
  | D + 1, u => sym (u 0) + 3 * enc D (fun i => u i.succ)

theorem sym_le (x : Option Bool) : sym x ≤ 2 := by
  rcases x with _ | _ | _ <;> simp [sym]

theorem enc_lt : ∀ (D : ℕ) (u : Fin D → Option Bool), enc D u < 3 ^ D
  | 0, u => by simp [enc]
  | D + 1, u => by
    have h1 := enc_lt D (fun i => u i.succ)
    have h2 := sym_le (u 0)
    simp only [enc, pow_succ]
    omega

theorem conflict_sym (x y : Option Bool) :
    sym x * sym y % 4 / 2 =
      if (x = some false ∧ y = some true) ∨ (x = some true ∧ y = some false) then 1 else 0 := by
  rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> simp [sym]

theorem distance_eq_cf : ∀ (D : ℕ) (u v : Word D), distance u v = cf D (enc D u) (enc D v)
  | 0, u, v => by simp [distance, cf]
  | D + 1, u, v => by
    have ih := distance_eq_cf D (fun i => u i.succ) (fun i => v i.succ)
    have hu := sym_le (u 0)
    have hv := sym_le (v 0)
    have e1 : enc (D + 1) u % 3 = sym (u 0) := by simp only [enc]; omega
    have e2 : enc (D + 1) u / 3 = enc D (fun i => u i.succ) := by simp only [enc]; omega
    have e3 : enc (D + 1) v % 3 = sym (v 0) := by simp only [enc]; omega
    have e4 : enc (D + 1) v / 3 = enc D (fun i => v i.succ) := by simp only [enc]; omega
    rw [cf, e1, e2, e3, e4, ← ih, conflict_sym]
    unfold distance
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]

theorem distance_self {D : ℕ} (u : Word D) : distance u u = 0 := by
  unfold distance
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rcases h : u i with _ | _ | _ <;> simp

/-- A valid certificate bounds every pairwise 2-neighborly family of words. -/
theorem code_bound (D k : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ a b, cf D a b = f a b) (c : Cert)
    (hk : chk (adf f) c (List.range (3 ^ D)) k = true) (S : Finset (Word D))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 1 ≤ distance u v ∧ distance u v ≤ 2) : S.card < k := by
  classical
  have hinj : Set.InjOn (enc D) (↑S : Set (Word D)) := by
    intro u hu v hv h
    by_contra hne
    have hpos := (hS u hu v hv hne).1
    rw [distance_eq_cf, h, ← distance_eq_cf, distance_self] at hpos
    omega
  have hlt := chk_sound (adf f) c _ k hk (S.image (enc D))
    (by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_range.mpr (enc_lt D u))
    (by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hne : u ≠ v := fun e => hxy (by rw [e])
      have hd := hS u hu v hv hne
      rw [distance_eq_cf, hf] at hd
      have hx1 : (f (enc D u) (enc D v) + 1) / 2 = 1 := by omega
      show Nat.beq ((f (enc D u) (enc D v) + 1) / 2) 1 = true
      rw [hx1]
      rfl)
  rwa [Finset.card_image_of_injOn hinj] at hlt

/-- Certificate for word length 3: no 7 pairwise compatible codes. -/
def cert3 : Cert :=
  (.br 13 (.br 14 (.br 16 (.col [0,0,1,1,2,1,1,2]) (.col [1,3,1,1,1,0,2,0,0,2,0,3])) (.col
  [2,4,1,1,2,2,1,1,2,0,0,4,0,0,4,3,3])) (.br 26 (.br 17 (.br 14 (.col [1,1,2,2,0,1,1,0]) (.col
  [0,1,3,1,0,2,3,2,0,1,1,0])) (.col [2,2,2,3,4,3,4,3,3,1,4,0,2,2,2,0,1])) (.col
  [0,1,0,0,1,0,2,2,5,3,3,4,4,4,3,3,5,0,1,0,0,1,0,2,2])))

set_option maxHeartbeats 4000000 in
theorem bound3 : ∀ m ∈ codeSizes 3, m ≤ 6 := by
  rintro m ⟨S, rfl, hS⟩
  have hlt := code_bound 3 7 f3 f3_eq cert3 (by decide +kernel) S hS
  omega

/-- Certificate for word length 4: no 10 pairwise compatible codes. -/
def cert4 : Cert :=
  (.br 40 (.br 41 (.br 42 (.br 49 (.col [0,0,1,0,0,1,2,2,3,2,2,3,4,2,2,2,2,3]) (.col
  [3,3,4,3,3,4,5,4,5,2,4,4,2,0,1,0,0,3,0,1,0,1,0,0,2,0,1,3])) (.br 43 (.col
  [0,0,1,1,3,1,1,3,0,0,1,1,3,1,1,3,2,2,4,2,2,4,2,2,4,2,2,4,5]) (.br 44 (.col
  [0,0,1,3,1,1,1,3,0,1,4,1,1,1,4,2,3,2,2,2,3,2,5,2,2,2,5,3]) (.br 49 (.col
  [2,2,4,4,5,0,0,2,2,2,4,0,0,2,1,3,1,1,3,1,5,3,3,3,3,1,1]) (.br 68 (.col
  [2,5,2,2,3,2,1,1,4,1,1,4,5,2,2,4,4,4,3,0,0,5,0,0,3,1,1]) (.col
  [2,3,2,2,3,2,1,4,1,1,4,1,6,2,6,2,1,6,1,1,1,5,0,3,0,0,4,0,3,0,3,0,0,5,3,4,4])))))) (.br 43 (.br
  38 (.br 47 (.col [0,0,4,0,0,1,2,3,2,3,3,2,4,2,1,1,2,3]) (.col
  [1,1,4,2,2,1,1,1,1,2,2,1,0,3,3,4,4,5,3,3,3,3,0,0,5,3,3,4])) (.br 44 (.col
  [0,0,1,1,3,3,1,1,0,1,1,4,4,1,1,2,2,3,3,2,2,2,2,5,5,2,2,3]) (.br 49 (.col
  [1,1,4,4,5,1,0,0,1,1,4,1,0,0,2,2,5,2,2,3,3,2,2,2,2,3,3]) (.col
  [0,4,0,0,4,0,2,2,6,3,3,2,2,0,6,0,2,2,5,6,2,2,1,1,4,3,3,1,1,1,1,4,4,5,1,1,3,3])))) (.br 49 (.col
  [1,1,2,2,3,3,4,3,6,1,1,2,2,1,1,2,2,3,3,3,1,1,2,2,0,0,4,0,0,4,6,6,4,5,4,5,0,0,0,0]) (.br 67 (.col
  [2,2,0,0,6,2,2,0,0,6,1,1,4,1,1,4,5,5,4,4,3,3,6,3,4,5,4,2,2,0,0,2,2,0,0,1,1,1,1]) (.col
  [6,6,5,5,7,7,2,7,0,1,3,3,6,3,3,6,5,5,6,6,5,5,1,1,1,1,3,3,6,3,0,5,2,4,4,7,4,4,2,7,0,7,0,2,2,2,0,0,4,4,4,1])))))
  (.br 53 (.br 44 (.br 32 (.br 31 (.col [0,0,1,0,0,1,2,3,2,2,2,3,2,2,3,4,4,4]) (.col
  [1,1,2,3,3,1,2,2,2,3,3,2,2,0,1,0,1,4,0,0,0,0,0,0,1,4,5,5])) (.br 41 (.col
  [1,3,1,1,0,3,3,0,1,3,1,1,0,3,3,0,2,5,2,4,4,2,2,2,2,2,2,4,4]) (.br 50 (.col
  [1,3,1,3,0,0,1,1,1,4,1,4,0,1,1,2,3,2,3,5,2,2,3,5,2,2,2,2]) (.br 43 (.col
  [3,3,5,5,5,3,3,4,3,3,1,0,3,0,2,4,2,5,2,4,2,2,0,2,0,4,1]) (.col
  [1,2,2,5,1,2,2,6,3,1,5,5,1,1,2,2,1,2,2,1,4,1,0,3,0,5,5,0,3,0,3,6,3,4,0,0,0,0]))))) (.br 50 (.br
  38 (.br 37 (.col [0,0,1,0,0,1,2,3,2,2,2,3,4,4,4,2,2,3]) (.br 77 (.col
  [2,2,4,2,3,3,4,3,3,3,3,2,0,0,0,0,1,1]) (.col
  [1,3,1,5,1,3,1,1,5,1,0,0,1,2,3,2,3,4,2,2,4,0,2,2,3,2,2]))) (.br 41 (.col
  [1,1,3,3,0,0,1,1,1,1,4,4,0,1,1,2,3,2,2,2,3,5,3,5,2,2,2,2]) (.br 49 (.col
  [2,3,3,4,4,4,3,2,0,3,3,4,3,0,1,2,1,1,0,2,5,1,2,1,1,0,2]) (.col
  [2,4,2,1,6,1,5,5,1,1,2,4,2,2,6,0,1,6,6,1,2,0,3,4,3,4,0,3,3,5,5,3,4,3,4,0,3,3])))) (.br 52 (.col
  [0,0,5,2,2,4,6,2,2,4,0,0,5,0,0,6,2,1,6,6,2,1,0,0,3,3,4,5,3,3,4,4,4,3,3,1,5,3,3,1]) (.col
  [6,5,7,5,6,4,7,4,7,3,4,1,4,6,5,2,5,6,7,7,2,3,1,7,1,3,3,3,1,1,2,2,2,0,6,0,5,5,0,6,0,4,4,4,2,0,6,0,5,1,0,3,0]))))
  (.br 67 (.br 68 (.br 39 (.br 42 (.col [2,4,2,2,1,2,3,2,1,0,0,3,0,0,1,3,4,3]) (.col
  [0,0,4,0,0,4,1,1,3,1,1,3,5,5,5,2,0,0,4,0,0,2,1,1,3,1,1,3])) (.br 41 (.col
  [0,3,0,0,5,0,1,3,1,1,4,1,3,2,2,3,2,5,3,4,0,0,0,0,1,1,1,1]) (.br 70 (.col
  [1,4,1,3,1,3,3,1,2,2,4,2,0,4,2,2,4,4,5,0,0,1,3,1,3,3,1]) (.col
  [1,1,2,2,3,2,0,1,0,0,5,0,1,3,3,6,5,5,6,3,3,3,4,3,5,5,1,1,2,2,2,0,1,0,0,4,0,1])))) (.br 70 (.col
  [2,4,2,2,4,2,0,0,6,3,3,0,0,1,1,4,4,5,1,1,1,1,4,4,1,1,5,5,2,6,2,2,2,0,0,6,3,3,0,0]) (.col
  [1,1,2,2,5,1,1,2,2,0,3,3,4,3,0,4,6,6,1,2,1,1,3,1,2,2,1,2,1,1,1,2,2,3,3,3,3,4,4,5,6,5,5,5,0,4,6,4,4,0,4,6,6])))
  (.br 80 (.br 71 (.br 35 (.br 32 (.col [2,3,2,2,2,3,4,4,4,2,0,0,2,0,0,3,1,1]) (.col
  [1,3,5,3,1,1,3,3,1,2,4,4,2,5,5,0,1,3,0,1,1,3,3,1,2,4,0,2])) (.br 44 (.col
  [1,0,3,0,1,1,0,0,1,3,3,5,4,3,3,5,4,2,2,2,1,0,0,1,1,0,0,1]) (.br 68 (.col
  [2,2,3,3,3,2,0,0,1,5,1,4,4,1,1,1,1,4,4,2,2,3,3,3,2,0,0]) (.col
  [0,1,1,3,0,1,1,5,2,0,3,2,0,4,6,4,5,5,4,6,5,5,6,4,4,4,0,1,1,3,0,1,1,2,0,3,2,0])))) (.br 77 (.col
  [0,0,3,2,6,2,2,2,4,4,0,0,3,1,5,1,1,1,4,4,4,4,1,5,1,1,1,5,0,0,3,2,6,2,2,2,6,0,0,3]) (.col
  [0,2,4,2,0,1,6,1,5,5,1,6,1,0,2,4,2,0,1,3,1,2,2,1,3,1,1,1,1,1,2,3,2,2,2,3,3,0,4,4,5,0,5,6,5,5,5,6,6,0,4,4,0])))
  (.br 13 (.br 14 (.br 43 (.col [0,0,2,5,2,5,3,2,0,0,2,3,2,3,3,2,1,1,4,1,1,3,4,5,4]) (.br 50 (.col
  [2,2,5,5,3,0,0,2,2,2,3,3,3,0,0,2,4,5,1,4,1,1,3,1,4]) (.br 16 (.col
  [1,0,1,4,1,4,3,1,0,0,1,3,1,3,3,1,2,3,2,4,2,4,0,2]) (.col
  [1,1,6,6,3,1,1,5,5,3,0,1,1,1,4,4,4,1,1,0,0,3,1,2,2,6,6,0,3,2,2,5,5,4,5,2])))) (.br 16 (.br 41
  (.col [0,0,2,5,2,5,3,2,0,0,2,3,2,3,3,2,1,1,4,1,1,3,4,4,5]) (.col
  [3,3,6,6,2,1,1,3,3,4,1,0,3,3,2,2,2,3,0,3,3,4,0,0,5,5,6,6,0,4,1,1,5,5,2,1,1])) (.br 22 (.br 41
  (.col [3,4,3,4,0,0,3,3,2,3,2,2,0,0,3,1,1,4,5,1,1,4,5,2]) (.col
  [4,6,2,2,4,4,4,6,3,2,0,4,1,4,0,4,4,4,3,6,1,0,0,5,3,2,1,5,5,0,5,1,3,3,2,2])) (.col
  [3,4,3,7,3,3,3,3,4,7,4,4,4,7,2,4,4,6,2,6,0,0,6,5,6,4,2,4,1,1,4,2,2,3,5,3,7,3,3,2,1,1,3,7,0,5,5,0,5,7,7]))))
  (.br 26 (.br 17 (.br 31 (.br 58 (.col [0,2,0,2,3,1,0,1,0,3,4,1,3,2,1,2,3,4]) (.col
  [2,5,2,4,3,5,2,0,2,3,4,0,1,1,0,4,1,1,0,4,5,3,3,5])) (.br 37 (.col
  [4,3,5,4,2,0,2,3,0,2,2,0,1,1,1,4,5,1,1,0,2,5,4,3]) (.br 39 (.col
  [4,3,4,5,0,2,2,3,2,0,0,2,1,1,1,5,4,1,1,2,0,4,5,3]) (.br 41 (.col
  [3,4,3,3,3,5,0,0,3,1,2,1,0,0,4,4,4,2,4,4,1,2,2]) (.col
  [2,4,4,5,2,3,6,0,3,2,4,5,2,2,5,0,1,1,2,5,5,2,3,4,4,1,3,3,6,6,3,4,4,1,0]))))) (.br 23 (.br 44
  (.col [2,2,5,2,0,0,5,3,2,2,3,2,0,0,3,3,4,5,1,4,1,4,3,1,1]) (.col
  [1,1,3,3,3,6,6,2,3,1,0,4,3,0,3,3,3,2,2,2,3,0,0,4,1,1,5,5,5,6,6,4,5,0,1,1,2])) (.br 25 (.br 43
  (.col [3,5,3,0,3,5,2,3,2,3,0,3,0,2,2,4,5,1,1,4,4,1,1,2]) (.col
  [3,5,3,3,6,3,3,6,2,5,1,3,1,3,3,6,3,3,0,0,1,1,2,4,5,4,4,2,4,4,2,2,1,0,5,0])) (.col
  [4,5,5,7,4,4,4,7,7,2,4,4,5,5,3,6,7,3,0,6,6,6,7,7,7,1,6,1,3,3,3,0,2,4,5,5,2,0,4,4,2,2,2,4,4,3,5,1,5,1,0]))))
  (.br 31 (.br 58 (.br 17 (.col [2,1,2,0,4,0,1,1,2,5,2,0,3,3,5,5,4,1,5,3,4,0,1,1]) (.br 38 (.col
  [2,3,0,5,0,2,3,3,0,4,0,1,5,1,2,2,1,1,4,4,5,3,2]) (.br 41 (.col
  [4,5,4,4,2,0,0,5,5,1,2,2,0,0,1,3,3,4,4,1,4,3,2]) (.col
  [4,5,0,0,4,6,3,6,2,4,1,0,0,4,1,4,2,2,2,1,1,4,3,5,3,0,0,3,3,6,1,5,2,0,0])))) (.col
  [1,1,2,2,7,5,5,3,3,0,1,1,2,2,1,1,2,2,0,0,6,0,4,0,1,1,2,2,3,3,5,5,4,3,3,3,3,5,5,5,3,3,7,6,4,4,0,4,6,6]))
  (.br 37 (.br 64 (.br 23 (.col [1,1,3,0,5,0,5,2,1,1,2,0,5,4,5,3,4,3,3,4,2,0,2,2]) (.br 32 (.col
  [0,5,2,3,0,2,0,4,3,3,0,1,5,1,5,1,1,3,2,2,4,4,2]) (.br 41 (.col
  [0,0,4,5,4,4,2,5,0,0,5,1,2,2,1,3,4,3,3,1,2,4,4]) (.col
  [4,4,5,5,0,2,1,1,4,4,3,1,0,6,2,2,2,6,3,3,3,6,0,4,4,5,5,0,3,1,1,4,2,1,1])))) (.col
  [1,5,1,1,5,1,2,2,7,3,3,0,2,2,1,0,1,1,6,1,2,2,0,0,4,0,2,2,3,3,5,3,3,5,7,6,4,5,4,5,5,4,0,4,3,3,3,3,6,6]))
  (.br 39 (.br 66 (.br 25 (.col [3,3,1,0,2,2,5,1,3,3,4,3,2,2,0,1,0,0,1,0,4,4,5,4]) (.br 34 (.col
  [0,5,0,2,3,2,0,4,0,3,3,1,5,1,5,1,1,3,2,4,2,2,4]) (.br 43 (.col
  [0,0,4,4,5,5,2,4,0,0,5,2,1,1,2,3,4,3,3,1,2,4,4]) (.col
  [2,6,2,2,3,2,0,6,0,0,1,0,5,5,4,4,4,5,1,5,1,1,3,2,3,2,2,3,1,0,6,0,0,4,0])))) (.col
  [1,5,1,1,5,1,2,3,2,2,3,2,7,0,1,0,1,1,6,1,2,0,2,2,4,2,0,0,3,3,7,3,3,6,5,5,4,5,5,4,0,4,5,4,3,3,6,3,3,6]))
  (.br 41 (.col
  [4,4,0,5,0,5,0,5,0,1,4,1,1,4,1,7,7,0,7,0,0,6,0,1,7,1,1,3,1,7,2,4,2,2,4,2,5,3,2,5,2,2,2,3,3,4,6,4,6])
  (.br 78 (.br 51 (.br 43 (.col [3,4,3,0,3,3,0,4,4,3,3,0,0,4,2,5,5,1,1,2,1,1,2]) (.col
  [2,3,2,4,5,4,4,4,5,0,1,2,1,2,2,2,6,6,0,6,2,1,2,3,3,4,4,5,4,5,5,1,3,3,0])) (.col
  [4,7,4,1,1,3,6,6,1,1,3,4,5,2,0,0,3,4,4,0,0,3,3,3,3,2,3,0,0,4,4,5,4,0,6,7,2,1,1,6,6,6,1,1,5,2,7,2]))
  (.br 79 (.br 52 (.col [4,1,1,4,5,0,0,4,4,0,0,5,6,1,1,6,4,1,2,0,0,0,3,1,1,5,6,2,5,5,3,5,3,6,6,2])
  (.col
  [2,4,5,4,3,3,6,3,7,3,6,3,4,4,5,4,5,5,7,5,6,6,1,6,6,6,5,5,0,5,5,2,3,4,1,4,3,3,0,3,2,3,0,3,4,4,1,4]))
  (.col
  [0,3,2,5,7,5,2,3,2,2,4,2,5,5,2,4,0,3,3,6,6,7,1,3,3,2,3,2,6,6,2,3,2,2,2,2,1,2,3,3,6,6,0,6,3,3,4,4,5,5,7,1,4,4,0,4,4,0,5,5,0,4,0,7,7,1,1,7,1])))))))))))))

set_option maxHeartbeats 4000000 in
theorem bound4 : ∀ m ∈ codeSizes 4, m ≤ 9 := by
  rintro m ⟨S, rfl, hS⟩
  have hlt := code_bound 4 10 f4 f4_eq cert4 (by decide +kernel) S hS
  omega

end OMA.NeighborlySearch

theorem OMA.solution : OMA.R_arxiv_2402_02199_R1_H2_R1.H1 :=
  ⟨OMA.NeighborlySearch.bound3, OMA.NeighborlySearch.bound4⟩
