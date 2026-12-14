import OMAStatements.S_oeis_a189123
import Mathlib.NumberTheory.LucasPrimality

open OMA.S_oeis_a189123

namespace OMA.P_oeis_a189123

lemma expr_value_pos (e : Expr) : 0 < e.value := by
  induction e with
  | one => decide
  | add a b iha ihb => simp only [Expr.value]; omega
  | mul a b iha ihb => simp only [Expr.value]; exact Nat.mul_pos iha ihb

lemma expr_cost_pos (e : Expr) : 0 < e.cost := by
  induction e with
  | one => decide
  | add a b iha ihb => simp only [Expr.cost]; omega
  | mul a b iha ihb => simp only [Expr.cost]; omega

lemma exists_expr_of_pos (n : ℕ) (hn : 0 < n) : ∃ e : Expr, e.value = n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨.one, rfl⟩
    | succ k =>
      obtain ⟨e, he⟩ := ih (Nat.succ_pos k)
      exact ⟨.add e .one, by simp [Expr.value, he]⟩

lemma complexity_le_of_expr (e : Expr) : complexity e.value ≤ e.cost :=
  Nat.sInf_le ⟨e, rfl, rfl⟩

lemma complexity_mem (n : ℕ) (hn : 0 < n) :
    ∃ e : Expr, e.value = n ∧ e.cost = complexity n := by
  obtain ⟨e0, he0⟩ := exists_expr_of_pos n hn
  have hne : Set.Nonempty {k | ∃ e : Expr, e.value = n ∧ e.cost = k} :=
    ⟨e0.cost, e0, he0, rfl⟩
  exact Nat.sInf_mem hne

def maxVal (k : ℕ) : ℕ :=
  if k == 0 then 0
  else if k == 1 then 1
  else match k % 3 with
    | 0 => 3 ^ (k / 3)
    | 1 => 4 * 3 ^ ((k - 4) / 3)
    | _ => 2 * 3 ^ (k / 3)

lemma maxVal_add_three (k : ℕ) (hk : 2 ≤ k) : maxVal (k + 3) = 3 * maxVal k := by
  have hk0 : (k == 0) = false := by
    cases k with
    | zero => omega
    | succ _ => rfl
  have hk1 : (k == 1) = false := by
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ _ => rfl
  have hk30 : ((k + 3) == 0) = false := rfl
  have hk31 : ((k + 3) == 1) = false := rfl
  unfold maxVal
  rw [hk0, hk1, hk30, hk31]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmod : (k + 3) % 3 = k % 3 := by omega
  rw [hmod]
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  rcases Nat.lt_trichotomy (k % 3) 1 with h0 | h1 | h2
  · have hm : k % 3 = 0 := by omega
    rw [hm]
    change 3 ^ ((k + 3) / 3) = 3 * 3 ^ (k / 3)
    have hd : (k + 3) / 3 = k / 3 + 1 := by omega
    rw [hd, Nat.pow_succ, Nat.mul_comm]
  · rw [h1]
    change 4 * 3 ^ ((k + 3 - 4) / 3) = 3 * (4 * 3 ^ ((k - 4) / 3))
    have hk4 : 4 ≤ k := by omega
    have hd : (k + 3 - 4) / 3 = (k - 4) / 3 + 1 := by omega
    rw [hd, Nat.pow_succ]
    omega
  · have hm : k % 3 = 2 := by omega
    rw [hm]
    change 2 * 3 ^ ((k + 3) / 3) = 3 * (2 * 3 ^ (k / 3))
    have hd : (k + 3) / 3 = k / 3 + 1 := by omega
    rw [hd, Nat.pow_succ]
    omega

lemma maxVal_le_succ (k : ℕ) : maxVal k ≤ maxVal (k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 5
    · match k with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
    · have hk2 : 2 ≤ k - 3 := by omega
      have h1 : k = (k - 3) + 3 := by omega
      have h2 : k + 1 = (k - 3 + 1) + 3 := by omega
      rw [h1, maxVal_add_three (k - 3) hk2]
      rw [show (k - 3) + 3 + 1 = (k - 3 + 1) + 3 by omega]
      rw [maxVal_add_three (k - 3 + 1) (by omega)]
      have hle := ih (k - 3) (by omega)
      omega

lemma maxVal_mono {a b : ℕ} (h : a ≤ b) : maxVal a ≤ maxVal b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (maxVal_le_succ _)

lemma maxVal_one_add (b : ℕ) (hb : 0 < b) : 1 + maxVal b ≤ maxVal (b + 1) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb5 : b < 5
    · match b with
      | 0 => omega
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | 4 => decide
    · have hb2 : 2 ≤ b - 3 := by omega
      have h1 : b = (b - 3) + 3 := by omega
      rw [h1, maxVal_add_three (b - 3) hb2]
      rw [show (b - 3) + 3 + 1 = (b - 3 + 1) + 3 by omega]
      rw [maxVal_add_three (b - 3 + 1) (by omega)]
      have hle := ih (b - 3) (by omega) (by omega)
      omega

lemma maxVal_mul_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    maxVal a * maxVal b ≤ maxVal (a + b) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    rw [← hsum]
    by_cases ha5 : 5 ≤ a
    · have ha' : 2 ≤ a - 3 := by omega
      have h1 : a = (a - 3) + 3 := by omega
      have h2 : a + b = (a - 3 + b) + 3 := by omega
      rw [h2, maxVal_add_three (a - 3 + b) (by omega)]
      conv_lhs => rw [h1, maxVal_add_three (a - 3) ha']
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 (ih (a - 3 + b) (by omega) (a - 3) b (by omega) hb rfl)
    · by_cases hb5 : 5 ≤ b
      · have hb' : 2 ≤ b - 3 := by omega
        have h1 : b = (b - 3) + 3 := by omega
        have h2 : a + b = (a + (b - 3)) + 3 := by omega
        rw [h2, maxVal_add_three (a + (b - 3)) (by omega)]
        conv_lhs => rw [h1, maxVal_add_three (b - 3) hb']
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left 3 (ih (a + (b - 3)) (by omega) a (b - 3) ha (by omega) rfl)
      · match a, b with
        | 1, 1 => decide
        | 1, 2 => decide
        | 1, 3 => decide
        | 1, 4 => decide
        | 2, 1 => decide
        | 2, 2 => decide
        | 2, 3 => decide
        | 2, 4 => decide
        | 3, 1 => decide
        | 3, 2 => decide
        | 3, 3 => decide
        | 3, 4 => decide
        | 4, 1 => decide
        | 4, 2 => decide
        | 4, 3 => decide
        | 4, 4 => decide
        | 0, _ => omega
        | _, 0 => omega
        | a + 5, _ => omega
        | _, b + 5 => omega

lemma maxVal_add_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    maxVal a + maxVal b ≤ maxVal (a + b) := by
  by_cases ha1 : a = 1
  · subst ha1
    have hm1 : maxVal 1 = 1 := rfl
    rw [hm1, Nat.add_comm 1 b]
    exact maxVal_one_add b hb
  · by_cases hb1 : b = 1
    · subst hb1
      have hm1 : maxVal 1 = 1 := rfl
      rw [hm1, Nat.add_comm]
      exact maxVal_one_add a ha
    · have h2a : 2 ≤ maxVal a := Nat.le_trans (by decide : 2 ≤ maxVal 2) (maxVal_mono (by omega))
      have h2b : 2 ≤ maxVal b := Nat.le_trans (by decide : 2 ≤ maxVal 2) (maxVal_mono (by omega))
      have hsum_mul : maxVal a + maxVal b ≤ maxVal a * maxVal b := by nlinarith
      exact Nat.le_trans hsum_mul (maxVal_mul_le a b ha hb)

lemma expr_value_le_maxVal (e : Expr) : e.value ≤ maxVal e.cost := by
  induction e with
  | one => decide
  | add a b iha ihb =>
    simp only [Expr.value, Expr.cost]
    exact Nat.le_trans (Nat.add_le_add iha ihb)
      (maxVal_add_le a.cost b.cost (expr_cost_pos a) (expr_cost_pos b))
  | mul a b iha ihb =>
    simp only [Expr.value, Expr.cost]
    exact Nat.le_trans (Nat.mul_le_mul iha ihb)
      (maxVal_mul_le a.cost b.cost (expr_cost_pos a) (expr_cost_pos b))

lemma le_complexity_of_maxVal_lt {n r : ℕ} (hn : 0 < n) (h : maxVal (r - 1) < n) :
    r ≤ complexity n := by
  obtain ⟨e, hv, hc⟩ := complexity_mem n hn
  by_contra hlt
  have hle : e.cost ≤ r - 1 := by omega
  have hvm : n ≤ maxVal (r - 1) := by
    rw [← hv]
    exact Nat.le_trans (expr_value_le_maxVal e) (maxVal_mono hle)
  omega

def stepLB (n k d : ℕ) : ℕ :=
  if Nat.blt (maxVal (k + d)) n then k + d else k

lemma stepLB_lt (n k d : ℕ) (h : maxVal k < n) : maxVal (stepLB n k d) < n := by
  unfold stepLB
  cases hcmp : Nat.blt (maxVal (k + d)) n
  · simpa using h
  · simpa using (Nat.blt_eq.mp hcmp)

def selfridgeLB (n : ℕ) : ℕ :=
  if n == 0 then 0 else
  let k := 0
  let k := stepLB n k 32
  let k := stepLB n k 16
  let k := stepLB n k 8
  let k := stepLB n k 4
  let k := stepLB n k 2
  let k := stepLB n k 1
  k + 1

lemma selfridgeLB_le_complexity (n : ℕ) (hn : 0 < n) : selfridgeLB n ≤ complexity n := by
  apply le_complexity_of_maxVal_lt hn
  have hn0 : (n == 0) = false := by
    cases n with
    | zero => omega
    | succ _ => rfl
  unfold selfridgeLB
  rw [hn0]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
  have h0 : maxVal 0 < n := by simpa [maxVal] using hn
  exact stepLB_lt _ _ 1 (stepLB_lt _ _ 2 (stepLB_lt _ _ 4
    (stepLB_lt _ _ 8 (stepLB_lt _ _ 16 (stepLB_lt _ _ 32 h0)))))

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * a) % m else acc
      powModAux fuel ((a * a) % m) (e / 2) m acc'

def powMod (a e m : ℕ) : ℕ :=
  powModAux 30 (a % m) e m (1 % m)

lemma powModAux_lt (fuel a e m acc : ℕ) (hm : 0 < m) (hacc : acc < m) :
    powModAux fuel a e m acc < m := by
  induction fuel generalizing a e acc with
  | zero => exact hacc
  | succ fuel ih =>
    unfold powModAux
    cases (e == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      cases (e % 2 == 1)
      · exact hacc
      · exact Nat.mod_lt _ hm
    · exact hacc

lemma powMod_lt (a e m : ℕ) (hm : 0 < m) : powMod a e m < m :=
  powModAux_lt 30 (a % m) e m (1 % m) hm (Nat.mod_lt 1 hm)

lemma powModAux_zmod (fuel a e m acc : ℕ) (he : e < 2 ^ fuel) :
    (powModAux fuel a e m acc : ZMod m) = (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing a e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    cases h0 : (e == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he
        omega
      rw [ih _ _ _ he2]
      cases hodd : (e % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : e % 2 ≠ 1 := by
          intro h1
          rw [h1] at hodd
          cases hodd
        have hdecomp : 2 * (e / 2) = e := by omega
        rw [ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul, hdecomp]
      · simp only [↓reduceIte]
        have hodd' : e % 2 = 1 := by simpa using hodd
        have hdecomp : 2 * (e / 2) + 1 = e := by omega
        rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul,
          ← sq, ← pow_mul, mul_assoc, ← pow_succ', hdecomp]
    · simp only [↓reduceIte]
      have he0 : e = 0 := by simpa using h0
      subst he0
      simp

lemma powMod_zmod (a e m : ℕ) (he : e < 2 ^ 30) :
    (powMod a e m : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_zmod 30 (a % m) e m (1 % m) he, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_one, one_mul]

lemma zmod_pow_eq_one_of_powMod (a e m : ℕ) (he : e < 2 ^ 30) (h : powMod a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [← powMod_zmod a e m he, h, Nat.cast_one]

lemma zmod_pow_ne_one_of_powMod (a e m : ℕ) (hm : 1 < m) (he : e < 2 ^ 30)
    (h : powMod a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  intro heq
  rw [← powMod_zmod a e m he] at heq
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm, ZMod.val_natCast] at hv
  have hlt := powMod_lt a e m (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at hv
  exact h hv

def prodPE : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPE rest

lemma prime_dvd_prodPE (qs : List (ℕ × ℕ)) (hqs : ∀ x ∈ qs, Nat.Prime x.1)
    (q : ℕ) (hq : Nat.Prime q) (hdvd : q ∣ prodPE qs) : ∃ e, (q, e) ∈ qs := by
  induction qs with
  | nil =>
    exfalso
    exact hq.not_dvd_one hdvd
  | cons x rest ih =>
    rcases x with ⟨p, e⟩
    simp only [prodPE] at hdvd
    have hp : Nat.Prime p := hqs (p, e) (List.mem_cons_self ..)
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
      have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      subst heq
      exact ⟨e, List.mem_cons_self ..⟩
    · obtain ⟨e', he'⟩ := ih (fun y hy => hqs y (List.mem_cons_of_mem _ hy)) h2
      exact ⟨e', List.mem_cons_of_mem _ he'⟩

inductive PrimeTree where
  | leaf : PrimeTree
  | node (p a : ℕ) (qs : List (ℕ × ℕ)) (l r : PrimeTree) : PrimeTree

abbrev PL := PrimeTree.leaf
abbrev PN := PrimeTree.node

def memPrimeTree : PrimeTree → ℕ → Bool
  | .leaf, _ => false
  | .node p _ _ l r, q =>
    if q == p then true
    else if Nat.blt q p then memPrimeTree l q
    else memPrimeTree r q

inductive NodeInPrimeTree (p a : ℕ) (qs : List (ℕ × ℕ)) : PrimeTree → Prop where
  | here (l r : PrimeTree) : NodeInPrimeTree p a qs (.node p a qs l r)
  | left {p' a' qs' l r} : NodeInPrimeTree p a qs l → NodeInPrimeTree p a qs (.node p' a' qs' l r)
  | right {p' a' qs' l r} : NodeInPrimeTree p a qs r → NodeInPrimeTree p a qs (.node p' a' qs' l r)

lemma memPrimeTree_spec (T : PrimeTree) (q : ℕ) (h : memPrimeTree T q = true) :
    ∃ a qs, NodeInPrimeTree q a qs T := by
  induction T with
  | leaf => cases h
  | node p a qs l r ihl ihr =>
    unfold memPrimeTree at h
    cases heq : (q == p)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hlt : Nat.blt q p
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨a', qs', hn⟩ := ihr h
        exact ⟨a', qs', NodeInPrimeTree.right hn⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨a', qs', hn⟩ := ihl h
        exact ⟨a', qs', NodeInPrimeTree.left hn⟩
    · have hqp : q = p := by simpa using heq
      subst hqp
      exact ⟨a, qs, NodeInPrimeTree.here l r⟩

def checkPrimeNode (root : PrimeTree) (p a : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 p &&
  Nat.blt p 1073741824 &&
  (prodPE qs == p - 1) &&
  (powMod a (p - 1) p == 1) &&
  qs.all (fun pe =>
    Nat.blt pe.1 p &&
    memPrimeTree root pe.1 &&
    !(powMod a ((p - 1) / pe.1) p == 1))

def checkPrimeTree (root : PrimeTree) : PrimeTree → Bool
  | .leaf => true
  | .node p a qs l r =>
    checkPrimeNode root p a qs && checkPrimeTree root l && checkPrimeTree root r

lemma checkPrimeTree_spec (root T : PrimeTree) (h : checkPrimeTree root T = true)
    {p a qs} (hn : NodeInPrimeTree p a qs T) : checkPrimeNode root p a qs = true := by
  induction hn with
  | here l r =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact h.1.1
  | left _ ih =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact ih h.1.2
  | right _ ih =>
    simp only [checkPrimeTree, Bool.and_eq_true] at h
    exact ih h.2

lemma primeTree_sound (root : PrimeTree) (hcheck : checkPrimeTree root root = true) :
    ∀ p, memPrimeTree root p = true → Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hmem
    obtain ⟨a, qs, hnode⟩ := memPrimeTree_spec root p hmem
    have hcn := checkPrimeTree_spec root root hcheck hnode
    simp only [checkPrimeNode, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hcn
    have hp1 : 1 < p := Nat.blt_eq.mp hcn.1.1.1.1
    have hpbig : p < 2 ^ 30 := Nat.blt_eq.mp hcn.1.1.1.2
    have hprod : prodPE qs = p - 1 := by simpa using hcn.1.1.2
    have hpow1 : powMod a (p - 1) p = 1 := by simpa using hcn.1.2
    have hqs := hcn.2
    have hqs_prime : ∀ x ∈ qs, Nat.Prime x.1 := by
      intro x hx
      have hx' := hqs x hx
      exact ih x.1 (Nat.blt_eq.mp hx'.1.1) hx'.1.2
    apply lucas_primality p (a : ZMod p)
    · exact zmod_pow_eq_one_of_powMod a (p - 1) p (by omega) hpow1
    · intro q hq hqdvd
      rw [← hprod] at hqdvd
      obtain ⟨e, hmemq⟩ := prime_dvd_prodPE qs hqs_prime q hq hqdvd
      have hq' := hqs (q, e) hmemq
      have hne : powMod a ((p - 1) / q) p ≠ 1 := by
        intro heq
        have hb : (powMod a ((p - 1) / q) p == 1) = true := by simpa using heq
        rw [hb] at hq'
        exact Bool.noConfusion hq'.2
      have hdivlt : (p - 1) / q < 2 ^ 30 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      exact zmod_pow_ne_one_of_powMod a ((p - 1) / q) p hp1 hdivlt hne

def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => 1 :: (powList p e).map (p * ·)

lemma mem_powList (p e k : ℕ) (hk : k ≤ e) : p ^ k ∈ powList p e := by
  induction e generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [powList]
  | succ e ih =>
    cases k with
    | zero => simp [powList]
    | succ k =>
      simp only [powList, List.mem_cons, List.mem_map]
      right
      refine ⟨p ^ k, ih k (by omega), ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]

def divisorsPE : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divisorsPE rest
    (powList p e).flatMap (fun pe => ds.map (pe * ·))

lemma dvd_pow_mul (p e m d : ℕ) (hp : Nat.Prime p) (hd : d ∣ p ^ e * m) :
    ∃ k ≤ e, ∃ d2, d2 ∣ m ∧ d = p ^ k * d2 := by
  induction e generalizing d with
  | zero =>
    refine ⟨0, Nat.le_refl 0, d, ?_, by simp⟩
    simpa using hd
  | succ e ih =>
    rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, Nat.mul_assoc] at hd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d', rfl⟩
      have hd' : d' ∣ p ^ e * m := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      obtain ⟨k, hke, d2, hd2, heq⟩ := ih d' hd'
      refine ⟨k + 1, by omega, d2, hd2, ?_⟩
      rw [heq, Nat.pow_succ, Nat.mul_comm (p ^ k) p, Nat.mul_assoc]
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hd' : d ∣ p ^ e * m := hcop.dvd_of_dvd_mul_left hd
      obtain ⟨k, hke, d2, hd2, heq⟩ := ih d hd'
      exact ⟨k, by omega, d2, hd2, heq⟩

lemma mem_divisorsPE (ps : List (ℕ × ℕ)) (hps : ∀ x ∈ ps, Nat.Prime x.1)
    (d : ℕ) (hd : d ∣ prodPE ps) : d ∈ divisorsPE ps := by
  induction ps generalizing d with
  | nil =>
    simp only [prodPE, Nat.dvd_one] at hd
    subst hd
    simp [divisorsPE]
  | cons x rest ih =>
    rcases x with ⟨p, e⟩
    simp only [prodPE] at hd
    have hp : Nat.Prime p := hps (p, e) (List.mem_cons_self ..)
    obtain ⟨k, hke, d2, hd2, rfl⟩ := dvd_pow_mul p e (prodPE rest) d hp hd
    simp only [divisorsPE, List.mem_flatMap, List.mem_map]
    exact ⟨p ^ k, mem_powList p e k hke, d2,
      ih (fun y hy => hps y (List.mem_cons_of_mem _ hy)) d2 hd2, rfl⟩

inductive CertTree where
  | leaf : CertTree
  | node (n r : ℕ) (ps : List (ℕ × ℕ)) (l rsub : CertTree) : CertTree

abbrev CL := CertTree.leaf
abbrev CN := CertTree.node

def lookupCert : CertTree → ℕ → ℕ
  | .leaf, _ => 0
  | .node n r _ l rsub, m =>
    if m == n then r
    else if Nat.blt m n then lookupCert l m
    else lookupCert rsub m

def boundCert (T : CertTree) (m : ℕ) : ℕ :=
  max (lookupCert T m) (selfridgeLB m)

inductive NodeInCert (n r : ℕ) (ps : List (ℕ × ℕ)) : CertTree → Prop where
  | here (l rsub : CertTree) : NodeInCert n r ps (.node n r ps l rsub)
  | left {n' r' ps' l rsub} : NodeInCert n r ps l → NodeInCert n r ps (.node n' r' ps' l rsub)
  | right {n' r' ps' l rsub} : NodeInCert n r ps rsub → NodeInCert n r ps (.node n' r' ps' l rsub)

lemma lookupCert_spec (T : CertTree) (m r : ℕ) (h : lookupCert T m = r) (hr : 0 < r) :
    ∃ ps, NodeInCert m r ps T := by
  induction T with
  | leaf =>
    simp only [lookupCert] at h
    omega
  | node n r' ps l rsub ihl ihr =>
    unfold lookupCert at h
    cases heq : (m == n)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hlt : Nat.blt m n
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨ps', hn⟩ := ihr h
        exact ⟨ps', NodeInCert.right hn⟩
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨ps', hn⟩ := ihl h
        exact ⟨ps', NodeInCert.left hn⟩
    · simp only [heq, ↓reduceIte] at h
      have hmn : m = n := by simpa using heq
      subst hmn
      subst h
      exact ⟨ps, NodeInCert.here l rsub⟩

lemma one_step_lower_bound
    (hmain : ∀ n i : ℕ, 1 < i → i < n → complexity (n - 1) + 1 ≤ complexity (n - i) + complexity i)
    (n r : ℕ) (hn : 2 ≤ n)
    (hpred : r ≤ complexity (n - 1) + 1)
    (hmul : ∀ d q : ℕ, 1 < d → 1 < q → d * q = n → r ≤ complexity d + complexity q) :
    r ≤ complexity n := by
  obtain ⟨e, hv, hc⟩ := complexity_mem n (by omega)
  cases e with
  | one =>
    simp only [Expr.value] at hv
    omega
  | add a b =>
    simp only [Expr.value] at hv
    simp only [Expr.cost] at hc
    have ha := expr_value_pos a
    have hb := expr_value_pos b
    have hca : complexity a.value ≤ a.cost := complexity_le_of_expr a
    have hcb : complexity b.value ≤ b.cost := complexity_le_of_expr b
    by_cases hb1 : b.value = 1
    · have ha' : a.value = n - 1 := by omega
      have hbc : 1 ≤ b.cost := expr_cost_pos b
      rw [ha'] at hca
      omega
    · have hlt1 : 1 < b.value := by omega
      have hltn : b.value < n := by omega
      have hstep := hmain n b.value hlt1 hltn
      have ha' : n - b.value = a.value := by omega
      rw [ha'] at hstep
      omega
  | mul a b =>
    simp only [Expr.value] at hv
    simp only [Expr.cost] at hc
    have ha := expr_value_pos a
    have hb := expr_value_pos b
    have hca : complexity a.value ≤ a.cost := complexity_le_of_expr a
    have hcb : complexity b.value ≤ b.cost := complexity_le_of_expr b
    by_cases ha1 : a.value = 1
    · have hb' : b.value = n := by rw [ha1, Nat.one_mul] at hv; exact hv
      have hac : 1 ≤ a.cost := expr_cost_pos a
      rw [hb'] at hcb
      omega
    · by_cases hb1 : b.value = 1
      · have ha' : a.value = n := by rw [hb1, Nat.mul_one] at hv; exact hv
        have hbc : 1 ≤ b.cost := expr_cost_pos b
        rw [ha'] at hca
        omega
      · have hm := hmul a.value b.value (by omega) (by omega) hv
        omega

def checkCertNode (root : CertTree) (pt : PrimeTree) (n r : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 n &&
  Nat.ble r (boundCert root (n - 1) + 1) &&
  (prodPE ps == n) &&
  ps.all (fun pe => memPrimeTree pt pe.1) &&
  (divisorsPE ps).all (fun d =>
    if Nat.blt 1 d && Nat.ble (d * d) n then
      Nat.ble r (boundCert root d + boundCert root (n / d))
    else true)

def checkCertTree (root : CertTree) (pt : PrimeTree) : CertTree → Bool
  | .leaf => true
  | .node n r ps l rsub =>
    checkCertNode root pt n r ps && checkCertTree root pt l && checkCertTree root pt rsub

lemma checkCertTree_spec (root : CertTree) (pt : PrimeTree) (T : CertTree)
    (h : checkCertTree root pt T = true) {n r ps} (hn : NodeInCert n r ps T) :
    checkCertNode root pt n r ps = true := by
  induction hn with
  | here l rsub =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact h.1.1
  | left _ ih =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact ih h.1.2
  | right _ ih =>
    simp only [checkCertTree, Bool.and_eq_true] at h
    exact ih h.2

lemma certTree_sound
    (hmain : ∀ n i : ℕ, 1 < i → i < n → complexity (n - 1) + 1 ≤ complexity (n - i) + complexity i)
    (root : CertTree) (pt : PrimeTree)
    (hpt : checkPrimeTree pt pt = true)
    (hct : checkCertTree root pt root = true) :
    ∀ m, 0 < m → boundCert root m ≤ complexity m := by
  have hprimes := primeTree_sound pt hpt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    unfold boundCert
    apply max_le _ (selfridgeLB_le_complexity m hm)
    cases hr : lookupCert root m with
    | zero => exact Nat.zero_le _
    | succ r0 =>
      obtain ⟨ps, hnode⟩ := lookupCert_spec root m (r0 + 1) hr (Nat.succ_pos r0)
      have hcn := checkCertTree_spec root pt root hct hnode
      simp only [checkCertNode, Bool.and_eq_true, List.all_eq_true] at hcn
      have hm2 : 2 ≤ m := Nat.ble_eq.mp hcn.1.1.1.1
      have hpredb : r0 + 1 ≤ boundCert root (m - 1) + 1 := Nat.ble_eq.mp hcn.1.1.1.2
      have hprod : prodPE ps = m := by simpa using hcn.1.1.2
      have hps_prime : ∀ x ∈ ps, Nat.Prime x.1 := fun x hx => hprimes x.1 (hcn.1.2 x hx)
      have hdivs := hcn.2
      apply one_step_lower_bound hmain m (r0 + 1) hm2
      · have ihpred := ih (m - 1) (by omega) (by omega)
        omega
      · intro d q hd1 hq1 hmul
        have hdlt : d < m := by nlinarith
        have hqlt : q < m := by nlinarith
        have ihd := ih d hdlt (by omega)
        have ihq := ih q hqlt (by omega)
        by_cases hdq : d ≤ q
        · have hd_dvd : d ∣ prodPE ps := by rw [hprod]; exact ⟨q, hmul.symm⟩
          have hd_mem : d ∈ divisorsPE ps := mem_divisorsPE ps hps_prime d hd_dvd
          have hcheck := hdivs d hd_mem
          have hdd : d * d ≤ m := by rw [← hmul]; exact Nat.mul_le_mul_left d hdq
          have hcond : Nat.blt 1 d = true ∧ Nat.ble (d * d) m = true :=
            ⟨Nat.blt_eq.mpr hd1, Nat.ble_eq.mpr hdd⟩
          rw [if_pos hcond] at hcheck
          have hle := Nat.ble_eq.mp hcheck
          have hdiv : m / d = q := by
            rw [← hmul, Nat.mul_div_cancel_left q (by omega)]
          rw [hdiv] at hle
          omega
        · have hqd : q ≤ d := by omega
          have hq_dvd : q ∣ prodPE ps := by rw [hprod]; exact ⟨d, by rw [Nat.mul_comm, hmul]⟩
          have hq_mem : q ∈ divisorsPE ps := mem_divisorsPE ps hps_prime q hq_dvd
          have hcheck := hdivs q hq_mem
          have hqq : q * q ≤ m := by rw [← hmul]; exact Nat.mul_le_mul_right q hqd
          have hcond : Nat.blt 1 q = true ∧ Nat.ble (q * q) m = true :=
            ⟨Nat.blt_eq.mpr hq1, Nat.ble_eq.mpr hqq⟩
          rw [if_pos hcond] at hcheck
          have hle := Nat.ble_eq.mp hcheck
          have hdiv : m / q = d := by
            rw [← hmul, Nat.mul_div_cancel d (by omega)]
          rw [hdiv] at hle
          omega

def primeTree : PrimeTree :=
  (PN 1279 3 [(2,1),(3,2),(71,1)] (PN 281 3 [(2,3),(5,1),(7,1)] (PN 109 6 [(2,2),(3,3)] (PN 47 5 [(2,1),(23,1)] (PN 19 2 [(2,1),(3,2)] (PN 7 3 [(2,1),(3,1)] (PN 3 2 [(2,1)] (PN 2 1 [] PL PL) (PN 5 2 [(2,2)] PL PL)) (PN 13 2 [(2,2),(3,1)] (PN 11 2 [(2,1),(5,1)] PL PL) (PN 17 3 [(2,4)] PL PL))) (PN 37 2 [(2,2),(3,2)] (PN 29 2 [(2,2),(7,1)] (PN 23 5 [(2,1),(11,1)] PL PL) (PN 31 3 [(2,1),(3,1),(5,1)] PL PL)) (PN 43 3 [(2,1),(3,1),(7,1)] (PN 41 6 [(2,3),(5,1)] PL PL) PL))) (PN 79 3 [(2,1),(3,1),(13,1)] (PN 67 2 [(2,1),(3,1),(11,1)] (PN 59 2 [(2,1),(29,1)] (PN 53 2 [(2,2),(13,1)] PL PL) (PN 61 2 [(2,2),(3,1),(5,1)] PL PL)) (PN 73 5 [(2,3),(3,2)] (PN 71 7 [(2,1),(5,1),(7,1)] PL PL) PL)) (PN 101 2 [(2,2),(5,2)] (PN 89 3 [(2,3),(11,1)] (PN 83 2 [(2,1),(41,1)] PL PL) (PN 97 5 [(2,5),(3,1)] PL PL)) (PN 107 2 [(2,1),(53,1)] (PN 103 5 [(2,1),(3,1),(17,1)] PL PL) PL)))) (PN 193 5 [(2,6),(3,1)] (PN 151 6 [(2,1),(3,1),(5,2)] (PN 137 3 [(2,3),(17,1)] (PN 127 3 [(2,1),(3,2),(7,1)] (PN 113 3 [(2,4),(7,1)] PL PL) (PN 131 2 [(2,1),(5,1),(13,1)] PL PL)) (PN 149 2 [(2,2),(37,1)] (PN 139 2 [(2,1),(3,1),(23,1)] PL PL) PL)) (PN 173 2 [(2,2),(43,1)] (PN 163 2 [(2,1),(3,4)] (PN 157 5 [(2,2),(3,1),(13,1)] PL PL) (PN 167 5 [(2,1),(83,1)] PL PL)) (PN 191 19 [(2,1),(5,1),(19,1)] (PN 179 2 [(2,1),(89,1)] PL PL) PL))) (PN 233 3 [(2,3),(29,1)] (PN 223 3 [(2,1),(3,1),(37,1)] (PN 199 3 [(2,1),(3,2),(11,1)] (PN 197 2 [(2,2),(7,2)] PL PL) (PN 211 2 [(2,1),(3,1),(5,1),(7,1)] PL PL)) (PN 229 6 [(2,2),(3,1),(19,1)] (PN 227 2 [(2,1),(113,1)] PL PL) PL)) (PN 269 2 [(2,2),(67,1)] (PN 241 7 [(2,4),(3,1),(5,1)] (PN 239 7 [(2,1),(7,1),(17,1)] PL PL) (PN 257 3 [(2,8)] PL PL)) (PN 277 5 [(2,2),(3,1),(23,1)] (PN 271 6 [(2,1),(3,3),(5,1)] PL PL) PL))))) (PN 619 2 [(2,1),(3,1),(103,1)] (PN 443 2 [(2,1),(13,1),(17,1)] (PN 359 7 [(2,1),(179,1)] (PN 313 10 [(2,3),(3,1),(13,1)] (PN 293 2 [(2,2),(73,1)] (PN 283 3 [(2,1),(3,1),(47,1)] PL PL) (PN 307 5 [(2,1),(3,2),(17,1)] PL PL)) (PN 331 3 [(2,1),(3,1),(5,1),(11,1)] (PN 317 2 [(2,2),(79,1)] PL PL) (PN 347 2 [(2,1),(173,1)] PL PL))) (PN 401 3 [(2,4),(5,2)] (PN 379 2 [(2,1),(3,3),(7,1)] (PN 367 6 [(2,1),(3,1),(61,1)] PL PL) (PN 383 5 [(2,1),(191,1)] PL PL)) (PN 439 15 [(2,1),(3,1),(73,1)] (PN 433 5 [(2,4),(3,3)] PL PL) PL))) (PN 509 2 [(2,2),(127,1)] (PN 487 3 [(2,1),(3,5)] (PN 457 13 [(2,3),(3,1),(19,1)] (PN 449 3 [(2,6),(7,1)] PL PL) (PN 461 2 [(2,2),(5,1),(23,1)] PL PL)) (PN 499 7 [(2,1),(3,1),(83,1)] (PN 491 2 [(2,1),(5,1),(7,2)] PL PL) PL)) (PN 569 3 [(2,3),(71,1)] (PN 541 2 [(2,2),(3,3),(5,1)] (PN 521 3 [(2,3),(5,1),(13,1)] PL PL) (PN 563 2 [(2,1),(281,1)] PL PL)) (PN 599 7 [(2,1),(13,1),(23,1)] (PN 587 2 [(2,1),(293,1)] PL PL) PL)))) (PN 937 5 [(2,3),(3,2),(13,1)] (PN 751 3 [(2,1),(3,1),(5,3)] (PN 673 5 [(2,5),(3,1),(7,1)] (PN 653 2 [(2,2),(163,1)] (PN 631 3 [(2,1),(3,2),(5,1),(7,1)] PL PL) (PN 661 2 [(2,2),(3,1),(5,1),(11,1)] PL PL)) (PN 709 2 [(2,2),(3,1),(59,1)] (PN 701 2 [(2,2),(5,2),(7,1)] PL PL) PL)) (PN 811 3 [(2,1),(3,4),(5,1)] (PN 787 2 [(2,1),(3,1),(131,1)] (PN 773 2 [(2,2),(193,1)] PL PL) (PN 797 2 [(2,2),(199,1)] PL PL)) (PN 911 17 [(2,1),(5,1),(7,1),(13,1)] (PN 881 3 [(2,4),(5,1),(11,1)] PL PL) PL))) (PN 1151 17 [(2,1),(5,2),(23,1)] (PN 1051 7 [(2,1),(3,1),(5,2),(7,1)] (PN 997 7 [(2,2),(3,1),(83,1)] (PN 967 5 [(2,1),(3,1),(7,1),(23,1)] PL PL) (PN 1019 2 [(2,1),(509,1)] PL PL)) (PN 1109 2 [(2,2),(277,1)] (PN 1063 3 [(2,1),(3,2),(59,1)] PL PL) PL)) (PN 1229 2 [(2,2),(307,1)] (PN 1193 3 [(2,3),(149,1)] (PN 1163 5 [(2,1),(7,1),(83,1)] PL PL) (PN 1201 11 [(2,4),(3,1),(5,2)] PL PL)) (PN 1277 2 [(2,2),(11,1),(29,1)] (PN 1237 2 [(2,2),(3,1),(103,1)] PL PL) PL)))))) (PN 8783 5 [(2,1),(4391,1)] (PN 2441 6 [(2,3),(5,1),(61,1)] (PN 1777 5 [(2,4),(3,1),(37,1)] (PN 1453 2 [(2,2),(3,1),(11,2)] (PN 1361 3 [(2,4),(5,1),(17,1)] (PN 1307 2 [(2,1),(653,1)] (PN 1301 2 [(2,2),(5,2),(13,1)] PL PL) (PN 1321 13 [(2,3),(3,1),(5,1),(11,1)] PL PL)) (PN 1427 2 [(2,1),(23,1),(31,1)] (PN 1381 2 [(2,2),(3,1),(5,1),(23,1)] PL PL) (PN 1429 6 [(2,2),(3,1),(7,1),(17,1)] PL PL))) (PN 1583 5 [(2,1),(7,1),(113,1)] (PN 1543 5 [(2,1),(3,1),(257,1)] (PN 1499 2 [(2,1),(7,1),(107,1)] PL PL) (PN 1549 2 [(2,2),(3,2),(43,1)] PL PL)) (PN 1733 2 [(2,2),(433,1)] (PN 1597 11 [(2,2),(3,1),(7,1),(19,1)] PL PL) PL))) (PN 2039 7 [(2,1),(1019,1)] (PN 1933 5 [(2,2),(3,1),(7,1),(23,1)] (PN 1871 14 [(2,1),(5,1),(11,1),(17,1)] (PN 1801 11 [(2,3),(3,2),(5,2)] PL PL) (PN 1873 10 [(2,4),(3,2),(13,1)] PL PL)) (PN 1993 5 [(2,3),(3,1),(83,1)] (PN 1949 2 [(2,2),(487,1)] PL PL) PL)) (PN 2287 19 [(2,1),(3,2),(127,1)] (PN 2129 3 [(2,4),(7,1),(19,1)] (PN 2111 7 [(2,1),(5,1),(211,1)] PL PL) (PN 2251 7 [(2,1),(3,2),(5,3)] PL PL)) (PN 2417 3 [(2,4),(151,1)] (PN 2341 7 [(2,2),(3,2),(5,1),(13,1)] PL PL) PL)))) (PN 3467 2 [(2,1),(1733,1)] (PN 3049 11 [(2,3),(3,1),(127,1)] (PN 2749 6 [(2,2),(3,1),(229,1)] (PN 2591 7 [(2,1),(5,1),(7,1),(37,1)] (PN 2543 5 [(2,1),(31,1),(41,1)] PL PL) (PN 2657 3 [(2,5),(83,1)] PL PL)) (PN 2999 17 [(2,1),(1499,1)] (PN 2857 11 [(2,3),(3,1),(7,1),(17,1)] PL PL) PL)) (PN 3253 2 [(2,2),(3,1),(271,1)] (PN 3217 5 [(2,4),(3,1),(67,1)] (PN 3167 5 [(2,1),(1583,1)] PL PL) (PN 3229 6 [(2,2),(3,1),(269,1)] PL PL)) (PN 3361 22 [(2,5),(3,1),(5,1),(7,1)] (PN 3299 2 [(2,1),(17,1),(97,1)] PL PL) PL))) (PN 5087 5 [(2,1),(2543,1)] (PN 4337 3 [(2,4),(271,1)] (PN 3851 2 [(2,1),(5,2),(7,1),(11,1)] (PN 3637 2 [(2,2),(3,2),(101,1)] PL PL) (PN 4079 11 [(2,1),(2039,1)] PL PL)) (PN 4973 2 [(2,2),(11,1),(113,1)] (PN 4391 14 [(2,1),(5,1),(439,1)] PL PL) PL)) (PN 7069 2 [(2,2),(3,1),(19,1),(31,1)] (PN 6427 3 [(2,1),(3,3),(7,1),(17,1)] (PN 6043 5 [(2,1),(3,1),(19,1),(53,1)] PL PL) (PN 6971 2 [(2,1),(5,1),(17,1),(41,1)] PL PL)) (PN 7507 2 [(2,1),(3,3),(139,1)] (PN 7207 3 [(2,1),(3,1),(1201,1)] PL PL) PL))))) (PN 59887 3 [(2,1),(3,3),(1109,1)] (PN 16493 2 [(2,2),(7,1),(19,1),(31,1)] (PN 12197 2 [(2,2),(3049,1)] (PN 10979 2 [(2,1),(11,1),(499,1)] (PN 9547 2 [(2,1),(3,1),(37,1),(43,1)] (PN 9521 3 [(2,4),(5,1),(7,1),(17,1)] PL PL) (PN 10273 10 [(2,5),(3,1),(107,1)] PL PL)) (PN 11261 2 [(2,2),(5,1),(563,1)] (PN 11071 3 [(2,1),(3,3),(5,1),(41,1)] PL PL) (PN 11731 3 [(2,1),(3,1),(5,1),(17,1),(23,1)] PL PL))) (PN 14321 3 [(2,4),(5,1),(179,1)] (PN 13513 5 [(2,3),(3,1),(563,1)] (PN 12917 2 [(2,2),(3229,1)] PL PL) (PN 13723 2 [(2,1),(3,1),(2287,1)] PL PL)) (PN 14639 11 [(2,1),(13,1),(563,1)] (PN 14419 2 [(2,1),(3,4),(89,1)] PL PL) PL))) (PN 33461 3 [(2,2),(5,1),(7,1),(239,1)] (PN 27737 3 [(2,3),(3467,1)] (PN 18427 2 [(2,1),(3,1),(37,1),(83,1)] (PN 16889 3 [(2,3),(2111,1)] PL PL) (PN 19483 2 [(2,1),(3,1),(17,1),(191,1)] PL PL)) (PN 32531 2 [(2,1),(5,1),(3253,1)] (PN 30029 2 [(2,2),(7507,1)] PL PL) PL)) (PN 38749 2 [(2,2),(3,1),(3229,1)] (PN 38189 2 [(2,2),(9547,1)] (PN 35851 2 [(2,1),(3,1),(5,2),(239,1)] PL PL) (PN 38609 3 [(2,4),(19,1),(127,1)] PL PL)) (PN 53777 3 [(2,4),(3361,1)] (PN 46229 2 [(2,2),(7,1),(13,1),(127,1)] PL PL) PL)))) (PN 219587 2 [(2,1),(109793,1)] (PN 109793 3 [(2,5),(47,1),(73,1)] (PN 94109 2 [(2,2),(7,1),(3361,1)] (PN 76379 2 [(2,1),(38189,1)] (PN 65063 5 [(2,1),(32531,1)] PL PL) (PN 83653 5 [(2,2),(3,1),(6971,1)] PL PL)) (PN 105401 3 [(2,3),(5,2),(17,1),(31,1)] (PN 101347 2 [(2,1),(3,1),(7,1),(19,1),(127,1)] PL PL) PL)) (PN 155003 2 [(2,1),(19,1),(4079,1)] (PN 135131 2 [(2,1),(5,1),(13513,1)] (PN 130127 5 [(2,1),(65063,1)] PL PL) (PN 146389 10 [(2,2),(3,1),(11,1),(1109,1)] PL PL)) (PN 159701 2 [(2,2),(5,2),(1597,1)] (PN 156151 3 [(2,1),(3,2),(5,2),(347,1)] PL PL) PL))) (PN 2108059 2 [(2,1),(3,1),(351343,1)] (PN 585569 3 [(2,5),(29,1),(631,1)] (PN 351343 3 [(2,1),(3,2),(131,1),(149,1)] (PN 351341 2 [(2,2),(5,1),(11,1),(1597,1)] PL PL) (PN 554753 3 [(2,8),(11,1),(197,1)] PL PL)) (PN 878359 3 [(2,1),(3,1),(13,1),(11261,1)] (PN 702683 2 [(2,1),(351341,1)] PL PL) PL)) (PN 7026871 3 [(2,1),(3,1),(5,1),(71,1),(3299,1)] (PN 3513431 11 [(2,1),(5,1),(351343,1)] (PN 2342287 3 [(2,1),(3,2),(130127,1)] PL PL) (PN 5270149 2 [(2,2),(3,2),(13,1),(11261,1)] PL PL)) (PN 21080617 7 [(2,3),(3,1),(878359,1)] (PN 21080611 2 [(2,1),(3,2),(5,1),(71,1),(3299,1)] PL PL) PL)))))))

def certT0 : CertTree :=
  (CN 138 15 [(2,1),(3,1),(23,1)] (CN 78 13 [(2,1),(3,1),(13,1)] (CN 51 12 [(3,1),(17,1)] (CN 34 11 [(2,1),(17,1)] (CN 25 10 [(5,2)] (CN 22 10 [(2,1),(11,1)] (CN 17 9 [(17,1)] (CN 11 8 [(11,1)] CL CL) CL) (CN 23 11 [(23,1)] CL CL)) (CN 31 11 [(31,1)] (CN 29 11 [(29,1)] (CN 26 10 [(2,1),(13,1)] CL CL) CL) (CN 33 11 [(3,1),(11,1)] CL CL))) (CN 46 12 [(2,1),(23,1)] (CN 43 12 [(43,1)] (CN 41 12 [(41,1)] (CN 35 11 [(5,1),(7,1)] CL CL) CL) (CN 44 12 [(2,2),(11,1)] CL CL)) (CN 49 12 [(7,2)] (CN 47 13 [(47,1)] CL CL) (CN 50 12 [(2,1),(5,2)] CL CL)))) (CN 68 13 [(2,2),(17,1)] (CN 61 13 [(61,1)] (CN 58 13 [(2,1),(29,1)] (CN 53 13 [(53,1)] (CN 52 12 [(2,2),(13,1)] CL CL) CL) (CN 59 13 [(59,1)] CL CL)) (CN 66 13 [(2,1),(3,1),(11,1)] (CN 65 13 [(5,1),(13,1)] (CN 62 13 [(2,1),(31,1)] CL CL) CL) (CN 67 14 [(67,1)] CL CL))) (CN 74 13 [(2,1),(37,1)] (CN 71 14 [(71,1)] (CN 70 13 [(2,1),(5,1),(7,1)] (CN 69 14 [(3,1),(23,1)] CL CL) CL) (CN 73 13 [(73,1)] CL CL)) (CN 76 13 [(2,2),(19,1)] (CN 75 13 [(3,1),(5,2)] CL CL) (CN 77 14 [(7,1),(11,1)] CL CL))))) (CN 105 14 [(3,1),(5,1),(7,1)] (CN 92 14 [(2,2),(23,1)] (CN 86 14 [(2,1),(43,1)] (CN 83 14 [(83,1)] (CN 80 13 [(2,4),(5,1)] (CN 79 14 [(79,1)] CL CL) CL) (CN 85 14 [(5,1),(17,1)] CL CL)) (CN 89 14 [(89,1)] (CN 88 14 [(2,3),(11,1)] (CN 87 14 [(3,1),(29,1)] CL CL) CL) (CN 91 14 [(7,1),(13,1)] CL CL))) (CN 99 14 [(3,2),(11,1)] (CN 95 14 [(5,1),(19,1)] (CN 94 15 [(2,1),(47,1)] (CN 93 14 [(3,1),(31,1)] CL CL) CL) (CN 98 14 [(2,1),(7,2)] CL CL)) (CN 103 15 [(103,1)] (CN 102 14 [(2,1),(3,1),(17,1)] CL CL) (CN 104 14 [(2,3),(13,1)] CL CL)))) (CN 123 15 [(3,1),(41,1)] (CN 116 15 [(2,2),(29,1)] (CN 113 15 [(113,1)] (CN 107 15 [(107,1)] (CN 106 14 [(2,1),(53,1)] CL CL) CL) (CN 115 15 [(5,1),(23,1)] CL CL)) (CN 121 15 [(11,2)] (CN 119 15 [(7,1),(17,1)] (CN 118 15 [(2,1),(59,1)] CL CL) CL) (CN 122 15 [(2,1),(61,1)] CL CL))) (CN 133 15 [(7,1),(19,1)] (CN 130 15 [(2,1),(5,1),(13,1)] (CN 127 15 [(127,1)] (CN 125 15 [(5,3)] CL CL) CL) (CN 131 16 [(131,1)] CL CL)) (CN 136 15 [(2,3),(17,1)] (CN 134 16 [(2,1),(67,1)] CL CL) (CN 137 16 [(137,1)] CL CL)))))) (CN 208 16 [(2,4),(13,1)] (CN 161 16 [(7,1),(23,1)] (CN 152 15 [(2,3),(19,1)] (CN 146 15 [(2,1),(73,1)] (CN 141 16 [(3,1),(47,1)] (CN 140 15 [(2,2),(5,1),(7,1)] (CN 139 16 [(139,1)] CL CL) CL) (CN 142 16 [(2,1),(71,1)] CL CL)) (CN 149 16 [(149,1)] (CN 148 15 [(2,2),(37,1)] (CN 147 15 [(3,1),(7,2)] CL CL) CL) (CN 150 15 [(2,1),(3,1),(5,2)] CL CL))) (CN 157 15 [(157,1)] (CN 155 15 [(5,1),(31,1)] (CN 154 15 [(2,1),(7,1),(11,1)] (CN 153 15 [(3,2),(17,1)] CL CL) CL) (CN 156 15 [(2,2),(3,1),(13,1)] CL CL)) (CN 159 16 [(3,1),(53,1)] (CN 158 15 [(2,1),(79,1)] CL CL) (CN 160 15 [(2,5),(5,1)] CL CL)))) (CN 188 16 [(2,2),(47,1)] (CN 177 16 [(3,1),(59,1)] (CN 175 16 [(5,2),(7,1)] (CN 174 16 [(2,1),(3,1),(29,1)] (CN 166 16 [(2,1),(83,1)] CL CL) CL) (CN 176 16 [(2,4),(11,1)] CL CL)) (CN 183 16 [(3,1),(61,1)] (CN 179 16 [(179,1)] (CN 178 16 [(2,1),(89,1)] CL CL) CL) (CN 187 16 [(11,1),(17,1)] CL CL))) (CN 203 16 [(7,1),(29,1)] (CN 199 16 [(199,1)] (CN 197 17 [(197,1)] (CN 196 16 [(2,2),(7,2)] CL CL) CL) (CN 201 16 [(3,1),(67,1)] CL CL)) (CN 205 17 [(5,1),(41,1)] (CN 204 16 [(2,2),(3,1),(17,1)] CL CL) (CN 206 16 [(2,1),(103,1)] CL CL))))) (CN 232 17 [(2,3),(29,1)] (CN 221 17 [(13,1),(17,1)] (CN 214 16 [(2,1),(107,1)] (CN 212 16 [(2,2),(53,1)] (CN 210 16 [(2,1),(3,1),(5,1),(7,1)] (CN 209 17 [(11,1),(19,1)] CL CL) CL) (CN 213 17 [(3,1),(71,1)] CL CL)) (CN 219 16 [(3,1),(73,1)] (CN 218 16 [(2,1),(109,1)] (CN 215 16 [(5,1),(43,1)] CL CL) CL) (CN 220 16 [(2,2),(5,1),(11,1)] CL CL))) (CN 228 16 [(2,2),(3,1),(19,1)] (CN 224 16 [(2,5),(7,1)] (CN 223 16 [(223,1)] (CN 222 16 [(2,1),(3,1),(37,1)] CL CL) CL) (CN 225 16 [(3,2),(5,2)] CL CL)) (CN 230 17 [(2,1),(5,1),(23,1)] (CN 229 17 [(229,1)] CL CL) (CN 231 16 [(3,1),(7,1),(11,1)] CL CL)))) (CN 249 17 [(3,1),(83,1)] (CN 239 16 [(239,1)] (CN 237 16 [(3,1),(79,1)] (CN 236 16 [(2,2),(59,1)] (CN 234 16 [(2,1),(3,2),(13,1)] CL CL) CL) (CN 238 17 [(2,1),(7,1),(17,1)] CL CL)) (CN 241 16 [(241,1)] (CN 240 16 [(2,4),(3,1),(5,1)] CL CL) (CN 242 16 [(2,1),(11,2)] CL CL))) (CN 261 17 [(3,2),(29,1)] (CN 254 17 [(2,1),(127,1)] (CN 253 17 [(11,1),(23,1)] (CN 250 17 [(2,1),(5,3)] CL CL) CL) (CN 255 17 [(3,1),(5,1),(17,1)] CL CL)) (CN 266 17 [(2,1),(7,1),(19,1)] (CN 262 18 [(2,1),(131,1)] CL CL) (CN 267 17 [(3,1),(89,1)] CL CL)))))))

def certT1 : CertTree :=
  (CN 464 18 [(2,4),(29,1)] (CN 369 18 [(3,2),(41,1)] (CN 313 18 [(313,1)] (CN 296 17 [(2,3),(37,1)] (CN 282 17 [(2,1),(3,1),(47,1)] (CN 278 18 [(2,1),(139,1)] (CN 277 17 [(277,1)] (CN 271 17 [(271,1)] CL CL) CL) (CN 281 17 [(281,1)] CL CL)) (CN 285 17 [(3,1),(5,1),(19,1)] (CN 284 17 [(2,2),(71,1)] (CN 283 17 [(283,1)] CL CL) CL) (CN 289 17 [(17,2)] CL CL))) (CN 306 17 [(2,1),(3,2),(17,1)] (CN 299 18 [(13,1),(23,1)] (CN 298 18 [(2,1),(149,1)] (CN 297 17 [(3,3),(11,1)] CL CL) CL) (CN 304 17 [(2,4),(19,1)] CL CL)) (CN 309 17 [(3,1),(103,1)] (CN 307 18 [(307,1)] CL CL) (CN 312 17 [(2,3),(3,1),(13,1)] CL CL)))) (CN 347 18 [(347,1)] (CN 319 17 [(11,1),(29,1)] (CN 317 18 [(317,1)] (CN 316 17 [(2,2),(79,1)] (CN 315 17 [(3,2),(5,1),(7,1)] CL CL) CL) (CN 318 17 [(2,1),(3,1),(53,1)] CL CL)) (CN 322 18 [(2,1),(7,1),(23,1)] (CN 321 18 [(3,1),(107,1)] (CN 320 17 [(2,6),(5,1)] CL CL) CL) (CN 323 18 [(17,1),(19,1)] CL CL))) (CN 357 18 [(3,1),(7,1),(17,1)] (CN 354 18 [(2,1),(3,1),(59,1)] (CN 352 18 [(2,5),(11,1)] (CN 348 18 [(2,2),(3,1),(29,1)] CL CL) CL) (CN 355 19 [(5,1),(71,1)] CL CL)) (CN 361 18 [(19,2)] (CN 358 18 [(2,1),(179,1)] CL CL) (CN 367 18 [(367,1)] CL CL))))) (CN 433 18 [(433,1)] (CN 407 19 [(11,1),(37,1)] (CN 392 18 [(2,3),(7,2)] (CN 379 18 [(379,1)] (CN 375 18 [(3,1),(5,3)] (CN 374 18 [(2,1),(11,1),(17,1)] CL CL) CL) (CN 383 18 [(383,1)] CL CL)) (CN 402 18 [(2,1),(3,1),(67,1)] (CN 394 19 [(2,1),(197,1)] (CN 393 19 [(3,1),(131,1)] CL CL) CL) (CN 406 18 [(2,1),(7,1),(29,1)] CL CL))) (CN 418 19 [(2,1),(11,1),(19,1)] (CN 416 18 [(2,5),(13,1)] (CN 411 19 [(3,1),(137,1)] (CN 410 18 [(2,1),(5,1),(41,1)] CL CL) CL) (CN 417 19 [(3,1),(139,1)] CL CL)) (CN 426 19 [(2,1),(3,1),(71,1)] (CN 425 18 [(5,2),(17,1)] CL CL) (CN 428 18 [(2,2),(107,1)] CL CL)))) (CN 448 18 [(2,6),(7,1)] (CN 443 20 [(443,1)] (CN 441 18 [(3,2),(7,2)] (CN 440 18 [(2,3),(5,1),(11,1)] (CN 436 18 [(2,2),(109,1)] CL CL) CL) (CN 442 19 [(2,1),(13,1),(17,1)] CL CL)) (CN 446 18 [(2,1),(223,1)] (CN 444 18 [(2,2),(3,1),(37,1)] CL CL) (CN 447 19 [(3,1),(149,1)] CL CL))) (CN 458 18 [(2,1),(229,1)] (CN 456 18 [(2,3),(3,1),(19,1)] (CN 450 18 [(2,1),(3,2),(5,2)] (CN 449 19 [(449,1)] CL CL) CL) (CN 457 19 [(457,1)] CL CL)) (CN 460 19 [(2,2),(5,1),(23,1)] (CN 459 18 [(3,3),(17,1)] CL CL) (CN 461 20 [(461,1)] CL CL)))))) (CN 638 19 [(2,1),(11,1),(29,1)] (CN 564 19 [(2,2),(3,1),(47,1)] (CN 484 18 [(2,2),(11,2)] (CN 476 19 [(2,2),(7,1),(17,1)] (CN 474 18 [(2,1),(3,1),(79,1)] (CN 469 19 [(7,1),(67,1)] (CN 468 18 [(2,2),(3,2),(13,1)] CL CL) CL) (CN 475 18 [(5,2),(19,1)] CL CL)) (CN 482 18 [(2,1),(241,1)] (CN 481 18 [(13,1),(37,1)] (CN 477 19 [(3,2),(53,1)] CL CL) CL) (CN 483 19 [(3,1),(7,1),(23,1)] CL CL))) (CN 542 19 [(2,1),(271,1)] (CN 537 19 [(3,1),(179,1)] (CN 532 19 [(2,2),(7,1),(19,1)] (CN 524 19 [(2,2),(131,1)] CL CL) CL) (CN 541 19 [(541,1)] CL CL)) (CN 562 19 [(2,1),(281,1)] (CN 545 19 [(5,1),(109,1)] CL CL) (CN 563 20 [(563,1)] CL CL)))) (CN 608 19 [(2,5),(19,1)] (CN 596 19 [(2,2),(149,1)] (CN 569 20 [(569,1)] (CN 568 19 [(2,3),(71,1)] (CN 566 19 [(2,1),(283,1)] CL CL) CL) (CN 578 19 [(2,1),(17,2)] CL CL)) (CN 599 21 [(599,1)] (CN 598 20 [(2,1),(13,1),(23,1)] (CN 597 19 [(3,1),(199,1)] CL CL) CL) (CN 603 19 [(3,2),(67,1)] CL CL))) (CN 630 19 [(2,1),(3,2),(5,1),(7,1)] (CN 624 19 [(2,4),(3,1),(13,1)] (CN 619 19 [(619,1)] (CN 615 19 [(3,1),(5,1),(41,1)] CL CL) CL) (CN 625 19 [(5,4)] CL CL)) (CN 634 19 [(2,1),(317,1)] (CN 631 20 [(631,1)] CL CL) (CN 635 19 [(5,1),(127,1)] CL CL))))) (CN 709 20 [(709,1)] (CN 671 19 [(11,1),(61,1)] (CN 655 20 [(5,1),(131,1)] (CN 653 19 [(653,1)] (CN 642 19 [(2,1),(3,1),(107,1)] (CN 639 20 [(3,2),(71,1)] CL CL) CL) (CN 654 19 [(2,1),(3,1),(109,1)] CL CL)) (CN 662 19 [(2,1),(331,1)] (CN 661 20 [(661,1)] (CN 660 19 [(2,2),(3,1),(5,1),(11,1)] CL CL) CL) (CN 664 19 [(2,3),(83,1)] CL CL))) (CN 702 19 [(2,1),(3,3),(13,1)] (CN 695 19 [(5,1),(139,1)] (CN 687 20 [(3,1),(229,1)] (CN 686 19 [(2,1),(7,3)] CL CL) CL) (CN 697 19 [(17,1),(41,1)] CL CL)) (CN 704 19 [(2,6),(11,1)] (CN 703 19 [(19,1),(37,1)] CL CL) (CN 708 19 [(2,2),(3,1),(59,1)] CL CL)))) (CN 745 20 [(5,1),(149,1)] (CN 720 19 [(2,4),(3,2),(5,1)] (CN 713 19 [(23,1),(31,1)] (CN 711 19 [(3,2),(79,1)] (CN 710 21 [(2,1),(5,1),(71,1)] CL CL) CL) (CN 714 20 [(2,1),(3,1),(7,1),(17,1)] CL CL)) (CN 722 20 [(2,1),(19,2)] (CN 721 20 [(7,1),(103,1)] CL CL) (CN 726 19 [(2,1),(3,1),(11,2)] CL CL))) (CN 786 20 [(2,1),(3,1),(131,1)] (CN 750 20 [(2,1),(3,1),(5,3)] (CN 749 21 [(7,1),(107,1)] (CN 748 20 [(2,2),(11,1),(17,1)] CL CL) CL) (CN 759 20 [(3,1),(11,1),(23,1)] CL CL)) (CN 788 21 [(2,2),(197,1)] (CN 787 20 [(787,1)] CL CL) (CN 804 20 [(2,2),(3,1),(67,1)] CL CL)))))))

def certT2 : CertTree :=
  (CN 1406 21 [(2,1),(19,1),(37,1)] (CN 1083 21 [(3,1),(19,2)] (CN 920 20 [(2,3),(5,1),(23,1)] (CN 880 20 [(2,4),(5,1),(11,1)] (CN 836 21 [(2,2),(11,1),(19,1)] (CN 834 21 [(2,1),(3,1),(139,1)] (CN 833 20 [(7,2),(17,1)] (CN 820 20 [(2,2),(5,1),(41,1)] CL CL) CL) (CN 835 20 [(5,1),(167,1)] CL CL)) (CN 871 20 [(13,1),(67,1)] (CN 867 20 [(3,1),(17,2)] (CN 841 20 [(29,2)] CL CL) CL) (CN 872 20 [(2,3),(109,1)] CL CL))) (CN 895 20 [(5,1),(179,1)] (CN 889 21 [(7,1),(127,1)] (CN 888 20 [(2,3),(3,1),(37,1)] (CN 881 21 [(881,1)] CL CL) CL) (CN 894 20 [(2,1),(3,1),(149,1)] CL CL)) (CN 914 20 [(2,1),(457,1)] (CN 913 20 [(11,1),(83,1)] CL CL) (CN 916 20 [(2,2),(229,1)] CL CL)))) (CN 966 21 [(2,1),(3,1),(7,1),(23,1)] (CN 938 21 [(2,1),(7,1),(67,1)] (CN 936 20 [(2,3),(3,2),(13,1)] (CN 922 22 [(2,1),(461,1)] (CN 921 21 [(3,1),(307,1)] CL CL) CL) (CN 937 20 [(937,1)] CL CL)) (CN 963 21 [(3,2),(107,1)] (CN 962 20 [(2,1),(13,1),(37,1)] (CN 961 20 [(31,2)] CL CL) CL) (CN 965 20 [(5,1),(193,1)] CL CL))) (CN 1041 21 [(3,1),(347,1)] (CN 969 21 [(3,1),(17,1),(19,1)] (CN 968 20 [(2,3),(11,2)] (CN 967 22 [(967,1)] CL CL) CL) (CN 997 21 [(997,1)] CL CL)) (CN 1065 22 [(3,1),(5,1),(71,1)] (CN 1064 21 [(2,3),(7,1),(19,1)] CL CL) (CN 1071 21 [(3,2),(7,1),(17,1)] CL CL))))) (CN 1262 22 [(2,1),(631,1)] (CN 1139 23 [(17,1),(67,1)] (CN 1126 22 [(2,1),(563,1)] (CN 1109 21 [(1109,1)] (CN 1090 21 [(2,1),(5,1),(109,1)] (CN 1084 21 [(2,2),(271,1)] CL CL) CL) (CN 1125 21 [(3,2),(5,3)] CL CL)) (CN 1137 21 [(3,1),(379,1)] (CN 1133 22 [(11,1),(103,1)] (CN 1132 21 [(2,2),(283,1)] CL CL) CL) (CN 1138 22 [(2,1),(569,1)] CL CL))) (CN 1237 21 [(1237,1)] (CN 1230 21 [(2,1),(3,1),(5,1),(41,1)] (CN 1216 21 [(2,6),(19,1)] (CN 1206 21 [(2,1),(3,2),(67,1)] CL CL) CL) (CN 1233 21 [(3,2),(137,1)] CL CL)) (CN 1251 22 [(3,2),(139,1)] (CN 1250 21 [(2,1),(5,4)] CL CL) (CN 1261 21 [(13,1),(97,1)] CL CL)))) (CN 1342 21 [(2,1),(11,1),(61,1)] (CN 1306 21 [(2,1),(653,1)] (CN 1284 21 [(2,2),(3,1),(107,1)] (CN 1278 22 [(2,1),(3,2),(71,1)] (CN 1277 21 [(1277,1)] CL CL) CL) (CN 1301 21 [(1301,1)] CL CL)) (CN 1321 21 [(1321,1)] (CN 1307 22 [(1307,1)] CL CL) (CN 1322 22 [(2,1),(661,1)] CL CL))) (CN 1390 21 [(2,1),(5,1),(139,1)] (CN 1374 21 [(2,1),(3,1),(229,1)] (CN 1355 21 [(5,1),(271,1)] (CN 1343 22 [(17,1),(79,1)] CL CL) CL) (CN 1377 21 [(3,4),(17,1)] CL CL)) (CN 1394 21 [(2,1),(17,1),(41,1)] (CN 1391 22 [(13,1),(107,1)] CL CL) (CN 1404 21 [(2,2),(3,3),(13,1)] CL CL)))))) (CN 1933 22 [(1933,1)] (CN 1689 22 [(3,1),(563,1)] (CN 1453 21 [(1453,1)] (CN 1427 21 [(1427,1)] (CN 1411 21 [(17,1),(83,1)] (CN 1408 21 [(2,7),(11,1)] (CN 1407 22 [(3,1),(7,1),(67,1)] CL CL) CL) (CN 1422 21 [(2,1),(3,2),(79,1)] CL CL)) (CN 1435 21 [(5,1),(7,1),(41,1)] (CN 1429 23 [(1429,1)] (CN 1428 22 [(2,2),(3,1),(7,1),(17,1)] CL CL) CL) (CN 1444 21 [(2,2),(19,2)] CL CL))) (CN 1626 22 [(2,1),(3,1),(271,1)] (CN 1576 22 [(2,3),(197,1)] (CN 1572 22 [(2,2),(3,1),(131,1)] (CN 1549 22 [(1549,1)] CL CL) CL) (CN 1597 22 [(1597,1)] CL CL)) (CN 1651 22 [(13,1),(127,1)] (CN 1649 22 [(17,1),(97,1)] CL CL) (CN 1672 22 [(2,3),(11,1),(19,1)] CL CL)))) (CN 1871 22 [(1871,1)] (CN 1778 23 [(2,1),(7,1),(127,1)] (CN 1735 23 [(5,1),(347,1)] (CN 1734 22 [(2,1),(3,1),(17,2)] (CN 1715 22 [(5,1),(7,3)] CL CL) CL) (CN 1777 22 [(1777,1)] CL CL)) (CN 1844 23 [(2,2),(461,1)] (CN 1843 22 [(19,1),(97,1)] (CN 1788 22 [(2,2),(3,1),(149,1)] CL CL) CL) (CN 1845 22 [(3,2),(5,1),(41,1)] CL CL))) (CN 1893 22 [(3,1),(631,1)] (CN 1875 22 [(3,1),(5,4)] (CN 1873 23 [(1873,1)] (CN 1872 22 [(2,4),(3,2),(13,1)] CL CL) CL) (CN 1876 23 [(2,2),(7,1),(67,1)] CL CL)) (CN 1915 22 [(5,1),(383,1)] (CN 1905 22 [(3,1),(5,1),(127,1)] CL CL) (CN 1926 22 [(2,1),(3,2),(107,1)] CL CL))))) (CN 2166 23 [(2,1),(3,1),(19,2)] (CN 2033 23 [(19,1),(107,1)] (CN 1992 22 [(2,3),(3,1),(83,1)] (CN 1964 22 [(2,2),(491,1)] (CN 1949 22 [(1949,1)] (CN 1934 23 [(2,1),(967,1)] CL CL) CL) (CN 1965 23 [(3,1),(5,1),(131,1)] CL CL)) (CN 2014 22 [(2,1),(19,1),(53,1)] (CN 2013 22 [(3,1),(11,1),(61,1)] (CN 1993 23 [(1993,1)] CL CL) CL) (CN 2032 22 [(2,4),(127,1)] CL CL))) (CN 2129 23 [(2129,1)] (CN 2111 22 [(2111,1)] (CN 2110 22 [(2,1),(5,1),(211,1)] (CN 2101 22 [(11,1),(191,1)] CL CL) CL) (CN 2128 22 [(2,4),(7,1),(19,1)] CL CL)) (CN 2142 22 [(2,1),(3,2),(7,1),(17,1)] (CN 2130 24 [(2,1),(3,1),(5,1),(71,1)] CL CL) (CN 2165 22 [(5,1),(433,1)] CL CL)))) (CN 2287 23 [(2287,1)] (CN 2251 24 [(2251,1)] (CN 2235 23 [(3,1),(5,1),(149,1)] (CN 2168 22 [(2,3),(271,1)] (CN 2167 24 [(11,1),(197,1)] CL CL) CL) (CN 2250 23 [(2,1),(3,2),(5,3)] CL CL)) (CN 2277 23 [(3,2),(11,1),(23,1)] (CN 2252 24 [(2,2),(563,1)] CL CL) (CN 2278 24 [(2,1),(17,1),(67,1)] CL CL))) (CN 2460 23 [(2,2),(3,1),(5,1),(41,1)] (CN 2413 24 [(19,1),(127,1)] (CN 2412 23 [(2,2),(3,2),(67,1)] (CN 2341 23 [(2341,1)] CL CL) CL) (CN 2417 23 [(2417,1)] CL CL)) (CN 2495 23 [(5,1),(499,1)] (CN 2474 23 [(2,1),(1237,1)] CL CL) (CN 2497 23 [(11,1),(227,1)] CL CL)))))))

def certT3 : CertTree :=
  (CN 4305 24 [(3,1),(5,1),(7,1),(41,1)] (CN 3299 25 [(3299,1)] (CN 2813 23 [(29,1),(97,1)] (CN 2657 23 [(2657,1)] (CN 2602 23 [(2,1),(1301,1)] (CN 2524 24 [(2,2),(631,1)] (CN 2523 23 [(3,1),(29,2)] (CN 2502 24 [(2,1),(3,2),(139,1)] CL CL) CL) (CN 2573 23 [(31,1),(83,1)] CL CL)) (CN 2643 23 [(3,1),(881,1)] (CN 2614 24 [(2,1),(1307,1)] (CN 2613 23 [(3,1),(13,1),(67,1)] CL CL) CL) (CN 2644 24 [(2,2),(661,1)] CL CL))) (CN 2748 23 [(2,2),(3,1),(229,1)] (CN 2686 24 [(2,1),(17,1),(79,1)] (CN 2685 23 [(3,1),(5,1),(179,1)] (CN 2667 23 [(3,1),(7,1),(127,1)] CL CL) CL) (CN 2725 23 [(5,2),(109,1)] CL CL)) (CN 2808 23 [(2,3),(3,3),(13,1)] (CN 2749 24 [(2749,1)] CL CL) (CN 2809 24 [(53,2)] CL CL)))) (CN 3123 24 [(3,2),(347,1)] (CN 2858 24 [(2,1),(1429,1)] (CN 2816 23 [(2,8),(11,1)] (CN 2815 25 [(5,1),(563,1)] (CN 2814 24 [(2,1),(3,1),(7,1),(67,1)] CL CL) CL) (CN 2857 23 [(2857,1)] CL CL)) (CN 2889 24 [(3,3),(107,1)] (CN 2888 23 [(2,3),(19,2)] (CN 2870 23 [(2,1),(5,1),(7,1),(41,1)] CL CL) CL) (CN 2891 23 [(7,2),(59,1)] CL CL))) (CN 3229 24 [(3229,1)] (CN 3195 25 [(3,2),(5,1),(71,1)] (CN 3194 24 [(2,1),(1597,1)] (CN 3152 24 [(2,4),(197,1)] CL CL) CL) (CN 3213 24 [(3,3),(7,1),(17,1)] CL CL)) (CN 3253 25 [(3253,1)] (CN 3252 24 [(2,2),(3,1),(271,1)] CL CL) (CN 3298 24 [(2,1),(17,1),(97,1)] CL CL))))) (CN 3852 24 [(2,2),(3,2),(107,1)] (CN 3688 24 [(2,3),(461,1)] (CN 3430 24 [(2,1),(5,1),(7,3)] (CN 3361 24 [(3361,1)] (CN 3344 24 [(2,4),(11,1),(19,1)] (CN 3327 24 [(3,1),(1109,1)] CL CL) CL) (CN 3378 24 [(2,1),(3,1),(563,1)] CL CL)) (CN 3485 24 [(5,1),(17,1),(41,1)] (CN 3467 24 [(3467,1)] (CN 3431 25 [(47,1),(73,1)] CL CL) CL) (CN 3556 24 [(2,2),(7,1),(127,1)] CL CL))) (CN 3751 24 [(11,2),(31,1)] (CN 3743 25 [(19,1),(197,1)] (CN 3742 24 [(2,1),(1871,1)] (CN 3690 24 [(2,1),(3,2),(5,1),(41,1)] CL CL) CL) (CN 3745 24 [(5,1),(7,1),(107,1)] CL CL)) (CN 3753 25 [(3,3),(139,1)] (CN 3752 24 [(2,3),(7,1),(67,1)] CL CL) (CN 3786 24 [(2,1),(3,1),(631,1)] CL CL)))) (CN 4029 25 [(3,1),(17,1),(79,1)] (CN 3985 24 [(5,1),(797,1)] (CN 3893 24 [(17,1),(229,1)] (CN 3875 24 [(5,3),(31,1)] (CN 3868 24 [(2,2),(967,1)] CL CL) CL) (CN 3898 24 [(2,1),(1949,1)] CL CL)) (CN 4026 24 [(2,1),(3,1),(11,1),(61,1)] (CN 3986 25 [(2,1),(1993,1)] CL CL) (CN 4028 24 [(2,2),(19,1),(53,1)] CL CL))) (CN 4123 24 [(7,1),(19,1),(31,1)] (CN 4079 24 [(4079,1)] (CN 4066 25 [(2,1),(19,1),(107,1)] (CN 4065 24 [(3,1),(5,1),(271,1)] CL CL) CL) (CN 4117 24 [(23,1),(179,1)] CL CL)) (CN 4220 24 [(2,2),(5,1),(211,1)] (CN 4131 24 [(3,5),(17,1)] CL CL) (CN 4222 24 [(2,1),(2111,1)] CL CL)))))) (CN 5679 25 [(3,2),(631,1)] (CN 4948 25 [(2,2),(1237,1)] (CN 4627 25 [(7,1),(661,1)] (CN 4337 25 [(4337,1)] (CN 4334 26 [(2,1),(11,1),(197,1)] (CN 4333 25 [(7,1),(619,1)] (CN 4332 24 [(2,2),(3,1),(19,2)] CL CL) CL) (CN 4336 24 [(2,4),(271,1)] CL CL)) (CN 4556 25 [(2,2),(17,1),(67,1)] (CN 4504 25 [(2,3),(563,1)] (CN 4351 24 [(19,1),(229,1)] CL CL) CL) (CN 4574 25 [(2,1),(2287,1)] CL CL))) (CN 4834 25 [(2,1),(2417,1)] (CN 4825 25 [(5,2),(193,1)] (CN 4682 25 [(2,1),(2341,1)] (CN 4647 25 [(3,1),(1549,1)] CL CL) CL) (CN 4826 26 [(2,1),(19,1),(127,1)] CL CL)) (CN 4873 25 [(11,1),(443,1)] (CN 4835 26 [(5,1),(967,1)] CL CL) (CN 4879 25 [(7,1),(17,1),(41,1)] CL CL)))) (CN 5497 25 [(23,1),(239,1)] (CN 5146 25 [(2,1),(31,1),(83,1)] (CN 5048 26 [(2,3),(631,1)] (CN 5047 25 [(7,2),(103,1)] (CN 4953 25 [(3,1),(13,1),(127,1)] CL CL) CL) (CN 5087 25 [(5087,1)] CL CL)) (CN 5228 25 [(2,2),(1307,1)] (CN 5205 26 [(3,1),(5,1),(347,1)] (CN 5204 25 [(2,2),(1301,1)] CL CL) CL) (CN 5315 25 [(5,1),(1063,1)] CL CL))) (CN 5627 26 [(17,1),(331,1)] (CN 5618 26 [(2,1),(53,2)] (CN 5617 25 [(41,1),(137,1)] (CN 5498 26 [(2,1),(2749,1)] CL CL) CL) (CN 5626 25 [(2,1),(29,1),(97,1)] CL CL)) (CN 5629 26 [(13,1),(433,1)] (CN 5628 25 [(2,2),(3,1),(7,1),(67,1)] CL CL) (CN 5630 27 [(2,1),(5,1),(563,1)] CL CL))))) (CN 6488 25 [(2,3),(811,1)] (CN 6185 25 [(5,1),(1237,1)] (CN 5975 25 [(5,2),(239,1)] (CN 5716 26 [(2,2),(1429,1)] (CN 5715 25 [(3,2),(5,1),(127,1)] (CN 5699 25 [(41,1),(139,1)] CL CL) CL) (CN 5778 25 [(2,1),(3,3),(107,1)] CL CL)) (CN 6099 26 [(3,1),(19,1),(107,1)] (CN 6098 25 [(2,1),(3049,1)] (CN 6043 25 [(6043,1)] CL CL) CL) (CN 6137 25 [(17,1),(19,2)] CL CL))) (CN 6426 25 [(2,1),(3,3),(7,1),(17,1)] (CN 6330 25 [(2,1),(3,1),(5,1),(211,1)] (CN 6304 26 [(2,5),(197,1)] (CN 6303 25 [(3,1),(11,1),(191,1)] CL CL) CL) (CN 6334 25 [(2,1),(3167,1)] CL CL)) (CN 6457 25 [(11,1),(587,1)] (CN 6427 26 [(6427,1)] CL CL) (CN 6458 26 [(2,1),(3229,1)] CL CL)))) (CN 6889 26 [(83,2)] (CN 6722 26 [(2,1),(3361,1)] (CN 6506 27 [(2,1),(3253,1)] (CN 6505 26 [(5,1),(1301,1)] (CN 6504 25 [(2,3),(3,1),(271,1)] CL CL) CL) (CN 6598 26 [(2,1),(3299,1)] CL CL)) (CN 6861 26 [(3,1),(2287,1)] (CN 6756 26 [(2,2),(3,1),(563,1)] CL CL) (CN 6862 27 [(2,1),(47,1),(73,1)] CL CL))) (CN 7381 27 [(11,2),(61,1)] (CN 7319 26 [(13,1),(563,1)] (CN 6971 27 [(6971,1)] (CN 6970 26 [(2,1),(5,1),(17,1),(41,1)] CL CL) CL) (CN 7380 26 [(2,2),(3,2),(5,1),(41,1)] CL CL)) (CN 7486 27 [(2,1),(19,1),(197,1)] (CN 7485 26 [(3,1),(5,1),(499,1)] CL CL) (CN 7491 26 [(3,1),(11,1),(227,1)] CL CL)))))))

def certT4 : CertTree :=
  (CN 12661 28 [(11,1),(1151,1)] (CN 9896 27 [(2,3),(1237,1)] (CN 8445 27 [(3,1),(5,1),(563,1)] (CN 7973 28 [(7,1),(17,1),(67,1)] (CN 7796 26 [(2,2),(1949,1)] (CN 7572 26 [(2,2),(3,1),(631,1)] (CN 7507 28 [(7507,1)] (CN 7506 27 [(2,1),(3,3),(139,1)] CL CL) CL) (CN 7750 26 [(2,1),(5,3),(31,1)] CL CL)) (CN 7971 26 [(3,1),(2657,1)] (CN 7925 26 [(5,2),(317,1)] (CN 7807 26 [(37,1),(211,1)] CL CL) CL) (CN 7972 27 [(2,2),(1993,1)] CL CL))) (CN 8247 27 [(3,1),(2749,1)] (CN 8234 26 [(2,1),(23,1),(179,1)] (CN 8058 27 [(2,1),(3,1),(17,1),(79,1)] (CN 8057 26 [(7,1),(1151,1)] CL CL) CL) (CN 8246 26 [(2,1),(7,1),(19,1),(31,1)] CL CL)) (CN 8405 26 [(5,1),(41,2)] (CN 8365 26 [(5,1),(7,1),(239,1)] CL CL) (CN 8444 26 [(2,2),(2111,1)] CL CL)))) (CN 9149 28 [(7,1),(1307,1)] (CN 8668 28 [(2,2),(11,1),(197,1)] (CN 8666 26 [(2,1),(7,1),(619,1)] (CN 8611 27 [(79,1),(109,1)] (CN 8610 26 [(2,1),(3,1),(5,1),(7,1),(41,1)] CL CL) CL) (CN 8667 27 [(3,4),(107,1)] CL CL)) (CN 8675 28 [(5,2),(347,1)] (CN 8674 27 [(2,1),(4337,1)] (CN 8673 26 [(3,1),(7,2),(59,1)] CL CL) CL) (CN 9148 27 [(2,2),(2287,1)] CL CL))) (CN 9670 27 [(2,1),(5,1),(967,1)] (CN 9639 27 [(3,4),(7,1),(17,1)] (CN 9365 28 [(5,1),(1873,1)] (CN 9364 27 [(2,2),(2341,1)] CL CL) CL) (CN 9652 27 [(2,2),(19,1),(127,1)] CL CL)) (CN 9758 27 [(2,1),(7,1),(17,1),(41,1)] (CN 9737 27 [(7,1),(13,1),(107,1)] CL CL) (CN 9759 28 [(3,1),(3253,1)] CL CL))))) (CN 11260 29 [(2,2),(5,1),(563,1)] (CN 11095 27 [(5,1),(7,1),(317,1)] (CN 10273 27 [(10273,1)] (CN 10096 27 [(2,4),(631,1)] (CN 9981 27 [(3,2),(1109,1)] (CN 9897 28 [(3,1),(3299,1)] CL CL) CL) (CN 10174 27 [(2,1),(5087,1)] CL CL)) (CN 10456 27 [(2,3),(1307,1)] (CN 10293 28 [(3,1),(47,1),(73,1)] (CN 10292 27 [(2,2),(31,1),(83,1)] CL CL) CL) (CN 11071 27 [(11071,1)] CL CL))) (CN 11254 28 [(2,1),(17,1),(331,1)] (CN 11237 29 [(17,1),(661,1)] (CN 11236 28 [(2,2),(53,2)] (CN 11235 27 [(3,1),(5,1),(7,1),(107,1)] CL CL) CL) (CN 11253 27 [(3,1),(11,2),(31,1)] CL CL)) (CN 11258 27 [(2,1),(13,1),(433,1)] (CN 11255 29 [(5,1),(2251,1)] CL CL) (CN 11259 28 [(3,4),(139,1)] CL CL)))) (CN 12197 27 [(12197,1)] (CN 11679 27 [(3,1),(17,1),(229,1)] (CN 11556 27 [(2,2),(3,3),(107,1)] (CN 11432 27 [(2,3),(1429,1)] (CN 11261 30 [(11261,1)] CL CL) CL) (CN 11557 28 [(7,1),(13,1),(127,1)] CL CL)) (CN 12086 27 [(2,1),(6043,1)] (CN 11950 27 [(2,1),(5,2),(239,1)] (CN 11711 27 [(7,2),(239,1)] CL CL) CL) (CN 12087 28 [(3,2),(17,1),(79,1)] CL CL))) (CN 12393 27 [(3,6),(17,1)] (CN 12370 27 [(2,1),(5,1),(1237,1)] (CN 12199 29 [(11,1),(1109,1)] (CN 12198 28 [(2,1),(3,1),(19,1),(107,1)] CL CL) CL) (CN 12371 28 [(89,1),(139,1)] CL CL)) (CN 12608 28 [(2,6),(197,1)] (CN 12607 27 [(7,1),(1801,1)] CL CL) (CN 12660 27 [(2,2),(3,1),(5,1),(211,1)] CL CL)))))) (CN 16891 30 [(7,1),(19,1),(127,1)] (CN 14761 28 [(29,1),(509,1)] (CN 13512 28 [(2,3),(3,1),(563,1)] (CN 12917 29 [(12917,1)] (CN 12915 27 [(3,2),(5,1),(7,1),(41,1)] (CN 12854 27 [(2,1),(6427,1)] (CN 12668 27 [(2,2),(3167,1)] CL CL) CL) (CN 12916 28 [(2,2),(3229,1)] CL CL)) (CN 13053 27 [(3,1),(19,1),(229,1)] (CN 13012 28 [(2,2),(3253,1)] (CN 13011 27 [(3,1),(4337,1)] CL CL) CL) (CN 13444 28 [(2,2),(3361,1)] CL CL))) (CN 13942 29 [(2,1),(6971,1)] (CN 13724 29 [(2,2),(47,1),(73,1)] (CN 13723 28 [(13723,1)] (CN 13513 29 [(13513,1)] CL CL) CL) (CN 13941 28 [(3,2),(1549,1)] CL CL)) (CN 14638 28 [(2,1),(13,1),(563,1)] (CN 14167 28 [(31,1),(457,1)] CL CL) (CN 14639 29 [(14639,1)] CL CL)))) (CN 16468 28 [(2,2),(23,1),(179,1)] (CN 15614 28 [(2,1),(37,1),(211,1)] (CN 14972 29 [(2,2),(19,1),(197,1)] (CN 14971 28 [(11,1),(1361,1)] (CN 14762 29 [(2,1),(11,2),(61,1)] CL CL) CL) (CN 15014 28 [(2,1),(7507,1)] CL CL)) (CN 15946 29 [(2,1),(7,1),(17,1),(67,1)] (CN 15945 28 [(3,1),(5,1),(1063,1)] (CN 15615 29 [(3,2),(5,1),(347,1)] CL CL) CL) (CN 16265 28 [(5,1),(3253,1)] CL CL))) (CN 16730 28 [(2,1),(5,1),(7,1),(239,1)] (CN 16494 29 [(2,1),(3,1),(2749,1)] (CN 16493 28 [(16493,1)] (CN 16469 29 [(43,1),(383,1)] CL CL) CL) (CN 16495 30 [(5,1),(3299,1)] CL CL)) (CN 16889 28 [(16889,1)] (CN 16851 28 [(3,1),(41,1),(137,1)] CL CL) (CN 16890 29 [(2,1),(3,1),(5,1),(563,1)] CL CL))))) (CN 19374 28 [(2,1),(3,1),(3229,1)] (CN 18296 28 [(2,3),(2287,1)] (CN 17335 29 [(5,1),(3467,1)] (CN 17222 28 [(2,1),(79,1),(109,1)] (CN 17097 28 [(3,1),(41,1),(139,1)] (CN 16973 28 [(11,1),(1543,1)] CL CL) CL) (CN 17334 28 [(2,1),(3,4),(107,1)] CL CL)) (CN 17567 29 [(11,1),(1597,1)] (CN 17566 28 [(2,1),(8783,1)] (CN 17336 30 [(2,3),(11,1),(197,1)] CL CL) CL) (CN 17925 28 [(3,1),(5,2),(239,1)] CL CL))) (CN 19043 29 [(137,1),(139,1)] (CN 18299 31 [(29,1),(631,1)] (CN 18298 30 [(2,1),(7,1),(1307,1)] (CN 18297 29 [(3,2),(19,1),(107,1)] CL CL) CL) (CN 19042 28 [(2,1),(9521,1)] CL CL)) (CN 19339 28 [(83,1),(233,1)] (CN 19094 28 [(2,1),(9547,1)] CL CL) (CN 19340 29 [(2,2),(5,1),(967,1)] CL CL)))) (CN 19794 29 [(2,1),(3,1),(3299,1)] (CN 19517 29 [(29,1),(673,1)] (CN 19465 29 [(5,1),(17,1),(229,1)] (CN 19464 28 [(2,3),(3,1),(811,1)] (CN 19375 29 [(5,4),(31,1)] CL CL) CL) (CN 19516 28 [(2,2),(7,1),(17,1),(41,1)] CL CL)) (CN 19519 31 [(131,1),(149,1)] (CN 19518 30 [(2,1),(3,1),(3253,1)] CL CL) (CN 19664 28 [(2,4),(1229,1)] CL CL))) (CN 20912 29 [(2,4),(1307,1)] (CN 20586 30 [(2,1),(3,1),(47,1),(73,1)] (CN 20585 29 [(5,1),(23,1),(179,1)] (CN 20546 29 [(2,1),(10273,1)] CL CL) CL) (CN 20667 29 [(3,1),(83,2)] CL CL)) (CN 21755 29 [(5,1),(19,1),(229,1)] (CN 20913 30 [(3,1),(6971,1)] CL CL) (CN 22142 29 [(2,1),(11071,1)] CL CL)))))))

def certT5 : CertTree :=
  (CN 39038 33 [(2,1),(131,1),(149,1)] (CN 30819 30 [(3,1),(10273,1)] (CN 25459 29 [(7,1),(3637,1)] (CN 24175 31 [(5,2),(967,1)] (CN 22521 31 [(3,1),(7507,1)] (CN 22519 29 [(7,1),(3217,1)] (CN 22474 30 [(2,1),(17,1),(661,1)] (CN 22473 29 [(3,2),(11,1),(227,1)] CL CL) CL) (CN 22520 30 [(2,3),(5,1),(563,1)] CL CL)) (CN 24173 29 [(23,1),(1051,1)] (CN 23114 29 [(2,1),(7,1),(13,1),(127,1)] (CN 22522 32 [(2,1),(11261,1)] CL CL) CL) (CN 24174 30 [(2,1),(3,2),(17,1),(79,1)] CL CL))) (CN 25215 29 [(3,1),(5,1),(41,2)] (CN 24741 29 [(3,2),(2749,1)] (CN 24398 30 [(2,1),(11,1),(1109,1)] (CN 24397 29 [(31,1),(787,1)] CL CL) CL) (CN 24742 30 [(2,1),(89,1),(139,1)] CL CL)) (CN 25336 29 [(2,3),(3167,1)] (CN 25216 30 [(2,7),(197,1)] CL CL) (CN 25337 30 [(13,1),(1949,1)] CL CL)))) (CN 27884 30 [(2,2),(6971,1)] (CN 26024 30 [(2,3),(3253,1)] (CN 25834 31 [(2,1),(12917,1)] (CN 25833 30 [(3,1),(79,1),(109,1)] (CN 25832 29 [(2,3),(3229,1)] CL CL) CL) (CN 26023 29 [(53,1),(491,1)] CL CL)) (CN 26888 30 [(2,3),(3361,1)] (CN 26219 29 [(157,1),(167,1)] (CN 26025 31 [(3,1),(5,2),(347,1)] CL CL) CL) (CN 27448 30 [(2,3),(47,1),(73,1)] CL CL))) (CN 29943 30 [(3,3),(1109,1)] (CN 29278 31 [(2,1),(14639,1)] (CN 29277 30 [(3,2),(3253,1)] (CN 28917 30 [(3,5),(7,1),(17,1)] CL CL) CL) (CN 29691 30 [(3,2),(3299,1)] CL CL)) (CN 30028 30 [(2,2),(7507,1)] (CN 29944 31 [(2,3),(19,1),(197,1)] CL CL) (CN 30029 31 [(30029,1)] CL CL))))) (CN 35134 31 [(2,1),(11,1),(1597,1)] (CN 33782 32 [(2,1),(7,1),(19,1),(127,1)] (CN 32990 31 [(2,1),(5,1),(3299,1)] (CN 32938 30 [(2,1),(43,1),(383,1)] (CN 32531 31 [(32531,1)] (CN 32530 30 [(2,1),(5,1),(3253,1)] CL CL) CL) (CN 32989 30 [(11,1),(2999,1)] CL CL)) (CN 33780 30 [(2,2),(3,1),(5,1),(563,1)] (CN 33461 31 [(33461,1)] (CN 33460 30 [(2,2),(5,1),(7,1),(239,1)] CL CL) CL) (CN 33781 31 [(11,1),(37,1),(83,1)] CL CL))) (CN 34670 30 [(2,1),(5,1),(3467,1)] (CN 34444 30 [(2,2),(79,1),(109,1)] (CN 34111 30 [(7,1),(11,1),(443,1)] (CN 33783 33 [(3,1),(11261,1)] CL CL) CL) (CN 34445 31 [(5,1),(83,2)] CL CL)) (CN 34672 32 [(2,4),(11,1),(197,1)] (CN 34671 31 [(3,1),(7,1),(13,1),(127,1)] CL CL) (CN 35133 30 [(3,1),(7,2),(239,1)] CL CL)))) (CN 38188 30 [(2,2),(9547,1)] (CN 36597 32 [(3,1),(11,1),(1109,1)] (CN 36595 30 [(5,1),(13,1),(563,1)] (CN 35851 31 [(35851,1)] (CN 35850 30 [(2,1),(3,1),(5,2),(239,1)] CL CL) CL) (CN 36596 31 [(2,2),(7,1),(1307,1)] CL CL)) (CN 36983 30 [(31,1),(1193,1)] (CN 36598 33 [(2,1),(29,1),(631,1)] CL CL) (CN 37179 30 [(3,7),(17,1)] CL CL))) (CN 38751 32 [(3,1),(12917,1)] (CN 38749 30 [(38749,1)] (CN 38680 30 [(2,3),(5,1),(967,1)] (CN 38189 31 [(38189,1)] CL CL) CL) (CN 38750 31 [(2,1),(5,4),(31,1)] CL CL)) (CN 39036 31 [(2,2),(3,1),(3253,1)] (CN 39035 30 [(5,1),(37,1),(211,1)] CL CL) (CN 39037 32 [(103,1),(379,1)] CL CL)))))) (CN 53775 31 [(3,2),(5,2),(239,1)] (CN 46331 31 [(107,1),(433,1)] (CN 44285 31 [(5,1),(17,1),(521,1)] (CN 41172 32 [(2,2),(3,1),(47,1),(73,1)] (CN 39625 31 [(5,3),(317,1)] (CN 39329 31 [(67,1),(587,1)] (CN 39328 30 [(2,5),(1229,1)] CL CL) CL) (CN 41171 31 [(13,1),(3167,1)] CL CL)) (CN 42587 31 [(37,1),(1151,1)] (CN 41826 31 [(2,1),(3,1),(6971,1)] (CN 41173 33 [(11,1),(19,1),(197,1)] CL CL) CL) (CN 43375 31 [(5,3),(347,1)] CL CL))) (CN 45044 33 [(2,2),(11261,1)] (CN 45042 31 [(2,1),(3,1),(7507,1)] (CN 44287 33 [(67,1),(661,1)] (CN 44286 32 [(2,1),(3,1),(11,2),(61,1)] CL CL) CL) (CN 45043 32 [(31,1),(1453,1)] CL CL)) (CN 46228 31 [(2,2),(7,1),(13,1),(127,1)] (CN 45629 31 [(103,1),(443,1)] CL CL) (CN 46229 32 [(46229,1)] CL CL)))) (CN 50673 31 [(3,1),(7,1),(19,1),(127,1)] (CN 49483 31 [(7,1),(7069,1)] (CN 48796 32 [(2,2),(11,1),(1109,1)] (CN 48795 31 [(3,1),(5,1),(3253,1)] (CN 48350 31 [(2,1),(5,2),(967,1)] CL CL) CL) (CN 48797 33 [(7,1),(6971,1)] CL CL)) (CN 50431 31 [(29,1),(37,1),(47,1)] (CN 49485 33 [(3,1),(5,1),(3299,1)] (CN 49484 32 [(2,2),(89,1),(139,1)] CL CL) CL) (CN 50432 32 [(2,8),(197,1)] CL CL))) (CN 51668 33 [(2,2),(12917,1)] (CN 51666 31 [(2,1),(3,1),(79,1),(109,1)] (CN 50919 31 [(3,1),(11,1),(1543,1)] (CN 50674 32 [(2,1),(13,1),(1949,1)] CL CL) CL) (CN 51667 32 [(7,1),(11,2),(61,1)] CL CL)) (CN 52700 31 [(2,2),(5,2),(17,1),(31,1)] (CN 52439 31 [(41,1),(1279,1)] CL CL) (CN 52701 32 [(3,1),(11,1),(1597,1)] CL CL))))) (CN 61638 32 [(2,1),(3,1),(10273,1)] (CN 58394 31 [(2,1),(7,1),(43,1),(97,1)] (CN 54897 33 [(3,1),(29,1),(631,1)] (CN 54895 31 [(5,1),(10979,1)] (CN 53777 33 [(53777,1)] (CN 53776 32 [(2,4),(3361,1)] CL CL) CL) (CN 54896 32 [(2,4),(47,1),(73,1)] CL CL)) (CN 57128 31 [(2,3),(37,1),(193,1)] (CN 55475 32 [(5,2),(7,1),(317,1)] (CN 55474 31 [(2,1),(27737,1)] CL CL) CL) (CN 57129 32 [(3,1),(137,1),(139,1)] CL CL))) (CN 58557 34 [(3,1),(131,1),(149,1)] (CN 58555 32 [(5,1),(7,2),(239,1)] (CN 58554 31 [(2,1),(3,2),(3253,1)] (CN 58395 32 [(3,1),(5,1),(17,1),(229,1)] CL CL) CL) (CN 58556 33 [(2,2),(14639,1)] CL CL)) (CN 59887 32 [(59887,1)] (CN 59382 32 [(2,1),(3,2),(3299,1)] CL CL) (CN 59888 33 [(2,4),(19,1),(197,1)] CL CL)))) (CN 69342 32 [(2,1),(3,1),(7,1),(13,1),(127,1)] (CN 67563 32 [(3,2),(7507,1)] (CN 65063 33 [(65063,1)] (CN 65062 32 [(2,1),(32531,1)] (CN 61639 33 [(53,1),(1163,1)] CL CL) CL) (CN 65265 32 [(3,1),(5,1),(19,1),(229,1)] CL CL)) (CN 67565 34 [(5,1),(13513,1)] (CN 67564 33 [(2,2),(7,1),(19,1),(127,1)] CL CL) (CN 67566 35 [(2,1),(3,1),(11261,1)] CL CL))) (CN 73194 33 [(2,1),(3,1),(11,1),(1109,1)] (CN 70268 32 [(2,2),(11,1),(1597,1)] (CN 69344 34 [(2,5),(11,1),(197,1)] (CN 69343 33 [(17,1),(4079,1)] CL CL) CL) (CN 73193 32 [(53,1),(1381,1)] CL CL)) (CN 73196 35 [(2,2),(29,1),(631,1)] (CN 73195 34 [(5,1),(14639,1)] CL CL) (CN 73966 32 [(2,1),(31,1),(1193,1)] CL CL)))))))

def certT6 : CertTree :=
  (CN 146393 38 [(13,1),(11261,1)] (CN 103334 33 [(2,1),(7,1),(11,2),(61,1)] (CN 83653 34 [(83653,1)] (CN 78076 35 [(2,2),(131,1),(149,1)] (CN 77501 33 [(19,1),(4079,1)] (CN 76379 34 [(76379,1)] (CN 76378 33 [(2,1),(38189,1)] (CN 76377 32 [(3,1),(7,1),(3637,1)] CL CL) CL) (CN 77500 32 [(2,2),(5,4),(31,1)] CL CL)) (CN 78074 33 [(2,1),(103,1),(379,1)] (CN 78073 32 [(101,1),(773,1)] (CN 77502 34 [(2,1),(3,1),(12917,1)] CL CL) CL) (CN 78075 34 [(3,2),(5,2),(347,1)] CL CL))) (CN 82345 34 [(5,1),(43,1),(383,1)] (CN 78659 34 [(7,1),(17,1),(661,1)] (CN 78658 33 [(2,1),(67,1),(587,1)] (CN 78657 32 [(3,1),(157,1),(167,1)] CL CL) CL) (CN 82344 33 [(2,3),(3,1),(47,1),(73,1)] CL CL)) (CN 82669 33 [(19,2),(229,1)] (CN 82346 35 [(2,1),(11,1),(19,1),(197,1)] CL CL) (CN 83652 33 [(2,2),(3,1),(6971,1)] CL CL)))) (CN 97592 33 [(2,3),(11,1),(1109,1)] (CN 90086 33 [(2,1),(31,1),(1453,1)] (CN 88573 33 [(23,1),(3851,1)] (CN 87835 33 [(5,1),(11,1),(1597,1)] (CN 86751 33 [(3,6),(7,1),(17,1)] CL CL) CL) (CN 88574 34 [(2,1),(67,1),(661,1)] CL CL)) (CN 92458 33 [(2,1),(46229,1)] (CN 90088 35 [(2,3),(11261,1)] (CN 90087 34 [(3,1),(30029,1)] CL CL) CL) (CN 94109 33 [(94109,1)] CL CL))) (CN 98970 34 [(2,1),(3,1),(5,1),(3299,1)] (CN 97595 36 [(5,1),(131,1),(149,1)] (CN 97594 35 [(2,1),(7,1),(6971,1)] (CN 97593 34 [(3,1),(32531,1)] CL CL) CL) (CN 98969 33 [(13,1),(23,1),(331,1)] CL CL)) (CN 101348 34 [(2,2),(13,1),(1949,1)] (CN 101347 33 [(101347,1)] CL CL) (CN 101349 35 [(3,2),(11261,1)] CL CL))))) (CN 125479 34 [(179,1),(701,1)] (CN 109793 34 [(109793,1)] (CN 105403 35 [(109,1),(967,1)] (CN 105401 33 [(105401,1)] (CN 103336 35 [(2,3),(12917,1)] (CN 103335 34 [(3,1),(5,1),(83,2)] CL CL) CL) (CN 105402 34 [(2,1),(3,1),(11,1),(1597,1)] CL CL)) (CN 107554 35 [(2,1),(53777,1)] (CN 107553 34 [(3,1),(35851,1)] (CN 107552 33 [(2,5),(3361,1)] CL CL) CL) (CN 109792 33 [(2,5),(47,1),(73,1)] CL CL))) (CN 117113 35 [(17,1),(83,2)] (CN 117111 33 [(3,1),(103,1),(379,1)] (CN 110950 33 [(2,1),(5,2),(7,1),(317,1)] (CN 109794 35 [(2,1),(3,1),(29,1),(631,1)] CL CL) CL) (CN 117112 34 [(2,3),(14639,1)] CL CL)) (CN 119776 34 [(2,5),(19,1),(197,1)] (CN 117114 36 [(2,1),(3,1),(131,1),(149,1)] CL CL) (CN 123278 34 [(2,1),(53,1),(1163,1)] CL CL)))) (CN 138686 34 [(2,1),(17,1),(4079,1)] (CN 135130 34 [(2,1),(5,1),(13513,1)] (CN 130127 36 [(130127,1)] (CN 130126 35 [(2,1),(65063,1)] (CN 130125 34 [(3,1),(5,3),(347,1)] CL CL) CL) (CN 131753 34 [(359,1),(367,1)] CL CL)) (CN 135132 36 [(2,2),(3,1),(11261,1)] (CN 135131 35 [(135131,1)] CL CL) (CN 136887 34 [(3,1),(103,1),(443,1)] CL CL))) (CN 146389 34 [(146389,1)] (CN 140536 34 [(2,3),(11,1),(1597,1)] (CN 138688 36 [(2,6),(11,1),(197,1)] (CN 138687 35 [(3,1),(46229,1)] CL CL) CL) (CN 140537 35 [(313,1),(449,1)] CL CL)) (CN 146391 36 [(3,1),(7,1),(6971,1)] (CN 146390 35 [(2,1),(5,1),(14639,1)] CL CL) (CN 146392 37 [(2,3),(29,1),(631,1)] CL CL)))))) (CN 219589 38 [(17,1),(12917,1)] (CN 175669 34 [(13,1),(13513,1)] (CN 157318 35 [(2,1),(7,1),(17,1),(661,1)] (CN 155003 35 [(155003,1)] (CN 152758 35 [(2,1),(76379,1)] (CN 152757 34 [(3,2),(11,1),(1543,1)] (CN 148455 34 [(3,2),(5,1),(3299,1)] CL CL) CL) (CN 155002 34 [(2,1),(19,1),(4079,1)] CL CL)) (CN 156152 35 [(2,3),(131,1),(149,1)] (CN 156151 34 [(156151,1)] (CN 155004 36 [(2,2),(3,1),(12917,1)] CL CL) CL) (CN 157317 34 [(3,1),(41,1),(1279,1)] CL CL))) (CN 164691 36 [(3,2),(29,1),(631,1)] (CN 164689 34 [(7,2),(3361,1)] (CN 162158 34 [(2,1),(89,1),(911,1)] (CN 159701 34 [(159701,1)] CL CL) CL) (CN 164690 35 [(2,1),(5,1),(43,1),(383,1)] CL CL)) (CN 167305 34 [(5,1),(33461,1)] (CN 164692 37 [(2,2),(11,1),(19,1),(197,1)] CL CL) (CN 167306 35 [(2,1),(83653,1)] CL CL)))) (CN 202697 35 [(11,1),(18427,1)] (CN 184917 36 [(3,1),(53,1),(1163,1)] (CN 180176 35 [(2,4),(11261,1)] (CN 175671 36 [(3,2),(131,1),(149,1)] (CN 175670 35 [(2,1),(5,1),(11,1),(1597,1)] CL CL) CL) (CN 184916 35 [(2,2),(46229,1)] CL CL)) (CN 195189 35 [(3,1),(65063,1)] (CN 188219 36 [(37,1),(5087,1)] (CN 188218 35 [(2,1),(94109,1)] CL CL) CL) (CN 195190 36 [(2,1),(5,1),(131,1),(149,1)] CL CL))) (CN 215108 35 [(2,2),(53777,1)] (CN 210805 35 [(5,1),(7,1),(19,1),(317,1)] (CN 206672 35 [(2,4),(12917,1)] (CN 202698 36 [(2,1),(3,2),(11261,1)] CL CL) CL) (CN 210806 36 [(2,1),(109,1),(967,1)] CL CL)) (CN 219587 36 [(219587,1)] (CN 219586 35 [(2,1),(109793,1)] CL CL) (CN 219588 37 [(2,2),(3,1),(29,1),(631,1)] CL CL))))) (CN 292782 36 [(2,1),(3,1),(7,1),(6971,1)] (CN 250959 37 [(3,1),(83653,1)] (CN 234226 36 [(2,1),(17,1),(83,2)] (CN 229137 35 [(3,1),(76379,1)] (CN 221901 36 [(3,1),(17,1),(19,1),(229,1)] (CN 221900 35 [(2,2),(5,2),(7,1),(317,1)] CL CL) CL) (CN 234225 35 [(3,3),(5,2),(347,1)] CL CL)) (CN 234229 39 [(71,1),(3299,1)] (CN 234228 38 [(2,2),(3,1),(131,1),(149,1)] (CN 234227 37 [(7,1),(33461,1)] CL CL) CL) (CN 250958 36 [(2,1),(179,1),(701,1)] CL CL))) (CN 270264 36 [(2,3),(3,1),(11261,1)] (CN 263506 36 [(2,1),(359,1),(367,1)] (CN 260254 37 [(2,1),(130127,1)] (CN 260253 36 [(3,7),(7,1),(17,1)] CL CL) CL) (CN 263507 37 [(41,1),(6427,1)] CL CL)) (CN 277375 37 [(5,3),(7,1),(317,1)] (CN 277374 36 [(2,1),(3,1),(46229,1)] CL CL) (CN 277376 38 [(2,7),(11,1),(197,1)] CL CL)))) (CN 310009 39 [(7,1),(67,1),(661,1)] (CN 301151 36 [(401,1),(751,1)] (CN 292785 39 [(3,1),(5,1),(131,1),(149,1)] (CN 292784 38 [(2,4),(29,1),(631,1)] (CN 292783 37 [(113,1),(2591,1)] CL CL) CL) (CN 292786 40 [(2,1),(13,1),(11261,1)] CL CL)) (CN 310007 37 [(127,1),(2441,1)] (CN 310006 36 [(2,1),(155003,1)] CL CL) (CN 310008 38 [(2,3),(3,1),(12917,1)] CL CL))) (CN 329381 36 [(13,2),(1949,1)] (CN 324316 36 [(2,2),(89,1),(911,1)] (CN 319403 37 [(7,1),(103,1),(443,1)] (CN 319402 36 [(2,1),(159701,1)] CL CL) CL) (CN 324317 37 [(7,1),(107,1),(433,1)] CL CL)) (CN 329383 38 [(23,1),(14321,1)] (CN 329382 37 [(2,1),(3,2),(29,1),(631,1)] CL CL) (CN 329384 39 [(2,3),(11,1),(19,1),(197,1)] CL CL)))))))

def certT7 : CertTree :=
  (CN 1171143 42 [(3,2),(130127,1)] (CN 602302 38 [(2,1),(401,1),(751,1)] (CN 468455 37 [(5,1),(13,1),(7207,1)] (CN 390380 38 [(2,2),(5,1),(131,1),(149,1)] (CN 369835 38 [(5,1),(17,1),(19,1),(229,1)] (CN 351343 39 [(351343,1)] (CN 351342 38 [(2,1),(3,2),(131,1),(149,1)] (CN 351341 37 [(351341,1)] CL CL) CL) (CN 369834 37 [(2,1),(3,1),(53,1),(1163,1)] CL CL)) (CN 376439 39 [(7,1),(53777,1)] (CN 376438 38 [(2,1),(37,1),(5087,1)] (CN 376437 37 [(3,1),(179,1),(701,1)] CL CL) CL) (CN 390379 37 [(11,1),(23,1),(1543,1)] CL CL))) (CN 439176 38 [(2,3),(3,1),(29,1),(631,1)] (CN 421612 38 [(2,2),(109,1),(967,1)] (CN 421611 37 [(3,1),(313,1),(449,1)] (CN 390381 39 [(3,1),(130127,1)] CL CL) CL) (CN 439175 37 [(5,2),(11,1),(1597,1)] CL CL)) (CN 439178 40 [(2,1),(17,1),(12917,1)] (CN 439177 39 [(31,2),(457,1)] CL CL) (CN 439179 41 [(3,1),(13,1),(11261,1)] CL CL)))) (CN 527015 40 [(5,1),(109,1),(967,1)] (CN 501918 38 [(2,1),(3,1),(83653,1)] (CN 468458 40 [(2,1),(71,1),(3299,1)] (CN 468457 39 [(11,1),(37,1),(1151,1)] (CN 468456 38 [(2,3),(3,1),(131,1),(149,1)] CL CL) CL) (CN 501917 37 [(13,1),(38609,1)] CL CL)) (CN 527013 38 [(3,3),(131,1),(149,1)] (CN 527012 37 [(2,2),(359,1),(367,1)] (CN 501919 39 [(11,1),(103,1),(443,1)] CL CL) CL) (CN 527014 39 [(2,1),(41,1),(6427,1)] CL CL))) (CN 585569 38 [(585569,1)] (CN 554752 40 [(2,8),(11,1),(197,1)] (CN 554751 39 [(3,2),(53,1),(1163,1)] (CN 554750 38 [(2,1),(5,3),(7,1),(317,1)] CL CL) CL) (CN 554753 41 [(554753,1)] CL CL)) (CN 585571 40 [(7,1),(83653,1)] (CN 585570 39 [(2,1),(3,1),(5,1),(131,1),(149,1)] CL CL) (CN 585572 41 [(2,2),(13,1),(11261,1)] CL CL))))) (CN 780761 39 [(157,1),(4973,1)] (CN 702683 38 [(702683,1)] (CN 658765 38 [(5,1),(359,1),(367,1)] (CN 620017 39 [(43,1),(14419,1)] (CN 620016 38 [(2,4),(3,1),(12917,1)] (CN 602303 39 [(13,1),(107,1),(433,1)] CL CL) CL) (CN 620018 40 [(2,1),(7,1),(67,1),(661,1)] CL CL)) (CN 658768 41 [(2,4),(11,1),(19,1),(197,1)] (CN 658767 40 [(3,1),(17,1),(12917,1)] (CN 658766 39 [(2,1),(23,1),(14321,1)] CL CL) CL) (CN 658769 42 [(461,1),(1429,1)] CL CL))) (CN 752876 39 [(2,2),(37,1),(5087,1)] (CN 702686 41 [(2,1),(351343,1)] (CN 702685 40 [(5,1),(313,1),(449,1)] (CN 702684 39 [(2,2),(3,2),(131,1),(149,1)] CL CL) CL) (CN 702687 42 [(3,1),(71,1),(3299,1)] CL CL)) (CN 752878 41 [(2,1),(7,1),(53777,1)] (CN 752877 40 [(3,2),(83653,1)] CL CL) (CN 752879 42 [(17,1),(67,1),(661,1)] CL CL)))) (CN 878359 44 [(878359,1)] (CN 878355 40 [(3,2),(5,1),(131,1),(149,1)] (CN 843224 39 [(2,3),(109,1),(967,1)] (CN 780763 41 [(41,1),(137,1),(139,1)] (CN 780762 40 [(2,1),(3,1),(130127,1)] CL CL) CL) (CN 878354 39 [(2,1),(31,2),(457,1)] CL CL)) (CN 878357 42 [(881,1),(997,1)] (CN 878356 41 [(2,2),(17,1),(12917,1)] CL CL) (CN 878358 43 [(2,1),(3,1),(13,1),(11261,1)] CL CL))) (CN 1109505 41 [(3,1),(5,1),(17,1),(19,1),(229,1)] (CN 1054030 41 [(2,1),(5,1),(109,1),(967,1)] (CN 1054029 40 [(3,1),(351343,1)] (CN 1054028 39 [(2,2),(41,1),(6427,1)] CL CL) CL) (CN 1109504 40 [(2,9),(11,1),(197,1)] CL CL)) (CN 1171141 40 [(19,1),(53,1),(1163,1)] (CN 1109506 42 [(2,1),(554753,1)] CL CL) (CN 1171142 41 [(2,1),(7,1),(83653,1)] CL CL)))))) (CN 3011516 43 [(2,2),(17,1),(67,1),(661,1)] (CN 1756715 43 [(5,1),(351343,1)] (CN 1405372 41 [(2,2),(351343,1)] (CN 1317535 41 [(5,1),(41,1),(6427,1)] (CN 1240036 40 [(2,2),(7,1),(67,1),(661,1)] (CN 1171145 44 [(5,1),(71,1),(3299,1)] (CN 1171144 43 [(2,3),(13,1),(11261,1)] CL CL) CL) (CN 1317534 40 [(2,1),(3,1),(17,1),(12917,1)] CL CL)) (CN 1317538 44 [(2,1),(461,1),(1429,1)] (CN 1317537 43 [(3,2),(13,1),(11261,1)] (CN 1317536 42 [(2,5),(11,1),(19,1),(197,1)] CL CL) CL) (CN 1405371 40 [(3,1),(11,1),(37,1),(1151,1)] CL CL))) (CN 1505757 42 [(3,1),(11,1),(103,1),(443,1)] (CN 1505755 40 [(5,1),(401,1),(751,1)] (CN 1405374 43 [(2,1),(3,1),(71,1),(3299,1)] (CN 1405373 42 [(17,1),(19,2),(229,1)] CL CL) CL) (CN 1505756 41 [(2,2),(7,1),(53777,1)] CL CL)) (CN 1756713 41 [(3,1),(7,1),(83653,1)] (CN 1505758 43 [(2,1),(17,1),(67,1),(661,1)] CL CL) (CN 1756714 42 [(2,1),(881,1),(997,1)] CL CL)))) (CN 2342289 44 [(3,1),(41,1),(137,1),(139,1)] (CN 2108059 42 [(2108059,1)] (CN 1756718 46 [(2,1),(878359,1)] (CN 1756717 45 [(23,1),(76379,1)] (CN 1756716 44 [(2,2),(3,1),(13,1),(11261,1)] CL CL) CL) (CN 2108058 41 [(2,1),(3,1),(351343,1)] CL CL)) (CN 2342287 42 [(2342287,1)] (CN 2108061 44 [(3,2),(71,1),(3299,1)] (CN 2108060 43 [(2,2),(5,1),(109,1),(967,1)] CL CL) CL) (CN 2342288 43 [(2,4),(13,1),(11261,1)] CL CL))) (CN 2635075 45 [(5,2),(109,1),(967,1)] (CN 2635073 43 [(7,2),(53777,1)] (CN 2635072 42 [(2,6),(11,1),(19,1),(197,1)] (CN 2342290 45 [(2,1),(5,1),(71,1),(3299,1)] CL CL) CL) (CN 2635074 44 [(2,1),(3,2),(13,1),(11261,1)] CL CL)) (CN 2635077 47 [(3,1),(878359,1)] (CN 2635076 46 [(2,2),(461,1),(1429,1)] CL CL) (CN 3011515 42 [(5,1),(13,1),(107,1),(433,1)] CL CL))))) (CN 7026868 46 [(2,2),(23,1),(76379,1)] (CN 4216122 46 [(2,1),(3,2),(71,1),(3299,1)] (CN 3513435 47 [(3,1),(5,1),(71,1),(3299,1)] (CN 3513433 45 [(7,1),(11,1),(103,1),(443,1)] (CN 3513432 44 [(2,3),(3,1),(13,1),(11261,1)] (CN 3513431 43 [(3513431,1)] CL CL) CL) (CN 3513434 46 [(2,1),(23,1),(76379,1)] CL CL)) (CN 4216120 44 [(2,3),(5,1),(109,1),(967,1)] (CN 4216119 43 [(3,1),(17,1),(19,2),(229,1)] (CN 3513436 48 [(2,2),(878359,1)] CL CL) CL) (CN 4216121 45 [(7,1),(13,1),(107,1),(433,1)] CL CL))) (CN 5270152 47 [(2,3),(461,1),(1429,1)] (CN 5270150 45 [(2,1),(5,2),(109,1),(967,1)] (CN 5270149 44 [(5270149,1)] (CN 4216123 47 [(1873,1),(2251,1)] CL CL) CL) (CN 5270151 46 [(3,1),(23,1),(76379,1)] CL CL)) (CN 5270154 49 [(2,1),(3,1),(878359,1)] (CN 5270153 48 [(7,1),(17,1),(67,1),(661,1)] CL CL) (CN 7026867 45 [(3,2),(41,1),(137,1),(139,1)] CL CL)))) (CN 10540307 50 [(19,1),(554753,1)] (CN 10540303 46 [(541,1),(19483,1)] (CN 7026871 49 [(7026871,1)] (CN 7026870 48 [(2,1),(3,1),(5,1),(71,1),(3299,1)] (CN 7026869 47 [(599,1),(11731,1)] CL CL) CL) (CN 7026872 50 [(2,3),(878359,1)] CL CL)) (CN 10540305 48 [(3,2),(5,1),(71,1),(3299,1)] (CN 10540304 47 [(2,4),(461,1),(1429,1)] CL CL) (CN 10540306 49 [(2,1),(7,1),(17,1),(67,1),(661,1)] CL CL))) (CN 21080614 51 [(2,1),(19,1),(554753,1)] (CN 21080612 49 [(2,2),(7,1),(17,1),(67,1),(661,1)] (CN 21080611 48 [(21080611,1)] (CN 10540308 51 [(2,2),(3,1),(878359,1)] CL CL) CL) (CN 21080613 50 [(3,1),(7026871,1)] CL CL)) (CN 21080616 53 [(2,3),(3,1),(878359,1)] (CN 21080615 52 [(5,1),(1873,1),(2251,1)] CL CL) (CN 21080617 54 [(21080617,1)] CL CL)))))))

def certTree : CertTree :=
  CN 7505 26 [(5,1),(19,1),(79,1)]
    (CN 813 20 [(3,1),(271,1)]
      (CN 268 18 [(2,2),(67,1)] certT0 certT1)
      (CN 2501 23 [(41,1),(61,1)] certT2 certT3))
    (CN 73967 33 [(17,1),(19,1),(229,1)]
      (CN 22143 30 [(3,1),(11,2),(61,1)] certT4 certT5)
      (CN 351340 36 [(2,2),(5,1),(11,1),(1597,1)] certT6 certT7))

set_option maxHeartbeats 4000000 in
lemma primeTree_ok : checkPrimeTree primeTree primeTree = true := rfl

set_option maxHeartbeats 4000000 in
lemma certTree_ok : checkCertTree certTree primeTree certTree = true := rfl

def expr6 : Expr :=
  .mul (.add .one .one) (.add (.add .one .one) .one)

def expr3 : Expr :=
  .add (.add .one .one) .one

def expr27 : Expr :=
  .mul (.mul expr3 expr3) expr3

def expr21080612 : Expr :=
  let e2 : Expr := .add .one .one
  let e4 : Expr := .mul e2 e2
  let e7 : Expr := .add (.mul e2 expr3) .one
  let e17 : Expr := .add (.mul e4 e4) .one
  let e3_11 : Expr := .mul (.mul expr27 expr27) (.mul expr27 (.mul expr3 expr3))
  .mul (.mul e7 e17) (.add e3_11 .one)

lemma expr6_val : expr6.value = 6 := rfl
lemma expr6_cost : expr6.cost = 5 := rfl
lemma expr21080612_val : expr21080612.value = 21080612 := rfl
lemma expr21080612_cost : expr21080612.cost = 49 := rfl

lemma bound_21080617 : 54 ≤ boundCert certTree 21080617 := by decide

end OMA.P_oeis_a189123

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a189123.main) := by
  intro hmain
  have h54 : 54 ≤ complexity 21080617 :=
    Nat.le_trans OMA.P_oeis_a189123.bound_21080617
      (OMA.P_oeis_a189123.certTree_sound hmain OMA.P_oeis_a189123.certTree
        OMA.P_oeis_a189123.primeTree OMA.P_oeis_a189123.primeTree_ok
        OMA.P_oeis_a189123.certTree_ok 21080617 (by decide))
  have h49 : complexity 21080612 ≤ 49 := by
    rw [← OMA.P_oeis_a189123.expr21080612_val, ← OMA.P_oeis_a189123.expr21080612_cost]
    exact OMA.P_oeis_a189123.complexity_le_of_expr OMA.P_oeis_a189123.expr21080612
  have h5 : complexity 6 ≤ 5 := by
    rw [← OMA.P_oeis_a189123.expr6_val, ← OMA.P_oeis_a189123.expr6_cost]
    exact OMA.P_oeis_a189123.complexity_le_of_expr OMA.P_oeis_a189123.expr6
  have hcontra : complexity 21080617 + 1 ≤ complexity 21080612 + complexity 6 :=
    hmain 21080618 6 (by decide) (by decide)
  omega
