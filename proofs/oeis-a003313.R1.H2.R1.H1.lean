import OMAReductions.R_oeis_a003313_R1_H2_R1

/- The Knuth–Stolarsky bound on addition chains, OEIS A003313.
Finite step of merged reduction receipt #23265. The endpoint test allows
unordered chains, as in the original statement. -/

namespace AdditionChainCertificate

open OMA.S_oeis_a003313

def cut : ℕ → ℕ
  | 7 => 47
  | 8 => 79
  | 9 => 143
  | _ => 35

def mask : ℕ → ℕ
  | 7 => 115792089237316195417293883271839703056419313422585010572050738660458239098880
  | 8 => 115792089237316195417293883271839703056417864295276038915162914986525166927872
  | 9 => 115790314868311485204546074844704504468430005810186245431282968314651869184000
  | _ => 115792089237316195417293883271839703056419313422585010572052431590503074496512

def lowerBound (n : ℕ) := Nat.log 2 n + Nat.clog 2 (binaryWeight n)

/- Check the binary weights and logarithms in blocks of sixteen. -/
set_option maxRecDepth 4096 in
theorem coverBlock (a : Fin 17) : ∀ b : Fin 16,
    let n := 16*a.val+b.val
    n ≤ 256 → 31 < n → 2 < binaryWeight n →
    lowerBound n ≤ 10 ∧ ∀ r : Fin 10, r.val < lowerBound n →
      cut r.val ≤ n ∧ (mask r.val).testBit n = true := by
  fin_cases a <;> decide +kernel

def pairSums : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x + x) :: (xs.map (x + ·)) ++ pairSums xs

theorem pair_mem {x y : ℕ} {xs : List ℕ} (hx : x ∈ xs) (hy : y ∈ xs) :
    x + y ∈ pairSums xs := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hx0 <;> rcases List.mem_cons.mp hy with rfl | hy0
    · simp [pairSums]
    · simp [pairSums, hy0]
    · simp [pairSums, hx0, Nat.add_comm x]
    · simp [pairSums, ih hx0 hy0]

/-- If the present prefix is bounded by M, k more additions can at most double
that bound k times. No sorting or strict growth of the chain is assumed. -/
theorem growth {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    {i M : ℕ} (hM : ∀ j ≤ i, c j ≤ M) (k : ℕ) (hk : i + k ≤ r) :
    ∀ j ≤ i + k, c j ≤ M * 2^k := by
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    have old := ih (by omega)
    intro j hj
    rw [pow_succ, ← Nat.mul_assoc]
    by_cases hj' : j ≤ i+k
    · have := old j hj'
      omega
    · obtain ⟨a, ha, b, hb, e⟩ := h.2.2 j (by omega) (by omega)
      have := old a (by omega)
      have := old b (by omega)
      omega

/-- Encode the elements of a prefix, or all translates of an encoded set. -/
def digits (xs : List ℕ) : ℕ := xs.foldr (fun x b => 2^x ||| b) 0

def translates (xs : List ℕ) (b : ℕ) : ℕ := xs.foldr (fun x a => (b <<< x) ||| a) 0

theorem digit_mem {xs : List ℕ} {x : ℕ} (h : x ∈ xs) :
    (digits xs).testBit x = true := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · simp [digits]
    · change (2^a ||| digits as).testBit x = true
      simp [ih hm]

theorem translate_mem {xs : List ℕ} {x y b : ℕ} (hx : x ∈ xs) (hy : b.testBit y = true) :
    (translates xs b).testBit (x+y) = true := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · simp [translates, Nat.testBit_shiftLeft, hy]
    · change ((b <<< a) ||| translates as b).testBit (x+y) = true
      simp [ih hm]

theorem separate {s b n : ℕ} (h : s &&& b = 0) (hn : s.testBit n = true) :
    b.testBit n = false := by
  have := congrArg (fun a : ℕ => a.testBit n) h
  simpa [hn] using this

/-- With two additions left, the endpoint is an old pair sum, an old triple
sum, or twice an old pair sum (if both inputs to the last operation are new). -/
def lastTwo (xs : List ℕ) (bits : ℕ) : Bool :=
  let pairs := translates xs (digits xs)
  let twice := xs.map (fun x => x+x)
  ((pairs ||| translates xs pairs ||| translates twice (digits twice)) &&& bits) == 0

theorem lastTwo_sound {xs : List ℕ} {bits u v x y : ℕ} (ok : lastTwo xs bits = true)
    (hu : u ∈ xs) (hv : v ∈ xs) (hx : x ∈ (u+v)::xs) (hy : y ∈ (u+v)::xs) :
    bits.testBit (x+y) = false := by
  let pairs := translates xs (digits xs)
  have pair {a b : ℕ} (ha : a ∈ xs) (hb : b ∈ xs) : pairs.testBit (a+b) = true :=
    translate_mem ha (digit_mem hb)
  let twice := xs.map (fun a => a+a)
  have du : u+u ∈ twice := List.mem_map.mpr ⟨u, hu, rfl⟩
  have dv : v+v ∈ twice := List.mem_map.mpr ⟨v, hv, rfl⟩
  apply separate (s := pairs ||| translates xs pairs ||| translates twice (digits twice))
    (beq_iff_eq.mp ok)
  rcases List.mem_cons.mp hx with rfl | hx <;> rcases List.mem_cons.mp hy with rfl | hy
  · have eq : u+v+(u+v) = (u+u)+(v+v) := by omega
    simp [eq, translate_mem du (digit_mem dv)]
  · rw [Nat.add_comm (u+v) y]
    simp [translate_mem hy (pair hu hv)]
  · simp [translate_mem hx (pair hu hv)]
  · simp [pair hx hy]

def clear (lo bits : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, last, _ => !(bits.testBit last)
  | 1, _, _, xs => (translates xs (digits xs) &&& bits) == 0
  | 2, M, _, xs => decide (M*4 < lo) || lastTwo xs bits
  | k+3, M, _, xs => decide (M * 2^(k+3) < lo) ||
      (pairSums xs).eraseDups.all (fun t => clear lo bits (k+2) (max M t) t (t :: xs))

theorem excludes {n r : ℕ} {c : ℕ → ℕ} (h : IsAdditionChain n r c)
    {lo bits : ℕ} (hn : lo ≤ n) (k i M : ℕ) (xs : List ℕ)
    (hr : i+k=r) (hM : ∀ j ≤ i, c j ≤ M) (hp : ∀ j ≤ i, c j ∈ xs)
    (ok : clear lo bits k M (c i) xs = true) : bits.testBit n = false := by
  induction k generalizing i M xs with
  | zero =>
    have e : c i = n := by simpa [← hr] using h.2.1
    simpa [clear, e] using ok
  | succ k ih =>
    have upper := growth h hM (k+1) (by omega) r (by omega)
    rw [h.2.1] at upper
    obtain ⟨a, ha, b, hb, e⟩ := h.2.2 (i+1) (by omega) (by omega)
    have ha' := hp a (by omega)
    have hb' := hp b (by omega)
    cases k with
    | zero =>
      have en : n = c (i+1) := by rw [hr, h.2.1]
      rw [en, e]
      exact separate (beq_iff_eq.mp ok) (translate_mem ha' (digit_mem hb'))
    | succ k =>
      cases k with
      | zero =>
        have bound : ¬ M*4 < lo := by norm_num at upper; omega
        have good : lastTwo xs bits = true := by
          simpa only [clear, decide_eq_false bound, Bool.false_or] using ok
        obtain ⟨x, hx, y, hy, f⟩ := h.2.2 r (by omega) le_rfl
        have mem (j : ℕ) (hj : j < r) : c j ∈ (c a + c b)::xs := by
          by_cases eq : j = i+1
          · simp [eq, e]
          · exact List.mem_cons_of_mem _ (hp _ (by omega))
        rw [← h.2.1, f]
        exact lastTwo_sound good ha' hb' (mem x hx) (mem y hy)
      | succ k =>
        have bound : ¬ M * 2^(k+3) < lo := Nat.not_lt_of_ge (hn.trans upper)
        simp only [clear, decide_eq_false bound, Bool.false_or, List.all_eq_true] at ok
        have mem : c (i+1) ∈ (pairSums xs).eraseDups := by
          rw [List.mem_eraseDups, e]
          exact pair_mem ha' hb'
        apply ih (i+1) (max M (c (i+1))) (c (i+1) :: xs) (by omega) _ _ (ok _ mem)
        · intro j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | lt
          · exact le_max_right _ _
          · exact (hM _ (by omega)).trans (le_max_left _ _)
        · intro j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | lt
          · simp
          · exact List.mem_cons_of_mem _ (hp _ (by omega))

theorem branch {lo bits k M last : ℕ} {xs : List ℕ}
    (h : ∀ t ∈ (pairSums xs).eraseDups, clear lo bits (k+2) (max M t) t (t::xs) = true) :
    clear lo bits (k+3) M last xs = true := by
  simp only [clear, List.all_eq_true.mpr h, Bool.or_true]

/-- The first new entry is 2. The next is in {2,3,4}, and the following
entry is at most 8. Separate these small prefixes to bound checker memory. -/
theorem firstThree {lo bits k : ℕ}
    (h : ∀ (a : Fin 5) (b : Fin 9), 2 ≤ a.val → b.val ∈ pairSums [a.val,2,1] →
      clear lo bits (k+3) (max (max 2 a.val) b.val) b.val [b.val,a.val,2,1] = true) :
    clear lo bits (k+6) 1 1 [1] = true := by
  apply branch
  intro t ht
  change t ∈ [2] at ht
  obtain rfl := List.mem_singleton.mp ht
  apply branch
  intro a ha
  have ha' := List.mem_eraseDups.mp ha
  change a ∈ [4,3,2] at ha'
  simp at ha'
  apply branch
  intro b hb
  have hb' := List.mem_eraseDups.mp hb
  change b ∈ pairSums [a,2,1] at hb'
  have blt : b < 9 := by
    rcases ha' with rfl | rfl | rfl <;> simp [pairSums] at hb' <;> omega
  exact h ⟨a, by omega⟩ ⟨b, blt⟩ (by change 2 ≤ a; omega) hb'

set_option maxRecDepth 8192 in
theorem suffixes (k : Fin 4) (a : Fin 5) (b : Fin 9) :
    2 ≤ a.val → b.val ∈ pairSums [a.val,2,1] →
      clear (cut (k.val+6)) (mask (k.val+6)) (k.val+3)
        (max (max 2 a.val) b.val) b.val [b.val,a.val,2,1] = true := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> decide +kernel

theorem certificates (r : Fin 10) : clear (cut r.val) (mask r.val) r.val 1 1 [1] = true := by
  by_cases hr : r.val < 6
  · interval_cases r.val <;> decide
  · let k : Fin 4 := ⟨r.val-6, by omega⟩
    have eq : r.val = k.val+6 := by dsimp [k]; omega
    rw [eq]
    exact firstThree (suffixes k)

end AdditionChainCertificate

open AdditionChainCertificate in
theorem OMA.solution : OMA.R_oeis_a003313_R1_H2_R1.H1 := by
  intro n hl hu hw r c h
  have hnblock : 16*(n/16) + n%16 = n := by omega
  have cov := coverBlock ⟨n/16, by omega⟩ ⟨n%16, by omega⟩
  dsimp only at cov
  rw [hnblock] at cov
  obtain ⟨cap, bad⟩ := cov hu hl hw
  change lowerBound n ≤ r
  by_contra! small
  let R : Fin 10 := ⟨r, by change lowerBound n ≤ 10 at cap; omega⟩
  obtain ⟨hn, bit⟩ := bad R small
  have hc := certificates R
  have init : ∀ j ≤ 0, c j = 1 := fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ h.1
  have := excludes h hn r 0 1 [1] (by omega) (fun j hj => (init j hj).le)
    (fun j hj => by simp [init j hj]) (by simpa [R, h.1] using hc)
  change (mask r).testBit n = true at bit
  simp [this] at bit
