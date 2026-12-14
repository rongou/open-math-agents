import OMAReductions.R_SnakeInBox_coil_small_dimensions_R2

-- Step SnakeInBox.coil_small_dimensions.R2.H1: hypothesis H1 of reduction SnakeInBox.coil_small_dimensions.R2
-- Credit: @scipher888
-- Witnesses: length 4, 6, 8, 14, 26, 48, 96 coils in Q_2..Q_8 (daniel-munro/leaps-in-bounds)

namespace CoilSmallH1

open SnakeInBox SimpleGraph symmDiff

def toVert (n : ℕ) (x : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => (x / 2 ^ i.val) % 2 = 1

def hamming : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, x, y =>
    (if (x / 2 ^ n) % 2 = (y / 2 ^ n) % 2 then 0 else 1) + hamming n x y

private lemma mem_symmDiff_toVert (n x y : ℕ) (i : Fin n) :
    i ∈ toVert n x ∆ toVert n y ↔ (x / 2 ^ i.val) % 2 ≠ (y / 2 ^ i.val) % 2 := by
  simp only [toVert, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  have hx : (x / 2 ^ i.val) % 2 = 0 ∨ (x / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hy : (y / 2 ^ i.val) % 2 = 0 ∨ (y / 2 ^ i.val) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  omega

private lemma sum_bits_eq_hamming (n x y : ℕ) :
    (∑ i : Fin n, if (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2 then 0 else 1) = hamming n x y := by
  induction n with
  | zero => simp [hamming]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, hamming, ← ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma card_symmDiff_toVert (n x y : ℕ) :
    (toVert n x ∆ toVert n y).card = hamming n x y := by
  rw [← sum_bits_eq_hamming]
  rw [show toVert n x ∆ toVert n y = Finset.univ.filter (fun i : Fin n => i ∈ toVert n x ∆ toVert n y) by simp,
      Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : (x / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2
  · simp [mem_symmDiff_toVert, h]
  · simp [mem_symmDiff_toVert, h]

private lemma hamming_comm (n x y : ℕ) : hamming n x y = hamming n y x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [hamming, ih, eq_comm]

private lemma hamming_self (n x : ℕ) : hamming n x x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hamming, ih]

private lemma adj_toVert_iff (n x y : ℕ) :
    (Hypercube n).Adj (toVert n x) (toVert n y) ↔ hamming n x y = 1 := by
  simp only [Hypercube, SimpleGraph.fromRel_adj, card_symmDiff_toVert, hamming_comm n y x, or_self]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    intro heq
    have h0 : (toVert n x ∆ toVert n y).card = 0 := by rw [heq, symmDiff_self]; rfl
    rw [card_symmDiff_toVert] at h0
    omega

private lemma eq_of_bits_eq : ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n →
    (∀ k < n, (x / 2 ^ k) % 2 = (y / 2 ^ k) % 2) → x = y
  | 0, x, y, hx, hy, _ => by norm_num at hx hy; omega
  | n + 1, x, y, hx, hy, hbits => by
    have htop : x / 2 ^ n = y / 2 ^ n := by
      have hx' : x / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hx; omega)
      have hy' : y / 2 ^ n < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ'] at hy; omega)
      have h := hbits n (Nat.lt_succ_self n)
      rw [Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
      exact h
    have hrem : x % 2 ^ n = y % 2 ^ n := by
      apply eq_of_bits_eq n (x % 2 ^ n) (y % 2 ^ n) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      intro k hk
      have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
      have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := h2
      have hmod_div : ∀ z : ℕ, ((z % 2 ^ n) / 2 ^ k) % 2 = (z / 2 ^ k) % 2 := by
        intro z
        have hdecomp : z = (z % 2 ^ n) + (2 * t * (z / 2 ^ n)) * 2 ^ k := by
          have h1 := Nat.div_add_mod z (2 ^ n)
          have h2 : 2 ^ n = 2 ^ k * (2 * t) := hpow.trans (by rw [ht])
          calc z = 2 ^ n * (z / 2 ^ n) + z % 2 ^ n := h1.symm
            _ = 2 ^ k * (2 * t) * (z / 2 ^ n) + z % 2 ^ n := by rw [h2]
            _ = z % 2 ^ n + (2 * t * (z / 2 ^ n)) * 2 ^ k := by ring
        conv_rhs => rw [hdecomp]
        rw [Nat.add_mul_div_right _ _ (by positivity),
            show 2 * t * (z / 2 ^ n) = 2 * (t * (z / 2 ^ n)) by ring,
            Nat.add_mul_mod_self_left]
      rw [hmod_div x, hmod_div y]
      exact hbits k (Nat.lt_succ_of_lt hk)
    rw [← Nat.div_add_mod x (2 ^ n), ← Nat.div_add_mod y (2 ^ n), htop, hrem]

private lemma toVert_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : toVert n x = toVert n y) : x = y := by
  apply eq_of_bits_eq n x y hx hy
  intro k hk
  have hi : (⟨k, hk⟩ : Fin n) ∈ toVert n x ↔ (⟨k, hk⟩ : Fin n) ∈ toVert n y := by rw [h]
  simp only [toVert, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hxm : (x / 2 ^ k) % 2 = 0 ∨ (x / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  have hym : (y / 2 ^ k) % 2 = 0 ∨ (y / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  omega

def checkSteps (n : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (hamming n a b == 1) && checkSteps n (b :: rest)

def checkFar (n a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: rest => (a != b) && (hamming n a b != 1) && checkFar n a rest

def checkInduced (n : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a != b) && checkFar n a rest && checkInduced n (b :: rest)

def checkBound (n : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => (a < 2 ^ n) && checkBound n rest

def checkCoil (n : ℕ) : List ℕ → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | a :: b :: rest =>
    let last := rest.getLastD b
    (hamming n a b == 1) && (hamming n last a == 1) &&
    (a != b) && (a != last) && (b != last) &&
    checkFar n a rest.dropLast &&
    checkSteps n (b :: rest) &&
    checkInduced n (b :: rest)

def lastV : ℕ → List ℕ → ℕ
  | a, [] => a
  | _, b :: rest => lastV b rest

def buildWalk (n : ℕ) : (a : ℕ) → (rest : List ℕ) → checkSteps n (a :: rest) = true →
    (Hypercube n).Walk (toVert n a) (toVert n (lastV a rest))
  | _, [], _ => SimpleGraph.Walk.nil
  | a, b :: rest, h =>
    have h1 : hamming n a b = 1 := by
      simp only [checkSteps, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
    have h2 : checkSteps n (b :: rest) = true := by
      simp only [checkSteps, Bool.and_eq_true] at h; exact h.2
    SimpleGraph.Walk.cons ((adj_toVert_iff n a b).mpr h1) (buildWalk n b rest h2)

private lemma buildWalk_length (n a : ℕ) (rest : List ℕ) (h : checkSteps n (a :: rest) = true) :
    (buildWalk n a rest h).length = rest.length := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.length_cons]
    exact congrArg (· + 1) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma buildWalk_support (n a : ℕ) (rest : List ℕ) (h : checkSteps n (a :: rest) = true) :
    (buildWalk n a rest h).support = (a :: rest).map (toVert n) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [buildWalk, List.map_cons]
    exact congrArg (toVert n a :: ·) (ih b (by simp only [checkSteps, Bool.and_eq_true] at h; exact h.2))

private lemma mem_checkBound {n : ℕ} {l : List ℕ} (hb : checkBound n l = true) {x : ℕ} (hx : x ∈ l) :
    x < 2 ^ n := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [checkBound, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb.1
    · exact ih hb.2 hx'

private lemma mem_checkFar {n a : ℕ} {l : List ℕ} (hf : checkFar n a l = true) {b : ℕ} (hb : b ∈ l) :
    a ≠ b ∧ hamming n a b ≠ 1 := by
  induction l with
  | nil => cases hb
  | cons c rest ih =>
    simp only [checkFar, Bool.and_eq_true, bne_iff_ne] at hf
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hf.1
    · exact ih hf.2 hb'

private lemma nodup_of_checkInduced {n : ℕ} {l : List ℕ} (hi : checkInduced n l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_singleton a
    | cons b rest' =>
      simp only [checkInduced, Bool.and_eq_true, bne_iff_ne] at hi
      rw [List.nodup_cons]
      refine ⟨?_, ih hi.2⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hi.1.1 rfl
      · exact (mem_checkFar hi.1.2 hmem').1 rfl

private lemma buildWalk_adj_of_mem_adj {n a : ℕ} {rest : List ℕ}
    (hs : checkSteps n (a :: rest) = true) (hi : checkInduced n (a :: rest) = true)
    {x y : ℕ} (hx : x ∈ a :: rest) (hy : y ∈ a :: rest) (hadj : hamming n x y = 1) :
    (buildWalk n a rest hs).toSubgraph.Adj (toVert n x) (toVert n y) := by
  induction rest generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hx hy
    subst hx; subst hy
    rw [hamming_self] at hadj; omega
  | cons b rest' ih =>
    have hs' : checkSteps n (b :: rest') = true := by
      simp only [checkSteps, Bool.and_eq_true] at hs; exact hs.2
    have hi' : checkInduced n (b :: rest') = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.2
    have hfar : checkFar n a rest' = true := by
      simp only [checkInduced, Bool.and_eq_true] at hi; exact hi.1.2
    rcases List.mem_cons.mp hx with hxa | hx'
    · subst hxa
      rcases List.mem_cons.mp hy with hyx | hy'
      · subst hyx; rw [hamming_self] at hadj; omega
      · rcases List.mem_cons.mp hy' with hyb | hy''
        · subst hyb; simp [buildWalk]
        · exact absurd hadj (mem_checkFar hfar hy'').2
    · rcases List.mem_cons.mp hy with hya | hy'
      · subst hya
        rcases List.mem_cons.mp hx' with hxb | hx''
        · subst hxb; simp [buildWalk]
        · rw [hamming_comm] at hadj
          exact absurd hadj (mem_checkFar hfar hx'').2
      · simp only [buildWalk, SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj]
        exact Or.inr (ih hs' hi' hx' hy')

private lemma lastV_eq_getLastD : ∀ (b : ℕ) (rest : List ℕ), lastV b rest = rest.getLastD b
  | _, [] => rfl
  | _, [_] => rfl
  | _, c :: d :: rest => lastV_eq_getLastD c (d :: rest)

private lemma lastV_mem : ∀ (b : ℕ) (rest : List ℕ), lastV b rest ∈ b :: rest
  | _, [] => List.mem_cons_self
  | _, c :: rest => List.mem_cons_of_mem _ (lastV_mem c rest)

private lemma mem_dropLast_or_eq_getLastD : ∀ (b : ℕ) (rest : List ℕ) (x : ℕ),
    x ∈ rest → x ∈ rest.dropLast ∨ x = rest.getLastD b
  | _, [], _, h => by cases h
  | _, [c], x, h => by simp at h; exact Or.inr h
  | _, c :: d :: rest, x, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inl List.mem_cons_self
    · rcases mem_dropLast_or_eq_getLastD c (d :: rest) x h' with hdl | hlast
      · exact Or.inl (List.mem_cons_of_mem c hdl)
      · exact Or.inr hlast

private lemma toSubgraph_concat_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (Q : G.Walk u v) (hvw : G.Adj v w) {x y : V} :
    (Q.concat hvw).toSubgraph.Adj x y ↔ Q.toSubgraph.Adj x y ∨ (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
  induction Q with
  | nil => simp [SimpleGraph.Walk.concat]; tauto
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj, ih]
    tauto

private lemma le_longestCoil_of_witness (n L : ℕ) (vs : List ℕ)
    (hL3 : 3 ≤ L) (hlen : vs.length = L) (hb : checkBound n vs = true)
    (hc : checkCoil n vs = true) :
    L ≤ LongestCoilInTheBox n := by
  match vs, hlen, hb, hc with
  | [], hlen, _, _ | [_], hlen, _, _ | [_, _], hlen, _, _ => simp at hlen; omega
  | a :: b :: c :: rest', hlen, hb, hc =>
    let rest := c :: rest'
    simp only [checkCoil, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hab, hlast⟩, hneb⟩, hnelast⟩, hbnelast⟩, hfar⟩, hsteps⟩, hind⟩ := hc
    have hlast_eq : lastV b rest = rest.getLastD b := lastV_eq_getLastD b rest
    let Q := buildWalk n b rest hsteps
    have hQ_path : Q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, buildWalk_support]
      exact (nodup_of_checkInduced hind).map_on fun x hx y hy hxy =>
        toVert_inj (mem_checkBound hb (List.mem_cons_of_mem a hx))
          (mem_checkBound hb (List.mem_cons_of_mem a hy)) hxy
    have hclosing : (Hypercube n).Adj (toVert n (lastV b rest)) (toVert n a) := by
      rw [hlast_eq]; exact (adj_toVert_iff n _ _).mpr hlast
    have hstart : (Hypercube n).Adj (toVert n a) (toVert n b) :=
      (adj_toVert_iff n _ _).mpr hab
    let P : (Hypercube n).Walk (toVert n a) (toVert n a) :=
      SimpleGraph.Walk.cons hstart (Q.concat hclosing)
    have hP_len : P.length = L := by
      simp only [P, Q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_concat, buildWalk_length]
      simp only [List.length_cons, rest] at hlen ⊢
      omega
    have ha_not_mem : a ∉ b :: rest := by
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hneb rfl
      · rcases mem_dropLast_or_eq_getLastD b rest a hmem' with hdl | hlst
        · exact (mem_checkFar hfar hdl).1 rfl
        · exact hnelast hlst
    have htoa_not_Q : toVert n a ∉ Q.support := by
      rw [buildWalk_support, List.mem_map]
      rintro ⟨x, hx, hxe⟩
      have hxa : x = a := toVert_inj (mem_checkBound hb (List.mem_cons_of_mem a hx))
        (mem_checkBound hb List.mem_cons_self) hxe
      exact ha_not_mem (hxa ▸ hx)
    have hQc_path : (Q.concat hclosing).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
      refine ⟨hQ_path.support_nodup, List.nodup_singleton _, ?_⟩
      intro u hu v hv heq
      rw [List.mem_singleton] at hv; subst hv; subst heq
      exact htoa_not_Q hu
    have hP_cycle : P.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨hQc_path, ?_⟩
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hmemQ | heq)
      · exact htoa_not_Q (Q.fst_mem_support_of_mem_edges hmemQ)
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact hneb (toVert_inj (mem_checkBound hb List.mem_cons_self)
            (mem_checkBound hb (List.mem_cons_of_mem a List.mem_cons_self)) h2.symm)
        · have hlb : b = lastV b rest :=
            toVert_inj (mem_checkBound hb (List.mem_cons_of_mem a List.mem_cons_self))
              (mem_checkBound hb (List.mem_cons_of_mem a (lastV_mem b rest))) h2
          rw [hlast_eq] at hlb
          exact hbnelast hlb
    have hS : IsCoilInGraphOfLength (Hypercube n) P.toSubgraph L := by
      refine ⟨?_, toVert n a, P, hP_cycle, rfl, hP_len⟩
      intro u hu v hv hadj
      rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hu hv
      have hsup : P.support = toVert n a :: ((b :: rest).map (toVert n) ++ [toVert n a]) := by
        simp only [P, Q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
          buildWalk_support]
      have hmem_map : ∀ w, w ∈ P.support → ∃ x ∈ a :: b :: rest, toVert n x = w := by
        intro w hw
        rw [hsup, List.mem_cons, List.mem_append, List.mem_map, List.mem_singleton] at hw
        rcases hw with rfl | ⟨x, hx, rfl⟩ | rfl
        · exact ⟨a, List.mem_cons_self, rfl⟩
        · exact ⟨x, List.mem_cons_of_mem a hx, rfl⟩
        · exact ⟨a, List.mem_cons_self, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hmem_map u hu
      obtain ⟨y, hy, rfl⟩ := hmem_map v hv
      have hham : hamming n x y = 1 := (adj_toVert_iff n x y).mp hadj
      simp only [P, SimpleGraph.Walk.toSubgraph, SimpleGraph.Subgraph.sup_adj, toSubgraph_concat_adj]
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rw [hamming_self] at hham; omega
        · rcases List.mem_cons.mp hy' with rfl | hy''
          · exact Or.inl (by simp)
          · rcases mem_dropLast_or_eq_getLastD b rest y hy'' with hdl | hlst
            · exact absurd hham (mem_checkFar hfar hdl).2
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hlast_eq, hlst]⟩))
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact Or.inl (by simp)
          · rcases mem_dropLast_or_eq_getLastD b rest x hx'' with hdl | hlst
            · rw [hamming_comm] at hham
              exact absurd hham (mem_checkFar hfar hdl).2
            · exact Or.inr (Or.inr (Or.inl ⟨by rw [hlast_eq, hlst], rfl⟩))
        · exact Or.inr (Or.inl (buildWalk_adj_of_mem_adj hsteps hind hx' hy' hham))
    apply le_csSup
    · refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
      rintro k ⟨T, -, u, R, hRCyc, -, rfl⟩
      have hcard : R.support.tail.length ≤ Fintype.card (Finset (Fin n)) :=
        hRCyc.support_nodup.length_le_card
      have hrlen : R.support.tail.length = R.length := by
        have := R.length_support
        cases hsup : R.support with
        | nil => simp [hsup] at this
        | cons _ _ => simp [hsup] at this ⊢; omega
      omega
    · exact ⟨P.toSubgraph, hS⟩

def coil2 : List ℕ := [
  0, 1, 3, 2
]
def coil3 : List ℕ := [
  0, 1, 3, 7, 6, 4
]
def coil4 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 8
]
def coil5 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 13, 29, 31, 27, 26, 24, 16
]
def coil6 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 13, 29, 25, 24, 26, 18, 50, 51, 49,
  53, 52, 60, 62, 63, 47, 43, 42, 40, 32
]
def coil7 : List ℕ := [
  0, 1, 3, 7, 15, 13, 12, 28, 30, 26, 27, 25, 57, 56, 40, 104,
  72, 73, 75, 107, 111, 110, 46, 38, 36, 52, 116, 124, 125, 93, 95, 87,
  119, 55, 51, 50, 114, 98, 66, 70, 68, 69, 101, 97, 113, 81, 80, 16
]
def coil8 : List ℕ := [
  0, 1, 3, 7, 6, 14, 12, 13, 29, 25, 27, 26, 18, 50, 48, 112,
  80, 88, 72, 73, 75, 79, 95, 94, 86, 118, 102, 103, 99, 97, 225, 193,
  195, 199, 215, 247, 255, 254, 238, 206, 202, 218, 210, 242, 226, 162, 163, 179,
  187, 186, 184, 248, 249, 121, 123, 122, 106, 42, 40, 41, 169, 137, 139, 143,
  175, 47, 63, 62, 60, 124, 108, 109, 237, 205, 221, 220, 156, 158, 150, 182,
  180, 244, 228, 196, 68, 69, 85, 117, 53, 37, 165, 133, 149, 145, 144, 128
]

private lemma ok2 : coil2.length = 4 ∧ checkBound 2 coil2 = true ∧ checkCoil 2 coil2 = true := by decide +kernel
private lemma ok3 : coil3.length = 6 ∧ checkBound 3 coil3 = true ∧ checkCoil 3 coil3 = true := by decide +kernel
private lemma ok4 : coil4.length = 8 ∧ checkBound 4 coil4 = true ∧ checkCoil 4 coil4 = true := by decide +kernel
private lemma ok5 : coil5.length = 14 ∧ checkBound 5 coil5 = true ∧ checkCoil 5 coil5 = true := by decide +kernel
private lemma ok6 : coil6.length = 26 ∧ checkBound 6 coil6 = true ∧ checkCoil 6 coil6 = true := by decide +kernel
private lemma ok7 : coil7.length = 48 ∧ checkBound 7 coil7 = true ∧ checkCoil 7 coil7 = true := by decide +kernel
private lemma ok8 : coil8.length = 96 ∧ checkBound 8 coil8 = true ∧ checkCoil 8 coil8 = true := by decide +kernel

end CoilSmallH1

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R2.H1 := by
  intro k hk
  open CoilSmallH1 in
  match k, hk with
  | 0, _ => exact Nat.zero_le _
  | 1, _ => exact Nat.zero_le _
  | 2, _ => exact le_longestCoil_of_witness 2 4 coil2 (by omega) ok2.1 ok2.2.1 ok2.2.2
  | 3, _ => exact le_longestCoil_of_witness 3 6 coil3 (by omega) ok3.1 ok3.2.1 ok3.2.2
  | 4, _ => exact le_longestCoil_of_witness 4 8 coil4 (by omega) ok4.1 ok4.2.1 ok4.2.2
  | 5, _ => exact le_longestCoil_of_witness 5 14 coil5 (by omega) ok5.1 ok5.2.1 ok5.2.2
  | 6, _ => exact le_longestCoil_of_witness 6 26 coil6 (by omega) ok6.1 ok6.2.1 ok6.2.2
  | 7, _ => exact le_longestCoil_of_witness 7 48 coil7 (by omega) ok7.1 ok7.2.1 ok7.2.2
  | 8, _ => exact le_longestCoil_of_witness 8 96 coil8 (by omega) ok8.1 ok8.2.1 ok8.2.2
