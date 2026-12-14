import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1

/-! Erdős problem 1052, q29 R1.H3.R1.H3 (core 3^5, 2^33 | a): a verified exhaustive search.
A computable checker (namespace Specified1052) recomputes the dyadic-window search of the near-miss
method; its soundness is proved below, and the search itself runs in the kernel, cut into
chunks (theorems g<i>) to bound kernel memory. -/

/- The general search and its soundness proof are due to tom06700 in commit
ffa95b06bdba3d110498d91cd801f1de14c78c61 of lefttosolve2/open-math-agents.
This specialization uses the prescribed prime divisors in H3 to cut off subtrees. -/
namespace Specified1052

def q0 : List ℕ := [5,7,11,13,19,23,37,43,367]
def q1 : List ℕ := [17,73,5503]

/-- Search tree of composite values with a divisor witness. -/
inductive Tr where
  | e : Tr
  | n : Tr → Nat → Nat → Tr → Tr

def Tr.mem (v : Nat) : Tr → Bool
  | .e => false
  | .n l k _ r => if v == k then true else if v < k then Tr.mem v l else Tr.mem v r

def Tr.ok : Tr → Bool
  | .e => true
  | .n l k w r => (1 < w && w < k && k % w == 0) && Tr.ok l && Tr.ok r

def q2 : Nat → Nat
  | 0 => 1
  | f+1 => Nat.lcm (f+1) (q2 f)

def q4 : Nat := 4095
/-- lcm(1..4095), written out; `q34` checks it -/
def q5 : Nat := 15387534408350567149103713484978124732444746125379805004476971435979172511803707825859280820038431294144575580507457442919191797500294718765889545608859222206521130466900293387865686178340009161674666819982089523043835462128422016511988178647232804918725448146735046181923298697059795573520910473864255788954298629468720224345514287056596541096128141260811570684861058282288145503386466341921611510267888721987391383342522794363868915031274757972243038160121256632322662525425157017575761051822681927590260715099906272268392540287399772707447658106576532853695753737324974247015506989887421164886664263809793636532511687920718394043680776936191762080456390529239986601823862869108416248465349726572977430335676800070661802175378233189835005080877764817399105328469197485228477073883947479441673771966754159040588223689010518519215068974465087369595907971658188728868007602217338273764508305410391727885128674240828641912698034725534894044553132197089341937191111387845980601531582038852791385410230037830356230784067126523146746677919942406937937182680068003181196413105005006449779340058123259203949900501484744022074555122486314104530624481946560183597617814875930433205370854703740492859143675779153174576142299803695283147952056752259349950376785835974956858939891067478744965526607331478779764507890694474219711654044293122268224307170242886705138319557074601348952699258214617105065526369237167368927548911889984378652152122110181361722790561163811802636330571112174965800583928563475940340131870593759819350931589914786771762351528679054321610612460032817644429969966856516530207980489669078553860234536490302255322403022670722513822672657095445444063298522644080125214257341776116800379644635550729607333101506718370895215590420329557158279633620622537998547651217631571200000

def q6 (t : Tr) (v : Nat) : Bool := (q4 < v && Nat.gcd v q5 != 1) || t.mem v

structure Cand where
  v : Nat
  j : Nat
  l : List Nat
  rl : Bool

structure St where
  wn : Nat
  wd : Nat
  used : Nat
  opens : List Nat
  resv : Bool
  xs : List Nat
deriving DecidableEq

def q7 : Nat := 17179869184
def q8 : Nat := 4482558809911421042688
def q9 : Nat := 2250502776992565297274

/-- subset products of `os` bounded by `B`, with their prime lists -/
def q10 : List Nat → Nat → List (Nat × List Nat)
  | [], _ => [(1, [])]
  | o :: os, B => q10 os B ++ (if o ≤ B then (q10 os (B / o)).map (fun p => (o * p.1, o :: p.2)) else [])

def q11 (t : Tr) (N lam j : Nat) (acc : List Cand) (p : Nat × List Nat) : List Cand :=
  let b := lam * p.1
  let tt := Nat.log2 (N / b)
  let v := (b <<< (tt + 1)) - 1
  if v + 1 < 2 * N && v != 31 && v != 61 && !q6 t v then
    { v := v, j := j, l := p.2, rl := tt == 0 && v % q7 == 1 } :: acc
  else acc

/-- all subset products of `os` (times d) bounded via `B`, fed to `q11` -/
noncomputable def q12 (t : Tr) (N lam j : Nat) (os : List Nat) : Nat → Nat → List Nat → List Cand → List Cand :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List Cand → List Cand)
    (fun _ d l acc => q11 t N lam j acc (d, l))
    (fun o _ ih B d l acc =>
      if o ≤ B then ih (B / o) (o * d) (o :: l) (ih B d l acc) else ih B d l acc)
    os

/-- candidates for j = j0, j0+1, ..., j0 + f (lam = 3^j0) -/
noncomputable def q13 (t : Tr) (N : Nat) (os : List Nat) (f : Nat) : Nat → Nat → List Cand → List Cand :=
  Nat.rec (motive := fun _ => Nat → Nat → List Cand → List Cand)
    (fun _ _ acc => acc)
    (fun _ ih j lam acc =>
      if lam < N then ih (j+1) (3*lam) (q12 t N lam j os ((N-1) / lam) 1 [] acc) else acc)
    f

def q14 (a b : Cand) : Bool := a.v ≤ b.v

def q15 (c : Cand) : List Cand → List Cand
  | [] => [c]
  | d :: ds => if c.v ≤ d.v then c :: d :: ds else d :: q15 c ds

def q16 : List Cand → List Cand
  | [] => []
  | c :: cs => q15 c (q16 cs)

noncomputable def q17 (t : Tr) (N : Nat) (s : St) : List Cand :=
  q16 (q13 t N s.opens (5 - s.used + 1) 0 1 [])

def q18 (s : St) (pos : Nat) : Bool :=
  let e := s.opens.length + (5 - s.used)
  s.wn * (pos + 1) ^ (e + 1) * q9 < q8 * s.wd * ((pos - 1) ^ e * (pos - 3))

def q19 (j : Nat) (rl : Bool) (k : Nat) (resv : Bool) : Bool :=
  j ≤ k && (!(resv && j == k) || (rl && 1 ≤ j))

def q20 (s : St) (c : Cand) : Bool :=
  c.l.all (fun o => s.opens.contains o) && q19 c.j c.rl (5 - s.used) s.resv

def q21 (s : St) (c : Cand) : St :=
  { wn := s.wn * (c.v + 1), wd := s.wd * c.v, used := s.used + c.j,
    opens := s.opens.filter (fun o => !c.l.contains o) ++ [c.v],
    resv := s.resv && !(c.rl && 1 ≤ c.j), xs := c.v :: s.xs }

def q22 (s : St) : Bool := 243 * s.wd ≤ 122 * s.wn
def q23 (s : St) : Bool := s.resv && 5 ≤ s.used

structure Cut where
  N : Nat
  xs : List Nat

def q24 : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, m => if m % 3 == 0 then q24 f (m / 3) + 1 else 0

def q25 (s : St) (x : Nat) : St :=
  { wn := s.wn * (x + 1), wd := s.wd * x, used := s.used + q24 64 (x + 1),
    opens := s.opens.filter (fun o => (x + 1) % o != 0) ++ [x],
    resv := s.resv && !((x + 1) % 4 == 2 && x % q7 == 1 && (x + 1) % 3 == 0),
    xs := x :: s.xs }

def q26 : St := { wn := 1984, wd := 1891, used := 0, opens := [], resv := true, xs := [] }

/-- state from the inserted primes, listed newest first -/
def q27 (xs : List Nat) : St := xs.reverse.foldl q25 q26

/-- the branch where candidate `c` is put into the set -/
def q28 (ih : Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (N : Nat) (s : St) (c : Cand) (L' : List Cand) (cs : List Cut) : Option (List Cut) :=
  if q20 s c then
    (if q22 (q21 s c) || q23 (q21 s c) then some cs else ih N (c.v + 1) (q21 s c) L' cs)
  else some cs

/-- one q29 of the search, given the recursive call `ih` -/
noncomputable def q29 (t : Tr) (ih : Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (N pos : Nat) (s : St) (L : List Cand) (cs : List Cut) : Option (List Cut) :=
  if q18 s pos then some cs else
  match L with
  | [] =>
    match cs with
    | c :: cs' =>
      if 2 * N - 1 == c.N && s.xs == c.xs then (if s == q27 c.xs then some cs' else none)
      else ih (2 * N - 1) (2 * N - 1) s (q17 t (2 * N - 1) s) cs
    | [] => ih (2 * N - 1) (2 * N - 1) s (q17 t (2 * N - 1) s) cs
  | c :: L' =>
    if c.v < pos then ih N pos s L' cs else
    match q28 ih N s c L' cs with
    | none => none
    | some cs1 => ih N (c.v + 1) s L' cs1

noncomputable def q30 (t : Tr) (fuel : Nat) : Nat → Nat → St → List Cand → List Cut → Option (List Cut) :=
  Nat.rec (motive := fun _ => Nat → Nat → St → List Cand → List Cut → Option (List Cut))
    (fun _ _ _ _ _ => none) (fun _ ih => q29 t ih) fuel

noncomputable def q31 (t : Tr) (fuel : Nat) (c : Cut) (cs : List Cut) : Bool :=
  let s := q27 c.xs
  match q30 t fuel c.N c.N s (q17 t c.N s) cs with
  | some [] => true
  | _ => false

/- Part A: elementary facts about the computable checker. -/

theorem q32 : ∀ (t : Tr), Tr.ok t = true → ∀ v, Tr.mem v t = true → ¬ v.Prime := by
  intro t
  induction t with
  | e => intro _ v h; simp [Tr.mem] at h
  | n l k w r ihl ihr =>
    intro hok v hm hp
    simp only [Tr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hl⟩, hr⟩ := hok
    simp only [Tr.mem] at hm
    by_cases hv : v = k
    · subst hv
      have hdvd : w ∣ v := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
    · simp only [beq_iff_eq, hv, if_false] at hm
      split_ifs at hm
      · exact ihl hl v hm hp
      · exact ihr hr v hm hp

theorem q33 : ∀ n p : ℕ, p.Prime → p ∣ q2 n → p ≤ n := by
  intro n
  induction n with
  | zero => intro p hp h; simp [q2] at h; exact absurd h hp.ne_one
  | succ f ih =>
    intro p hp h
    simp only [q2] at h
    have h2 : p ∣ (f + 1) * q2 f := h.trans (Nat.lcm_dvd_mul _ _)
    rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
    · exact Nat.le_of_dvd (by omega) h3
    · exact (ih p hp h3).trans (by omega)

theorem q34 : q5 = q2 q4 := by decide +kernel

theorem q35 (t : Tr) (ht : Tr.ok t = true) (v : ℕ) (h : q6 t v = true) :
    ¬ v.Prime := by
  intro hp
  simp only [q6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h1, h2⟩ | h
  · apply h2
    rcases (Nat.coprime_or_dvd_of_prime hp q5) with hc | hd
    · exact hc
    · rw [q34] at hd
      exact absurd (q33 q4 v hp hd) (by omega)
  · exact q32 t ht v h hp

/- insertion sort -/

theorem q36 (c : Cand) : ∀ (L : List Cand) (x : Cand), x ∈ q15 c L ↔ x = c ∨ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [q15]
  | cons d ds ih =>
    intro x
    simp only [q15]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

theorem q37 : ∀ (L : List Cand) (x : Cand), x ∈ q16 L ↔ x ∈ L := by
  intro L
  induction L with
  | nil => intro x; simp [q16]
  | cons c cs ih => intro x; simp [q16, q36, ih]

theorem q38 (c : Cand) : ∀ (L : List Cand), L.Pairwise (fun a b => a.v ≤ b.v) →
    (q15 c L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => intro _; simp [q15]
  | cons d ds ih =>
    intro h
    rw [List.pairwise_cons] at h
    simp only [q15]
    split_ifs with hcd
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hcd
      · exact hcd.trans (h.1 y hy)
    · rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro y hy
      rcases (q36 c ds y).mp hy with rfl | hy
      · omega
      · exact h.1 y hy

theorem q39 : ∀ (L : List Cand), (q16 L).Pairwise (fun a b => a.v ≤ b.v) := by
  intro L
  induction L with
  | nil => simp [q16]
  | cons c cs ih => exact q38 c _ ih

/- candidate construction -/

/-- the value built from `b = lam * d` in the window starting at `N` -/
def q40 (N b : ℕ) : ℕ := (b <<< (Nat.log2 (N / b) + 1)) - 1

def q41 (t : Tr) (N v : ℕ) : Bool := v + 1 < 2 * N && v != 31 && v != 61 && !q6 t v

theorem q42 (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand) :
    c ∈ q11 t N lam j acc p ↔ c ∈ acc ∨
      (q41 t N (q40 N (lam * p.1)) = true ∧
        c = { v := q40 N (lam * p.1), j := j, l := p.2,
              rl := Nat.log2 (N / (lam * p.1)) == 0 && q40 N (lam * p.1) % q7 == 1 }) := by
  unfold q11
  simp only [q41, q40]
  split_ifs with h
  · simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr ⟨h, h1⟩
      · exact Or.inl h1
    · rintro (h1 | ⟨_, h1⟩)
      · exact Or.inr h1
      · exact Or.inl h1
  · constructor
    · intro h1; exact Or.inl h1
    · rintro (h1 | ⟨h2, _⟩)
      · exact h1
      · exact absurd h2 h

theorem q43 (t : Tr) (N lam j : ℕ) (acc : List Cand) (p : ℕ × List ℕ) (c : Cand)
    (h : c ∈ acc) : c ∈ q11 t N lam j acc p := (q42 t N lam j acc p c).mpr (Or.inl h)

/-- the shape of `q40`: b * 2^i with N < b * 2^i -/
theorem q44 (N b : ℕ) (hb : 0 < b) :
    ∃ i, 1 ≤ i ∧ q40 N b + 1 = b * 2 ^ i ∧ N < b * 2 ^ i ∧
      (i = 1 ↔ Nat.log2 (N / b) = 0) ∧ i = Nat.log2 (N / b) + 1 := by
  refine ⟨Nat.log2 (N / b) + 1, by omega, ?_, ?_, by omega, rfl⟩
  · unfold q40
    rw [Nat.shiftLeft_eq]
    have : 0 < b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_pos hb (Nat.pow_pos (by norm_num))
    omega
  · have h1 : N / b < 2 ^ (Nat.log2 (N / b) + 1) := Nat.lt_log2_self
    have h2 : N / b + 1 ≤ 2 ^ (Nat.log2 (N / b) + 1) := h1
    have h3 : N < b * (N / b + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.lt_div_mul_add (a := N) hb
      linarith [Nat.mul_comm b (N / b)]
    calc N < b * (N / b + 1) := h3
      _ ≤ b * 2 ^ (Nat.log2 (N / b) + 1) := Nat.mul_le_mul_left _ h2

theorem q45 (N b : ℕ) (hb : 0 < b) (hbN : b ≤ N) :
    b * 2 ^ Nat.log2 (N / b) ≤ N := by
  have hq : N / b ≠ 0 := by
    have := Nat.div_pos hbN hb; omega
  have h1 := Nat.log2_self_le hq
  calc b * 2 ^ Nat.log2 (N / b) ≤ b * (N / b) := Nat.mul_le_mul_left _ h1
    _ ≤ N := Nat.mul_div_le N b

/-- uniqueness: a value b * 2^a in (N, 2N) is the q40 value -/
theorem q46 (N b a : ℕ) (hb : 0 < b) (hbN : b ≤ N) (h1 : N < b * 2 ^ a) (h2 : b * 2 ^ a < 2 * N) :
    q40 N b + 1 = b * 2 ^ a := by
  obtain ⟨i, hi1, hiv, hhi, _, hi⟩ := q44 N b hb
  have hlo : b * 2 ^ (i - 1) ≤ N := by rw [hi, Nat.add_sub_cancel]; exact q45 N b hb hbN
  rw [hiv]
  rcases lt_trichotomy a i with h | h | h
  · exfalso
    have : b * 2 ^ a ≤ b * 2 ^ (i - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · rw [h]
  · exfalso
    have : b * 2 ^ (i + 1) ≤ b * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_succ] at this
    nlinarith

/- Part B: the candidate generator. -/

theorem q47 (t : Tr) (N lam j B d : ℕ) (l : List ℕ) (acc : List Cand) :
    q12 t N lam j [] B d l acc = q11 t N lam j acc (d, l) := rfl

theorem q48 (t : Tr) (N lam j o : ℕ) (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand) :
    q12 t N lam j (o :: os) B d l acc =
      if o ≤ B then q12 t N lam j os (B / o) (o * d) (o :: l) (q12 t N lam j os B d l acc)
      else q12 t N lam j os B d l acc := rfl

theorem q49 (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ) (acc : List Cand)
    (c : Cand), c ∈ acc → c ∈ q12 t N lam j os B d l acc := by
  intro os
  induction os with
  | nil => intro B d l acc c h; exact q43 _ _ _ _ _ _ _ h
  | cons o os ih =>
    intro B d l acc c h
    rw [q48]
    split_ifs
    · exact ih _ _ _ _ c (ih _ _ _ _ c h)
    · exact ih _ _ _ _ c h

theorem q50 (t : Tr) (N lam j : ℕ) (O : ℕ → Prop) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (c : Cand), (∀ o ∈ os, O o) → d = l.prod → (∀ o ∈ l, O o) →
    c ∈ q12 t N lam j os B d l acc →
    c ∈ acc ∨ ∃ l' : List ℕ, (∀ o ∈ l', O o) ∧ c ∈ q11 t N lam j [] (l'.prod, l') := by
  intro os
  induction os with
  | nil =>
    intro B d l acc c _ hd hl h
    rw [q47, q42] at h
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr ⟨l, hl, ?_⟩
      rw [q42]; exact Or.inr (hd ▸ h)
  | cons o os ih =>
    intro B d l acc c hos hd hl h
    have hos' : ∀ x ∈ os, O x := fun x hx => hos x (List.mem_cons_of_mem _ hx)
    rw [q48] at h
    split_ifs at h
    · rcases ih _ _ _ _ c hos' (by simp [hd]) (by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hos _ List.mem_cons_self
          · exact hl x hx) h with h | h
      · exact ih _ _ _ _ c hos' hd hl h
      · exact Or.inr h
    · exact ih _ _ _ _ c hos' hd hl h

theorem q51 (t : Tr) (N lam j : ℕ) : ∀ (os : List ℕ) (B d : ℕ) (l : List ℕ)
    (acc : List Cand) (S : Finset ℕ), (∀ o ∈ os, 0 < o) → (∀ o ∈ S, o ∈ os) →
    ∏ o ∈ S, o ≤ B → q41 t N (q40 N (lam * (d * ∏ o ∈ S, o))) = true →
    ∃ c ∈ q12 t N lam j os B d l acc, c.v = q40 N (lam * (d * ∏ o ∈ S, o)) := by
  intro os
  induction os with
  | nil =>
    intro B d l acc S _ hS _ hc
    have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hS x hx)
    subst hS0
    simp only [Finset.prod_empty, Nat.mul_one] at hc ⊢
    refine ⟨_, (q42 t N lam j acc (d, l) _).mpr (Or.inr ⟨hc, rfl⟩), rfl⟩
  | cons o os ih =>
    intro B d l acc S hpos hS hB hc
    have hpos' : ∀ x ∈ os, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ho : 0 < o := hpos o List.mem_cons_self
    rw [q48]
    by_cases hoS : o ∈ S
    · have hsplit : ∏ x ∈ S, x = o * ∏ x ∈ S.erase o, x := (Finset.mul_prod_erase S (fun x => x) hoS).symm
      have hS' : ∀ x ∈ S.erase o, x ∈ os := by
        intro x hx
        have hxo := Finset.ne_of_mem_erase hx
        rcases List.mem_cons.mp (hS x (Finset.mem_of_mem_erase hx)) with h | h
        · exact absurd h hxo
        · exact h
      have hP1 : 1 ≤ ∏ x ∈ S.erase o, x := by
        apply Nat.one_le_iff_ne_zero.mpr
        rw [Finset.prod_ne_zero_iff]
        intro x hx; have := hpos' x (hS' x hx); omega
      have hoB : o ≤ B := by rw [hsplit] at hB; nlinarith
      rw [if_pos hoB]
      have hB' : ∏ x ∈ S.erase o, x ≤ B / o := by
        rw [Nat.le_div_iff_mul_le ho]; rw [hsplit] at hB; linarith [Nat.mul_comm o (∏ x ∈ S.erase o, x)]
      have he : lam * (d * ∏ x ∈ S, x) = lam * (o * d * ∏ x ∈ S.erase o, x) := by
        rw [hsplit]; ring
      rw [he] at hc ⊢
      exact ih _ _ _ _ _ hpos' hS' hB' hc
    · have hS' : ∀ x ∈ S, x ∈ os := by
        intro x hx
        rcases List.mem_cons.mp (hS x hx) with h | h
        · exact absurd (h ▸ hx) hoS
        · exact h
      obtain ⟨c, hc1, hc2⟩ := ih B d l acc S hpos' hS' hB hc
      split_ifs
      · exact ⟨c, q49 t N lam j os _ _ _ _ c hc1, hc2⟩
      · exact ⟨c, hc1, hc2⟩

theorem q52 (t : Tr) (N : ℕ) (os : List ℕ) (j lam : ℕ) (acc : List Cand) :
    q13 t N os 0 j lam acc = acc := rfl

theorem q53 (t : Tr) (N : ℕ) (os : List ℕ) (f j lam : ℕ) (acc : List Cand) :
    q13 t N os (f + 1) j lam acc =
      if lam < N then q13 t N os f (j + 1) (3 * lam) (q12 t N lam j os ((N - 1) / lam) 1 [] acc)
      else acc := rfl

theorem q54 (t : Tr) (N : ℕ) (os : List ℕ) : ∀ (f j lam : ℕ) (acc : List Cand) (c : Cand),
    c ∈ acc → c ∈ q13 t N os f j lam acc := by
  intro f
  induction f with
  | zero => intro j lam acc c h; exact h
  | succ f ih =>
    intro j lam acc c h
    rw [q53]
    split_ifs
    · exact ih _ _ _ c (q49 _ _ _ _ _ _ _ _ _ c h)
    · exact h

theorem q55 (t : Tr) (N : ℕ) (os : List ℕ) (O : ℕ → Prop) (hos : ∀ o ∈ os, O o) :
    ∀ (f j : ℕ) (acc : List Cand) (c : Cand), c ∈ q13 t N os f j (3 ^ j) acc →
    c ∈ acc ∨ ∃ j' l', (∀ o ∈ l', O o) ∧ c ∈ q11 t N (3 ^ j') j' [] (l'.prod, l') := by
  intro f
  induction f with
  | zero => intro j acc c h; exact Or.inl h
  | succ f ih =>
    intro j acc c h
    rw [q53] at h
    split_ifs at h
    · rw [show 3 * 3 ^ j = 3 ^ (j + 1) by ring] at h
      rcases ih _ _ c h with h | h
      · rcases q50 t N (3 ^ j) j O os _ 1 [] acc c hos rfl (by simp) h with h | ⟨l', hl', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, l', hl', h⟩
      · exact Or.inr h
    · exact Or.inl h

theorem q56 (t : Tr) (N : ℕ) (os : List ℕ) (V j' : ℕ)
    (hE : ∀ acc0 : List Cand, ∃ c ∈ q12 t N (3 ^ j') j' os ((N - 1) / 3 ^ j') 1 [] acc0, c.v = V)
    (hj' : 3 ^ j' < N) :
    ∀ (f j : ℕ) (acc : List Cand), j ≤ j' → j' < j + f → ∃ c ∈ q13 t N os f j (3 ^ j) acc, c.v = V := by
  intro f
  induction f with
  | zero => intro j acc h1 h2; omega
  | succ f ih =>
    intro j acc h1 h2
    rw [q53]
    have hlt : 3 ^ j < N := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h1) hj'
    rw [if_pos hlt, show 3 * 3 ^ j = 3 ^ (j + 1) by ring]
    by_cases hj : j = j'
    · subst hj
      obtain ⟨c, hc, hv⟩ := hE acc
      exact ⟨c, q54 _ _ _ _ _ _ _ c hc, hv⟩
    · exact ih (j + 1) _ (by omega) (by omega)

/-- what the window list guarantees about each of its entries -/
def q57 (X : Finset ℕ) (N : ℕ) (c : Cand) : Prop :=
  N ≤ c.v ∧ c.v + 1 < 2 * N ∧ c.v ≠ 31 ∧ c.v ≠ 61 ∧ (∀ o ∈ c.l, o ∈ X) ∧
  ∃ i, 1 ≤ i ∧ c.v + 1 = 2 ^ i * (3 ^ c.j * c.l.prod) ∧ (i = 1 → c.v % q7 = 1 → c.rl = true)

theorem q58 {X Y : Finset ℕ} (h : X ⊆ Y) {N : ℕ} {c : Cand} (hc : q57 X N c) : q57 Y N c :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun o ho => h (hc.2.2.2.2.1 o ho), hc.2.2.2.2.2⟩

theorem q59 (t : Tr) (X : Finset ℕ) (N j : ℕ) (l : List ℕ) (c : Cand)
    (hX : ∀ o ∈ l, o ∈ X) (hpos : ∀ o ∈ l, 0 < o) (h : c ∈ q11 t N (3 ^ j) j [] (l.prod, l)) :
    q57 X N c := by
  rw [q42] at h
  rcases h with h | ⟨hc, rfl⟩
  · simp at h
  have hb : 0 < 3 ^ j * l.prod := Nat.mul_pos (Nat.pow_pos (by norm_num)) (List.prod_pos hpos)
  obtain ⟨i, hi1, hiv, hN, hi1', _⟩ := q44 N (3 ^ j * l.prod) hb
  simp only [q41, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ := hc
  refine ⟨by simp only; omega, h1, h2, h3, hX, i, hi1, ?_, ?_⟩
  · simp only; rw [hiv]; ring
  · intro hi hm
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hi1'.mp hi, hm⟩

theorem q60 (t : Tr) (X : Finset ℕ) (N : ℕ) (s : St) (hX : ∀ o ∈ s.opens, o ∈ X)
    (hpos : ∀ o ∈ s.opens, 0 < o) : ∀ c ∈ q17 t N s, q57 X N c := by
  intro c hc
  unfold q17 at hc
  rw [q37] at hc
  rcases q55 t N s.opens (fun o => o ∈ X ∧ 0 < o) (fun o ho => ⟨hX o ho, hpos o ho⟩)
      _ 0 [] c (by simpa using hc) with h | ⟨j', l', hl', h⟩
  · simp at h
  · exact q59 t X N j' l' c (fun o ho => (hl' o ho).1) (fun o ho => (hl' o ho).2) h

theorem q61 (t : Tr) (N : ℕ) (s : St) : (q17 t N s).Pairwise (fun a b => a.v ≤ b.v) :=
  q39 _

/- Part C: the semantic invariant, the window rule and the kill rules. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le B_step B_anti one_add_le_B path_bound
  tail_bound two_pow_of_no_odd_prime prod_le_pow_of_card B_nonneg)

/-- The facts about the set `P` of simple odd primes of `n` (other than 3) that the search uses.
`q` is a prime of `2^a+1` with `q = 2 (mod 3)`. -/
structure Ctx (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  ne2 : ∀ p ∈ P, p ≠ 2
  ne3 : ∀ p ∈ P, p ≠ 3
  child : ∀ p ∈ P, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ P
  uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  sqf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  m31 : 31 ∈ P
  m61 : 61 ∈ P
  no61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  ledger : ¬ 3 ^ 6 ∣ ∏ p ∈ P, (p + 1)
  qP : q ∈ P
  q3 : q % 3 = 2
  qm : q % q7 = 1
  wlow : q8 * ∏ p ∈ P, p ≤ q9 * ∏ p ∈ P, (p + 1)
  whigh : 122 * ∏ p ∈ P, (p + 1) < 243 * ∏ p ∈ P, p
  needed : ∀ z ∈ q0, z ∈ P
  forbidden : ∀ z ∈ q1, z ∉ P

/-- The invariant of a search state `s` at position `pos` of the window `[N, 2N-1)`,
`X` being the set of primes of `P` decided to be in. -/
structure InvX (P : Finset ℕ) (q N pos : ℕ) (s : St) (X : Finset ℕ) : Prop where
  sub : X ⊆ P
  h31 : 31 ∈ X
  h61 : 61 ∈ X
  below : ∀ p ∈ P, p < pos → p ∈ X
  small : ∀ x ∈ X, x < pos ∨ x = 31 ∨ x = 61
  wn : s.wn = ∏ x ∈ X, (x + 1)
  wd : s.wd = ∏ x ∈ X, x
  opn : ∀ c ∈ X, ∀ p ∈ P, p ∉ X → c ∣ p + 1 → c ∈ s.opens
  opX : ∀ o ∈ s.opens, o ∈ X
  used : s.used ≤ 5
  led : ¬ 3 ^ (5 - s.used + 1) ∣ ∏ p ∈ P \ X, (p + 1)
  res : s.resv = true → q ∉ X
  hN : 5 ≤ N
  hpos : N ≤ pos
  hposN : pos + 1 ≤ 2 * N

/-- every prime of `P` not in `X` in `[pos, 2N-1)` is listed -/
def q62 (P X : Finset ℕ) (N pos : ℕ) (L : List Cand) : Prop :=
  ∀ p ∈ P, p ∉ X → pos ≤ p → p + 1 < 2 * N → ∃ c ∈ L, c.v = p

/-- a cut is good when no state of the invariant exists there -/
def q63 (c : Cut) : Prop :=
  ∀ P q, Ctx P q → ∀ X, InvX P q c.N c.N (q27 c.xs) X → False

theorem q64 {c : Cut} {p : ℕ} (hr : p ∈ q0)
    (hp : p < c.N) (hn : ¬ p ∣ (q27 c.xs).wd) : q63 c := by
  intro P q hc X hi
  apply hn
  rw [hi.wd]
  exact Finset.dvd_prod_of_mem (fun x : ℕ => x) (hi.below p (hc.needed p hr) hp)

theorem q65 {c : Cut} {p : ℕ} (hb : p ∈ q1)
    (hp : p.Prime) (hd : p ∣ (q27 c.xs).wd) : q63 c := by
  intro P q hc X hi
  rw [hi.wd] at hd
  obtain ⟨x, hx, hxdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  have hxP := hi.sub hx
  have hpx : p = x := (Nat.prime_dvd_prime_iff_eq hp (hc.prime x hxP)).mp hxdiv
  exact hc.forbidden p hb (hpx ▸ hxP)

section facts
variable {P : Finset ℕ} {q : ℕ}

theorem Ctx.ge5 (hc : Ctx P q) {p : ℕ} (hp : p ∈ P) : 5 ≤ p := by
  have h1 := (hc.prime p hp).two_le
  have h2 := hc.ne2 p hp
  have h3 := hc.ne3 p hp
  by_contra h
  have h4 : p = 4 := by omega
  subst h4
  exact absurd (hc.prime 4 hp) (by norm_num)

theorem Ctx.odd (hc : Ctx P q) {p : ℕ} (hp : p ∈ P) : p % 2 = 1 :=
  Nat.odd_iff.mp ((hc.prime p hp).odd_of_ne_two (hc.ne2 p hp))

theorem InvX.prime (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {x : ℕ} (hx : x ∈ X) : x.Prime ∧ x ≠ 2 ∧ x ≠ 3 :=
  ⟨hc.prime x (hi.sub hx), hc.ne2 x (hi.sub hx), hc.ne3 x (hi.sub hx)⟩

theorem InvX.notMem (hi : InvX P q N pos s X) {v : ℕ} (hv : pos ≤ v) (h31 : v ≠ 31) (h61 : v ≠ 61) :
    v ∉ X := by
  intro hx
  rcases hi.small v hx with h | h | h <;> omega

theorem q66 {X : Finset ℕ} {p : ℕ} (hp : p ∈ P) (hpX : p ∉ X) :
    p + 1 ∣ ∏ x ∈ P \ X, (x + 1) :=
  Finset.dvd_prod_of_mem (fun x => x + 1) (Finset.mem_sdiff.mpr ⟨hp, hpX⟩)

/-- a power of 3 dividing some `p + 1` with `p ∉ X` is within the ledger -/
theorem InvX.pow3_le (hi : InvX P q N pos s X) {p j : ℕ} (hp : p ∈ P) (hpX : p ∉ X)
    (hj : 3 ^ j ∣ p + 1) : j ≤ 5 - s.used := by
  by_contra h
  apply hi.led
  exact (Nat.pow_dvd_pow 3 (by omega)).trans (hj.trans (q66 hp hpX))

theorem q67 (hc : Ctx P q) : 3 ∣ q + 1 := by
  have := hc.q3; omega

/-- the root `q`, if it is a listed candidate, has the root-like shape -/
theorem q68 (hc : Ctx P q) {X : Finset ℕ} {N : ℕ} {c : Cand} (hX : ∀ x ∈ X, x ∈ P)
    (hh : q57 X N c) (hq : c.v = q) : c.rl = true ∧ 1 ≤ c.j := by
  obtain ⟨_, _, _, _, hl, i, hi1, heq, hrl⟩ := hh
  have h3l : ¬ 3 ∣ c.l.prod := by
    intro h
    obtain ⟨o, ho, h3o⟩ := (Prime.dvd_prod_iff Nat.prime_three.prime).mp h
    have hoP := hX o (hl o ho)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hc.prime o hoP)).mp h3o
    exact hc.ne3 o hoP this.symm
  have hj : 1 ≤ c.j := by
    by_contra hj
    have hj0 : c.j = 0 := by omega
    rw [hj0, pow_zero, one_mul] at heq
    have h3 := q67 hc
    rw [← hq, heq] at h3
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · exact h3l h
  refine ⟨?_, hj⟩
  have hqm : q % q7 = 1 := hc.qm
  have hi : i = 1 := by
    by_contra hne
    have h4 : 2 ^ 2 ∣ c.v + 1 := by
      rw [heq]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
    have h4' : (c.v + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h4)
    unfold q7 at hqm
    omega
  exact hrl hi (hq ▸ hqm)

end facts

/- Part D: the window rule.  At the start of a window, every prime of P \ X in [N, 2N-1) is
in the generated list. -/

section window
variable {P : Finset ℕ} {q : ℕ}

theorem q69 (t : Tr) (ht : Tr.ok t = true) (hc : Ctx P q) {N : ℕ} {s : St} {X : Finset ℕ}
    (hi : InvX P q N N s X) : q62 P X N N (q17 t N s) := by
  intro p hp hpX hNp hp2N
  have hpp := hc.prime p hp
  have hp2 := hc.ne2 p hp
  have hm0 : p + 1 ≠ 0 := by omega
  obtain ⟨a2, m1, hm1odd, hm⟩ := Nat.exists_eq_two_pow_mul_odd hm0
  have hm10 : m1 ≠ 0 := by rintro rfl; simp at hm1odd
  obtain ⟨a3, m2, h3m2, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 3 (by norm_num)
  have hm20 : m2 ≠ 0 := by rintro rfl; exact hm10 (by simpa using hm1)
  have hm2odd : ¬ 2 ∣ m2 := by
    intro h
    have : 2 ∣ m1 := hm1 ▸ Dvd.dvd.mul_left h _
    exact (Nat.not_even_iff_odd.mpr hm1odd) (even_iff_two_dvd.mpr this)
  have hm2dvd : m2 ∣ p + 1 := by
    rw [hm, hm1]; exact ⟨2 ^ a2 * 3 ^ a3, by ring⟩
  -- every prime of m2 is open
  have hprim : ∀ c ∈ m2.primeFactors, c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∈ s.opens := by
    intro c hcm
    have hcp := Nat.prime_of_mem_primeFactors hcm
    have hcd := Nat.dvd_of_mem_primeFactors hcm
    have hc2 : c ≠ 2 := by rintro rfl; exact hm2odd hcd
    have hc3 : c ≠ 3 := by rintro rfl; exact h3m2 hcd
    have hcd' : c ∣ p + 1 := hcd.trans hm2dvd
    have hcP := hc.child p hp c hcp hc2 hc3 hcd'
    have h2c := two_mul_le hcp hc2 hpp hp2 hcd'
    have hcX : c ∈ X := hi.below c hcP (by omega)
    exact ⟨hcp, hc2, hc3, hi.opn c hcX p hp hpX hcd'⟩
  have hsq : Squarefree m2 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxd : x ∣ m2 := (Dvd.intro _ rfl).trans hxx
    by_cases hx2 : x = 2
    · subst hx2; exact hm2odd hxd
    by_cases hx3 : x = 3
    · subst hx3; exact h3m2 hxd
    exact hc.sqf x hx hx2 hx3 p hp (hxx.trans hm2dvd)
  have hprod : ∏ c ∈ m2.primeFactors, c = m2 := Nat.prod_primeFactors_of_squarefree hsq
  -- the 2-part is at least 2
  have ha2 : 1 ≤ a2 := by
    rcases Nat.eq_zero_or_pos a2 with h | h
    · subst h
      have hodd := hc.odd hp
      rw [pow_zero, one_mul] at hm
      have : (p + 1) % 2 = 1 := by rw [hm]; exact Nat.odd_iff.mp hm1odd
      omega
    · exact h
  set b := 3 ^ a3 * m2 with hb
  have hbpos : 0 < b := Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pos_of_ne_zero hm20)
  have hmb : p + 1 = b * 2 ^ a2 := by rw [hm, hm1, hb]; ring
  have hbN : 2 * b ≤ p + 1 := by
    rw [hmb]
    calc 2 * b = b * 2 ^ 1 := by ring
      _ ≤ b * 2 ^ a2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha2)
  have hbN' : b ≤ N - 1 := by omega
  -- the ledger bound for j = a3
  have hj : a3 ≤ 5 - s.used := hi.pow3_le hp hpX (by rw [hm, hm1]; exact ⟨2 ^ a2 * m2, by ring⟩)
  have h3N : 3 ^ a3 < N := by
    have : 3 ^ a3 ≤ b := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm20)
    omega
  -- the value built from b is p
  have hv : q40 N (3 ^ a3 * (1 * ∏ c ∈ m2.primeFactors, c)) = p := by
    rw [hprod, Nat.one_mul, ← hb]
    have := q46 N b a2 hbpos (by omega) (by omega) (by omega)
    omega
  have hcond : q41 t N p = true := by
    have h31 : p ≠ 31 := fun h => hpX (h ▸ hi.h31)
    have h61 : p ≠ 61 := fun h => hpX (h ▸ hi.h61)
    have hcomp : q6 t p = false := by
      by_contra h
      exact q35 t ht p (by simpa using h) hpp
    simp [q41, hp2N, h31, h61, hcomp]
  have hE : ∀ acc0 : List Cand, ∃ c ∈ q12 t N (3 ^ a3) a3 s.opens ((N - 1) / 3 ^ a3) 1 [] acc0,
      c.v = p := by
    intro acc0
    have hopos : ∀ o ∈ s.opens, 0 < o := fun o ho => (hi.prime hc (hi.opX o ho)).1.pos
    have hS : ∀ o ∈ m2.primeFactors, o ∈ s.opens := fun o ho => (hprim o ho).2.2.2
    have hB : ∏ o ∈ m2.primeFactors, o ≤ (N - 1) / 3 ^ a3 := by
      rw [hprod, Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
      rw [Nat.mul_comm]; exact hbN'
    obtain ⟨c, hc1, hc2⟩ := q51 t N (3 ^ a3) a3 s.opens _ 1 [] acc0 m2.primeFactors
      hopos hS hB (by rw [hv]; exact hcond)
    exact ⟨c, hc1, hc2.trans hv⟩
  obtain ⟨c, hc1, hc2⟩ := q56 t N s.opens p a3 hE h3N (5 - s.used + 1) 0 [] (by omega)
    (by omega)
  refine ⟨c, ?_, hc2⟩
  unfold q17
  rw [q37]
  simpa using hc1

end window

/- Part E: the tail bound and the kill rules. -/

section kills
variable {P : Finset ℕ} {q : ℕ}

theorem q70 {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]; linarith

/-- the tail bound of the PR rule: W(P \ X) ≤ β(pos)^(number of opens + k) · (pos+1)/(pos-3) -/
theorem q71 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X) :
    ∏ t ∈ P \ X, (1 + 1 / (t : ℚ)) ≤
      (((pos : ℚ) + 1) / ((pos : ℚ) - 1)) ^ (s.opens.length + (5 - s.used)) *
        (((pos : ℚ) + 1) / ((pos : ℚ) - 3)) := by
  classical
  have hpos5 : 5 ≤ pos := le_trans hi.hN hi.hpos
  set q97 := P \ X with hTdef
  have hT : ∀ t ∈ q97, t ∈ P ∧ t ∉ X ∧ pos ≤ t := by
    intro t ht
    obtain ⟨htP, htX⟩ := Finset.mem_sdiff.mp ht
    refine ⟨htP, htX, ?_⟩
    by_contra h
    exact htX (hi.below t htP (by omega))
  have h0T : (0 : ℕ) ∉ q97 := fun h => Nat.not_prime_zero (hc.prime 0 (hT 0 h).1)
  let β : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  let g : ℕ → ℕ := fun p => if h : ∃ c ∈ q97, c ∣ p + 1 then h.choose else 0
  have hg : ∀ p, (∃ c ∈ q97, c ∣ p + 1) → g p ∈ q97 ∧ g p ∣ p + 1 := by
    intro p h; simp only [g, dif_pos h]; exact h.choose_spec
  have hgT : ∀ p, g p ∈ q97 → g p ∣ p + 1 := by
    intro p h
    by_cases hex : ∃ c ∈ q97, c ∣ p + 1
    · exact (hg p hex).2
    · simp only [g, dif_neg hex] at h; exact absurd h h0T
  have hM : ∀ m ∈ q97.filter (fun m => g m ∉ q97), m ∈ q97 ∧ ¬ ∃ c ∈ q97, c ∣ m + 1 := by
    intro m hm
    obtain ⟨hmT, hgm⟩ := Finset.mem_filter.mp hm
    exact ⟨hmT, fun hex => hgm (hg m hex).1⟩
  have key := path_bound g β q97.card q97 rfl
    (fun p hp => (hc.prime p (hT p hp).1).pos)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      have := two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
        (hgT p hgp)
      have := (hc.prime _ hcP).two_le
      omega)
    (by
      intro p hp p' hp' hgp he
      have hcP := (hT _ hgp).1
      have h1 := hgT p hgp
      have h2 : g p ∣ p' + 1 := he ▸ hgT p' (he ▸ hgp)
      exact hc.uniq _ (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.ne3 _ hcP) p (hT p hp).1 p' (hT p' hp').1 h1 h2)
    (fun p hp => one_add_le_B (hc.prime p (hT p hp).1).two_le)
    (by
      intro p hp hgp
      have hcP := (hT _ hgp).1
      exact B_step (hc.prime _ hcP).two_le
        (two_mul_le (hc.prime _ hcP) (hc.ne2 _ hcP) (hc.prime p (hT p hp).1) (hc.ne2 p (hT p hp).1)
          (hgT p hgp)))
  refine key.trans ?_
  set M := q97.filter (fun m => g m ∉ q97) with hMdef
  have hβ0 : ∀ m ∈ M, 0 ≤ β m := fun m hm =>
    B_nonneg (le_trans (by norm_num) (hc.prime m (hT m (hM m hm).1).1).two_le)
  have hβpos : ∀ m ∈ M, β m ≤ β pos := fun m hm => B_anti (by omega) (hT m (hM m hm).1).2.2
  have hβ1 : (1 : ℚ) ≤ β pos := q70 (by omega)
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun m => ∃ c ∈ X, c ∣ m + 1)]
  set M1 := M.filter (fun m => ∃ c ∈ X, c ∣ m + 1)
  set Mr := M.filter (fun m => ¬ ∃ c ∈ X, c ∣ m + 1)
  rw [← Finset.prod_filter_mul_prod_filter_not Mr (fun m => 3 ∣ m + 1)]
  set M2 := Mr.filter (fun m => 3 ∣ m + 1)
  set M3 := Mr.filter (fun m => ¬ 3 ∣ m + 1)
  have hM1M : ∀ m ∈ M1, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hMrM : ∀ m ∈ Mr, m ∈ M := fun m hm => (Finset.mem_filter.mp hm).1
  have hM2M : ∀ m ∈ M2, m ∈ M := fun m hm => hMrM m (Finset.mem_filter.mp hm).1
  have hM3M : ∀ m ∈ M3, m ∈ M := fun m hm => hMrM m (Finset.mem_filter.mp hm).1
  -- (1) non-leaves: injection into the open primes
  have b1 : ∏ m ∈ M1, β m ≤ β pos ^ s.opens.length := by
    apply prod_le_pow_of_card hβ1 (fun m hm => ⟨hβ0 m (hM1M m hm), hβpos m (hM1M m hm)⟩)
    have hex : ∀ m ∈ M1, ∃ c ∈ X, c ∣ m + 1 := fun m hm => (Finset.mem_filter.mp hm).2
    let φ : ℕ → ℕ := fun m => if h : ∃ c ∈ X, c ∣ m + 1 then h.choose else 0
    have hφ : ∀ m ∈ M1, φ m ∈ X ∧ φ m ∣ m + 1 := by
      intro m hm; simp only [φ, dif_pos (hex m hm)]; exact (hex m hm).choose_spec
    calc M1.card ≤ s.opens.toFinset.card := by
          apply Finset.card_le_card_of_injOn φ
          · intro m hm
            have hmT := hT m (hM m (hM1M m hm)).1
            exact List.mem_toFinset.mpr (hi.opn _ (hφ m hm).1 m hmT.1 hmT.2.1 (hφ m hm).2)
          · intro m hm m' hm' he
            have hcX := (hφ m hm).1
            obtain ⟨hcp, hc2, hc3⟩ := hi.prime hc hcX
            exact hc.uniq _ hcp hc2 hc3 m (hT m (hM m (hM1M m hm)).1).1 m'
              (hT m' (hM m' (hM1M m' hm')).1).1 (hφ m hm).2 (he ▸ (hφ m' hm').2)
      _ ≤ s.opens.length := List.toFinset_card_le _
  -- (2) ledger leaves: each uses one unit of 3
  have b2 : ∏ m ∈ M2, β m ≤ β pos ^ (5 - s.used) := by
    apply prod_le_pow_of_card hβ1 (fun m hm => ⟨hβ0 m (hM2M m hm), hβpos m (hM2M m hm)⟩)
    by_contra hcard
    apply hi.led
    have h1 : 3 ^ M2.card ∣ ∏ m ∈ M2, (m + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun m hm => (Finset.mem_filter.mp hm).2)
    have h2 : ∏ m ∈ M2, (m + 1) ∣ ∏ p ∈ P \ X, (p + 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ (fun m hm => (hM (m) (hM2M m hm)).1)
    exact (Nat.pow_dvd_pow 3 (by omega)).trans (h1.trans h2)
  -- (3) Mersenne leaves
  have b3 : ∏ m ∈ M3, β m ≤ ((pos : ℚ) + 1) / ((pos : ℚ) - 3) := by
    have hform : ∀ m ∈ M3, ∃ k, m + 1 = 2 ^ k := by
      intro m hm
      obtain ⟨hmr, h3⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmM, hnX⟩ := Finset.mem_filter.mp hmr
      apply two_pow_of_no_odd_prime
      intro c hcp hc2 hcd
      by_cases hc3 : c = 3
      · exact h3 (hc3 ▸ hcd)
      have hmT := hT m (hM m hmM).1
      have hcP := hc.child m hmT.1 c hcp hc2 hc3 hcd
      by_cases hcX : c ∈ X
      · exact hnX ⟨c, hcX, hcd⟩
      · exact (hM m hmM).2 ⟨c, Finset.mem_sdiff.mpr ⟨hcP, hcX⟩, hcd⟩
    apply tail_bound M3.card M3 pos rfl (by omega) (fun m hm => (hT m (hM m (hM3M m hm)).1).2.2)
    intro a ha b hb hab
    obtain ⟨k1, hk1⟩ := hform a ha
    obtain ⟨q100, hk2⟩ := hform b hb
    have hk : k1 < q100 := by
      by_contra h
      have : 2 ^ q100 ≤ 2 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : 2 ^ (k1 + 1) ≤ 2 ^ q100 := Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_succ] at this
    omega
  have n1 : 0 ≤ ∏ m ∈ M1, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM1M m hm))
  have n2 : 0 ≤ ∏ m ∈ M2, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM2M m hm))
  have n3 : 0 ≤ ∏ m ∈ M3, β m := Finset.prod_nonneg (fun m hm => hβ0 m (hM3M m hm))
  have nb : 0 ≤ β pos := le_trans (by norm_num) hβ1
  calc (∏ m ∈ M1, β m) * ((∏ m ∈ M2, β m) * ∏ m ∈ M3, β m)
      ≤ β pos ^ s.opens.length * (β pos ^ (5 - s.used) * (((pos : ℚ) + 1) / ((pos : ℚ) - 3))) :=
        mul_le_mul b1 (mul_le_mul b2 b3 n3 (pow_nonneg nb _)) (mul_nonneg n2 n3) (pow_nonneg nb _)
    _ = _ := by rw [pow_add]; ring

theorem q72 {X : Finset ℕ} (hX : X ⊆ P) (f : ℕ → ℕ) :
    ∏ p ∈ P, f p = (∏ x ∈ X, f x) * ∏ p ∈ P \ X, f p := by
  rw [← Finset.prod_sdiff hX, Nat.mul_comm]

theorem q73 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : q18 s pos = true) : False := by
  have hpos5 : 5 ≤ pos := le_trans hi.hN hi.hpos
  set e := s.opens.length + (5 - s.used) with he
  have hlk : s.wn * (pos + 1) ^ (e + 1) * q9 < q8 * s.wd * ((pos - 1) ^ e * (pos - 3)) := by
    simpa [q18, he] using h
  have htail := q71 hc hi
  rw [← he] at htail
  set A := ∏ x ∈ X, (x + 1)
  set B := ∏ x ∈ X, x
  set A' := ∏ p ∈ P \ X, (p + 1)
  set B' := ∏ p ∈ P \ X, p
  have hB'pos : 0 < B' := Finset.prod_pos (fun p hp => (hc.prime p (Finset.mem_sdiff.mp hp).1).pos)
  have hBpos : 0 < B := Finset.prod_pos (fun p hp => (hc.prime p (hi.sub hp)).pos)
  have hwl := hc.wlow
  rw [q72 hi.sub, q72 hi.sub (fun p => p + 1)] at hwl
  rw [hi.wn, hi.wd] at hlk
  have hWT : ∏ t ∈ P \ X, (1 + 1 / (t : ℚ)) = (A' : ℚ) / B' := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro t ht
    have : (t : ℚ) ≠ 0 := by
      have := (hc.prime t (Finset.mem_sdiff.mp ht).1).pos; positivity
    push_cast; field_simp
  rw [hWT] at htail
  have hp1 : ((pos - 1 : ℕ) : ℚ) = (pos : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hp3 : ((pos - 3 : ℕ) : ℚ) = (pos : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hposq : (5 : ℚ) ≤ pos := by exact_mod_cast hpos5
  set U : ℚ := ((pos : ℚ) + 1) ^ (e + 1)
  set V : ℚ := ((pos : ℚ) - 1) ^ e * ((pos : ℚ) - 3)
  have hV : 0 < V := by
    have h1 : (0 : ℚ) < (pos : ℚ) - 1 := by linarith
    have h3 : (0 : ℚ) < (pos : ℚ) - 3 := by linarith
    exact mul_pos (pow_pos h1 _) h3
  have hUV : (((pos : ℚ) + 1) / ((pos : ℚ) - 1)) ^ e * (((pos : ℚ) + 1) / ((pos : ℚ) - 3)) = U / V := by
    simp only [U, V]; rw [div_pow, div_mul_div_comm, pow_succ]
  rw [hUV, div_le_div_iff₀ (by exact_mod_cast hB'pos) hV] at htail
  have h1 : (q8 : ℚ) * B * B' ≤ q9 * A * A' := by
    have h1n : q8 * B * B' ≤ q9 * A * A' := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact hwl
    exact_mod_cast h1n
  have h3 : (A : ℚ) * U * q9 < q8 * B * V := by
    have := hlk
    simp only [U, V]; rw [← hp1, ← hp3]; exact_mod_cast hlk
  have e1 := mul_le_mul_of_nonneg_right h1 hV.le
  have e2 := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℚ) ≤ q9 * A)
  have e3 := mul_lt_mul_of_pos_right h3 (by exact_mod_cast hB'pos : (0 : ℚ) < B')
  nlinarith [e1, e2, e3]

theorem q74 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : q22 s = true) : False := by
  have hup : 243 * s.wd ≤ 122 * s.wn := by simpa [q22] using h
  rw [hi.wn, hi.wd] at hup
  have hwh := hc.whigh
  rw [q72 hi.sub (fun p => p + 1), q72 hi.sub (fun p => p)] at hwh
  have hle : ∏ p ∈ P \ X, p ≤ ∏ p ∈ P \ X, (p + 1) := Finset.prod_le_prod' (fun p _ => by omega)
  nlinarith [Nat.mul_le_mul_right (∏ p ∈ P \ X, p) hup,
    Nat.mul_le_mul_left (122 * ∏ x ∈ X, (x + 1)) hle]

theorem q75 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (h : q23 s = true) : False := by
  have hr : s.resv = true ∧ 5 ≤ s.used := by simpa [q23] using h
  have hu := hi.used
  apply hi.led
  have : 5 - s.used + 1 = 1 := by omega
  rw [this, pow_one]
  exact (q67 hc).trans (q66 hc.qP (hi.res hr.1))

end kills

/- Part F: one q29 of the search preserves the invariant; soundness of the search. -/

section search
variable {P : Finset ℕ} {q : ℕ}

theorem q76 {X : Finset ℕ} {N : ℕ} {c : Cand} (hh : q57 X N c) :
    3 ^ c.j ∣ c.v + 1 ∧ ∀ o ∈ c.l, o ∣ c.v + 1 := by
  obtain ⟨_, _, _, _, _, i, _, heq, _⟩ := hh
  refine ⟨?_, fun o ho => ?_⟩
  · rw [heq]; exact ⟨2 ^ i * c.l.prod, by ring⟩
  · rw [heq]
    exact (List.dvd_prod ho).trans ⟨2 ^ i * 3 ^ c.j, by ring⟩

theorem q77 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} (hh : q57 X N c) (hvP : c.v ∈ P) (hvX : c.v ∉ X) : q20 s c = true := by
  obtain ⟨h3, hl⟩ := q76 hh
  have hj := hi.pow3_le hvP hvX h3
  unfold q20 q19
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  refine ⟨fun o ho => hi.opn o (hh.2.2.2.2.1 o ho) c.v hvP hvX (hl o ho), hj, ?_⟩
  by_cases hr : s.resv = true
  · by_cases hk : c.j = 5 - s.used
    · right
      by_cases hq : c.v = q
      · exact q68 hc (fun x hx => hi.sub hx) hh hq
      · exfalso
        apply hi.led
        have hqX := hi.res hr
        have hsub : ({c.v, q} : Finset ℕ) ⊆ P \ X := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact Finset.mem_sdiff.mpr ⟨hvP, hvX⟩
          · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_sdiff.mpr ⟨hc.qP, hqX⟩
        have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
        rw [Finset.prod_pair hq] at hpair
        rw [← hk, pow_succ]
        exact (mul_dvd_mul h3 (q67 hc)).trans hpair
    · left; simp [hr, hk]
  · left; simp [hr]

theorem q78 (hc : Ctx P q) {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} {L' : List Cand} (hh : q57 X N c) (hvP : c.v ∈ P) (hposv : pos ≤ c.v)
    (hval : q20 s c = true) (hcov : q62 P X N pos (c :: L'))
    (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX P q N (c.v + 1) (q21 s c) (insert c.v X) ∧ q62 P (insert c.v X) N (c.v + 1) L' := by
  obtain ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩ := hh
  have hvX : c.v ∉ X := hi.notMem hposv hv31 hv61
  obtain ⟨h3, hl⟩ := q76 ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩
  have hval' := hval
  unfold q20 q19 at hval'
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hval'
  have hjk : c.j ≤ 5 - s.used := hval'.2.1
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.hN, by omega, by omega⟩, ?_⟩
  · exact Finset.insert_subset hvP hi.sub
  · exact Finset.mem_insert_of_mem hi.h31
  · exact Finset.mem_insert_of_mem hi.h61
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact Finset.mem_insert_of_mem hpX
    by_cases hpp : p < pos
    · exact Finset.mem_insert_of_mem (hi.below p hp hpp)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [← hc'v]; exact Finset.mem_insert_self _ _
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      rw [this]; exact Finset.mem_insert_self _ _
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · left; omega
    · rcases hi.small x hx with h | h | h
      · left; omega
      · right; left; exact h
      · right; right; exact h
  · simp only [q21]; rw [Finset.prod_insert hvX, hi.wn]; ring
  · simp only [q21]; rw [Finset.prod_insert hvX, hi.wd]; ring
  · intro o ho p hp hpX ho1
    simp only [q21]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton]
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    have hpv : p ≠ c.v := fun h => hpX (h ▸ Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp ho with rfl | hoX
    · right; rfl
    · left
      refine ⟨hi.opn o hoX p hp hpX' ho1, ?_⟩
      have hol : o ∉ c.l := by
        intro hol
        obtain ⟨hop, ho2, ho3⟩ := hi.prime hc hoX
        exact hpv (hc.uniq o hop ho2 ho3 p hp c.v hvP ho1 (hl o hol))
      simpa using hol
  · intro o ho
    simp only [q21, List.mem_append, List.mem_filter, List.mem_singleton] at ho
    rcases ho with ⟨ho, _⟩ | ho
    · exact Finset.mem_insert_of_mem (hi.opX o ho)
    · rw [ho]; exact Finset.mem_insert_self _ _
  · simp only [q21]; have := hi.used; omega
  · simp only [q21]
    intro hdiv
    apply hi.led
    have hsd : P \ insert c.v X = (P \ X).erase c.v := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
    rw [hsd] at hdiv
    have hmem : c.v ∈ P \ X := Finset.mem_sdiff.mpr ⟨hvP, hvX⟩
    rw [← Finset.mul_prod_erase _ (fun x => x + 1) hmem]
    have : 5 - s.used + 1 = c.j + (5 - (s.used + c.j) + 1) := by omega
    rw [this, pow_add]
    exact mul_dvd_mul h3 hdiv
  · simp only [q21, Bool.and_eq_true, Bool.not_eq_true']
    rintro ⟨hr, hn⟩ hqX
    rcases Finset.mem_insert.mp hqX with hq | hq
    · have := q68 hc (fun x hx => hi.sub hx) ⟨hNv, hv2N, hv31, hv61, hlX, i, hi1, heq, hrl⟩ hq.symm
      simp [this.1, this.2] at hn
    · exact hi.res hr hq
  · intro p hp hpX hvp hp2N
    have hpX' : p ∉ X := fun h => hpX (Finset.mem_insert_of_mem h)
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX' (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem q79 {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    {c : Cand} {L' : List Cand} (hh : q57 X N c) (hposv : pos ≤ c.v) (hvP : c.v ∉ P)
    (hcov : q62 P X N pos (c :: L')) (hsort : (c :: L').Pairwise (fun a b => a.v ≤ b.v)) :
    InvX P q N (c.v + 1) s X ∧ q62 P X N (c.v + 1) L' := by
  have hsort' := List.pairwise_cons.mp hsort
  refine ⟨⟨hi.sub, hi.h31, hi.h61, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led, hi.res,
    hi.hN, by have := hi.hpos; omega, by have := hh.2.1; omega⟩, ?_⟩
  · intro p hp hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hp hpp
    exfalso
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) (by have := hh.2.1; omega)
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hvP (hc'v ▸ hp)
    · have := hsort'.1 c' hc'
      have : p = c.v := by omega
      exact hvP (this ▸ hp)
  · intro x hx
    rcases hi.small x hx with h | h | h
    · left; omega
    · right; left; exact h
    · right; right; exact h
  · intro p hp hpX hvp hp2N
    obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX (by omega) hp2N
    rcases List.mem_cons.mp hc' with rfl | hc'
    · omega
    · exact ⟨c', hc', hc'v⟩

theorem q80 {N pos : ℕ} {s : St} {X : Finset ℕ} (hi : InvX P q N pos s X)
    (hcov : q62 P X N pos []) : InvX P q (2 * N - 1) (2 * N - 1) s X := by
  have h5 := hi.hN
  have hp := hi.hpos
  have hpN := hi.hposN
  refine ⟨hi.sub, hi.h31, hi.h61, ?_, ?_, hi.wn, hi.wd, hi.opn, hi.opX, hi.used, hi.led, hi.res,
    by omega, le_refl _, by omega⟩
  · intro p hpP hpv
    by_cases hpX : p ∈ X
    · exact hpX
    by_cases hpp : p < pos
    · exact hi.below p hpP hpp
    obtain ⟨c', hc', _⟩ := hcov p hpP hpX (by omega) (by omega)
    simp at hc'
  · intro x hx
    rcases hi.small x hx with h | h | h
    · left; omega
    · right; left; exact h
    · right; right; exact h

theorem q81 (t : Tr) (f N pos : ℕ) (s : St) (L : List Cand) (cs : List Cut) :
    q30 t (f + 1) N pos s L cs = q29 t (q30 t f) N pos s L cs := rfl

section stepEq
variable (t : Tr) (ih : ℕ → ℕ → St → List Cand → List Cut → Option (List Cut)) (N pos : ℕ) (s : St)

theorem q82 (L : List Cand) (cs : List Cut) (h : q18 s pos = true) :
    q29 t ih N pos s L cs = some cs := by simp [q29, h]

theorem q83 (h : ¬ q18 s pos = true) :
    q29 t ih N pos s [] [] = ih (2 * N - 1) (2 * N - 1) s (q17 t (2 * N - 1) s) [] := by
  simp [q29, h]

theorem q84 (c : Cut) (cs' : List Cut) (h : ¬ q18 s pos = true) (r : List Cut)
    (hr : q29 t ih N pos s [] (c :: cs') = some r) :
    (2 * N - 1 = c.N ∧ s = q27 c.xs ∧ r = cs') ∨
      ih (2 * N - 1) (2 * N - 1) s (q17 t (2 * N - 1) s) (c :: cs') = some r := by
  unfold q29 at hr
  rw [if_neg h] at hr
  dsimp only at hr
  by_cases h1 : (2 * N - 1 == c.N && s.xs == c.xs) = true
  · rw [if_pos h1] at hr
    by_cases h2 : (s == q27 c.xs) = true
    · rw [if_pos h2] at hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
      simp only [Option.some.injEq] at hr
      exact Or.inl ⟨h1.1, h2, hr.symm⟩
    · rw [if_neg h2] at hr; simp at hr
  · rw [if_neg h1] at hr; exact Or.inr hr

theorem q85 (c : Cand) (L' : List Cand) (cs : List Cut) (h : ¬ q18 s pos = true)
    (hlt : c.v < pos) : q29 t ih N pos s (c :: L') cs = ih N pos s L' cs := by
  simp [q29, h, hlt]

theorem q86 (c : Cand) (L' : List Cand) (cs : List Cut) (h : ¬ q18 s pos = true)
    (hlt : ¬ c.v < pos) (r : List Cut) (hr : q29 t ih N pos s (c :: L') cs = some r) :
    ∃ cs1, q28 ih N s c L' cs = some cs1 ∧ ih N (c.v + 1) s L' cs1 = some r := by
  simp only [q29, h, hlt, if_false] at hr
  cases h1 : q28 ih N s c L' cs with
  | none => rw [h1] at hr; simp at hr
  | some cs1 => rw [h1] at hr; exact ⟨cs1, rfl, hr⟩

theorem q87 (c : Cand) (L' : List Cand) (cs cs1 : List Cut) (h : q28 ih N s c L' cs = some cs1) :
    (q20 s c = true ∧ (q22 (q21 s c) = true ∨ q23 (q21 s c) = true) ∧ cs1 = cs) ∨
    (q20 s c = true ∧ ih N (c.v + 1) (q21 s c) L' cs = some cs1) ∨
    (q20 s c = false ∧ cs1 = cs) := by
  unfold q28 at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h
    rw [Bool.or_eq_true] at h2
    exact Or.inl ⟨h1, h2, h.symm⟩
  · exact Or.inr (Or.inl ⟨h1, h⟩)
  · simp only [Option.some.injEq] at h
    exact Or.inr (Or.inr ⟨by simpa using h1, h.symm⟩)

end stepEq

theorem q88 (t : Tr) : ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (cs r : List Cut),
    q30 t fuel N pos s L cs = some r → ∀ c ∈ r, c ∈ cs := by
  intro fuel
  induction fuel with
  | zero => intro N pos s L cs r h; exact absurd h (by simp [q30])
  | succ f ih =>
    intro N pos s L cs r h
    rw [q81] at h
    by_cases hlow : q18 s pos = true
    · rw [q82 t _ N pos s L cs hlow] at h
      simp only [Option.some.injEq] at h
      intro c hc; exact h ▸ hc
    cases L with
    | nil =>
      cases cs with
      | nil => rw [q83 t _ N pos s hlow] at h; exact ih _ _ _ _ _ _ h
      | cons q395 cs' =>
        rcases q84 t _ N pos s q395 cs' hlow r h with ⟨_, _, hr⟩ | h
        · intro c hc; exact List.mem_cons_of_mem _ (hr ▸ hc)
        · exact ih _ _ _ _ _ _ h
    | cons q395 L' =>
      by_cases hlt : q395.v < pos
      · rw [q85 t _ N pos s q395 L' cs hlow hlt] at h; exact ih _ _ _ _ _ _ h
      obtain ⟨cs1, h1, h2⟩ := q86 t _ N pos s q395 L' cs hlow hlt r h
      intro c hc
      have hc1 := ih _ _ _ _ _ _ h2 c hc
      rcases q87 (q30 t f) N s q395 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
      · exact hc1
      · exact ih _ _ _ _ _ _ h3 c hc1
      · exact hc1

theorem q89 (t : Tr) (ht : Tr.ok t = true) (hc : Ctx P q) :
    ∀ (fuel N pos : ℕ) (s : St) (L : List Cand) (cs r : List Cut) (X : Finset ℕ),
    q30 t fuel N pos s L cs = some r → (∀ c ∈ cs, q63 c) → InvX P q N pos s X →
    q62 P X N pos L → L.Pairwise (fun a b => a.v ≤ b.v) → (∀ c ∈ L, q57 X N c) → False := by
  intro fuel
  induction fuel with
  | zero => intro N pos s L cs r X h; exact absurd h (by simp [q30])
  | succ f ih =>
    intro N pos s L cs r X h hcs hi hcov hsort hhon
    rw [q81] at h
    by_cases hlow : q18 s pos = true
    · exact q73 hc hi hlow
    cases L with
    | nil =>
      have hi' := q80 hi hcov
      have hgc := q69 t ht hc hi'
      have hgs := q61 t (2 * N - 1) s
      have hgh := q60 t X (2 * N - 1) s hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos)
      cases cs with
      | nil =>
        rw [q83 t _ N pos s hlow] at h
        exact ih _ _ _ _ _ _ X h hcs hi' hgc hgs hgh
      | cons q395 cs' =>
        rcases q84 t _ N pos s q395 cs' hlow r h with ⟨hN, hs, _⟩ | h
        · apply hcs q395 List.mem_cons_self P q hc X
          rw [← hN, ← hs]
          exact hi'
        · exact ih _ _ _ _ _ _ X h hcs hi' hgc hgs hgh
    | cons q395 L' =>
      have hsort' := List.pairwise_cons.mp hsort
      have hhon' : ∀ c ∈ L', q57 X N c := fun c hc => hhon c (List.mem_cons_of_mem _ hc)
      have hh := hhon q395 List.mem_cons_self
      by_cases hlt : q395.v < pos
      · rw [q85 t _ N pos s q395 L' cs hlow hlt] at h
        refine ih _ _ _ _ _ _ X h hcs hi ?_ hsort'.2 hhon'
        intro p hp hpX hpp hp2N
        obtain ⟨c', hc', hc'v⟩ := hcov p hp hpX hpp hp2N
        rcases List.mem_cons.mp hc' with rfl | hc'
        · omega
        · exact ⟨c', hc', hc'v⟩
      have hposv : pos ≤ q395.v := by omega
      have hvX : q395.v ∉ X := hi.notMem hposv hh.2.2.1 hh.2.2.2.1
      obtain ⟨cs1, h1, h2⟩ := q86 t _ N pos s q395 L' cs hlow hlt r h
      by_cases hvP : q395.v ∈ P
      · have hval := q77 hc hi hh hvP hvX
        obtain ⟨hi2, hcov2⟩ := q78 hc hi hh hvP hposv hval hcov hsort
        rcases q87 (q30 t f) N s q395 L' cs cs1 h1 with ⟨_, hk, _⟩ | ⟨_, h3⟩ | ⟨hv, _⟩
        · rcases hk with hu | hr
          · exact q74 hc hi2 hu
          · exact q75 hc hi2 hr
        · exact ih _ _ _ _ _ _ _ h3 hcs hi2 hcov2 hsort'.2
            (fun c hc => q58 (Finset.subset_insert _ _) (hhon' c hc))
        · rw [hval] at hv; exact absurd hv (by simp)
      · have hcs1 : ∀ c ∈ cs1, q63 c := by
          intro c hc'
          rcases q87 (q30 t f) N s q395 L' cs cs1 h1 with ⟨_, _, rfl⟩ | ⟨_, h3⟩ | ⟨_, rfl⟩
          · exact hcs c hc'
          · exact hcs c (q88 t _ _ _ _ _ _ _ h3 c hc')
          · exact hcs c hc'
        obtain ⟨hi2, hcov2⟩ := q79 hi hh hposv hvP hcov hsort
        exact ih _ _ _ _ _ _ X h2 hcs1 hi2 hcov2 hsort'.2 hhon'

theorem q90 (t : Tr) (fuel : ℕ) (c : Cut) (cs : List Cut) (h : q31 t fuel c cs = true) :
    q30 t fuel c.N c.N (q27 c.xs) (q17 t c.N (q27 c.xs)) cs = some [] := by
  unfold q31 at h
  dsimp only at h
  split at h
  · assumption
  · simp at h

theorem q91 (t : Tr) (ht : Tr.ok t = true) (fuel : ℕ) (c : Cut) (cs : List Cut)
    (h : q31 t fuel c cs = true) (hcs : ∀ c' ∈ cs, q63 c') : q63 c := by
  intro P q hc X hi
  exact q89 t ht hc fuel _ _ _ _ cs _ X (q90 t fuel c cs h) hcs hi (q69 t ht hc hi)
    (q61 _ _ _) (q60 t X _ _ hi.opX (fun o ho => (hi.prime hc (hi.opX o ho)).1.pos))

end search

/- Part G: from the hypotheses of H3 to the balance equation and the facts of `Ctx`. -/

theorem q92 {m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hm : 2 ^ 33 ∣ m) (hd : q ∣ 2 ^ m + 1) :
    q % q7 = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hz : (((2 ^ (2 ^ 33 * k) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 33) k, pow_mul] at hz
  have := Fact.mk hq
  let x := (2 : ZMod q) ^ k
  have hx : x ^ (2 ^ 33 : ℕ) = -1 := by
    change ((2 : ZMod q) ^ k) ^ (2 ^ 33 : ℕ) = -1
    linear_combination hz
  have hn : x ^ (2 ^ 33 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x ^ (2 ^ (33 + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at hdvd
  have h1 := hq.one_lt
  unfold q7
  have : (2 : ℕ) ^ (33 + 1) = 17179869184 := by norm_num
  rw [this] at hdvd
  omega

/-- The reduction: the hypotheses of H3 with `padicValNat 2 n ≠ 0` give the context of the search. -/
theorem q93 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 5)
    (hd : 2 ^ 33 ∣ padicValNat 2 n) (ha : padicValNat 2 n ≠ 0)
    (hneed : ∀ z ∈ q0, z.Prime ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ∣ n)
    (hban : ∀ z ∈ q1, ¬ z ∣ n) : ∃ P q, Ctx P q := by
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  set m := padicValNat 2 n with hmdef
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hPdef
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 5 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hdv
    have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hdv)
    simp [this]
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, _, _, S6, S7, S8⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK balance
  have hne3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp h3
    have := (Finset.mem_filter.mp hp).2
    exact this (by simp [h3])
  have m61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have m31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 61 m61 (by norm_num)
  -- the root q
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 2 ^ 33) hd
    obtain ⟨k, hk⟩ := h2
    rw [hk, pow_mul]
    have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj => rw [pow_succ, Nat.mul_mod, hj]; norm_num
    have := h4 k
    omega
  obtain ⟨q, hq, hqd, hq3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 ha
    have := (Nat.dvd_add_right h2m).mp hqd
    omega
  have hqP : q ∈ P := S2 q hq hq2 (hnz (by omega)) hqd
  have hm64 : 64 ≤ m := by
    obtain ⟨k, hk⟩ := hd
    have : k ≠ 0 := by rintro rfl; simp at hk; exact ha hk
    rw [hk]; nlinarith [Nat.one_le_iff_ne_zero.mpr this]
  have needP : ∀ z ∈ q0, z ∈ P := by
    intro z hz
    obtain ⟨hprime, hn2, hn3, hdv⟩ := hneed z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,
      Nat.mem_primeFactors.mpr ⟨hprime, hdv, hn0⟩⟩, by simpa using hn3⟩
  have banP : ∀ z ∈ q1, z ∉ P := by
    intro z hz hp
    exact hban z hz (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2)
  refine ⟨P, q, ⟨fun p hp => (hP p hp).1, fun p hp => (hP p hp).2, hne3,
    fun p hp c hc hc2 hc3 hdv => S1 c hc hc2 (hnz hc3) p hp hdv,
    fun c hc hc2 hc3 p hp p' hp' h1 h2 => S3 c hc hc2 (hnz hc3) p hp p' hp' h1 h2,
    fun c hc hc2 hc3 p hp => S6 c hc hc2 (hnz hc3) p hp,
    m31, m61,
    fun p hp => S8 61 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) p hp,
    ?_, hqP, hq3, q92 hq hq2 hd hqd, ?_, ?_, needP, banP⟩⟩
  · -- the 3-ledger
    intro hdiv
    have h1 : 3 ^ 6 ∣ 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by
      rw [← balance]; exact Dvd.dvd.mul_left hdiv _
    have h2 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
      have e : 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p = 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
      rw [e, show (3 : ℕ) ^ 6 = 3 ^ 5 * 3 by norm_num] at h1
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h3)
      omega
    · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h3
      exact hne3 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p).symm
  · -- lower weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 244 * A1 = 2 * Q * 243 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have h64 : 2 ^ 64 ≤ Q := hQ ▸ Nat.pow_le_pow_right (by norm_num) hm64
    have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    rw [e64] at h64
    have core : q8 * (Q + 1) * 244 ≤ q9 * (2 * Q) * 243 := by
      show 4482558809911421042688 * (Q + 1) * 244 ≤ 2250502776992565297274 * (2 * Q) * 243
      linarith
    have key : (q8 * A) * ((Q + 1) * 244) ≤ (q9 * A1) * ((Q + 1) * 244) := by
      have e1 : (q9 * A1) * ((Q + 1) * 244) = q9 * (2 * Q * 243 * A) := by rw [← hbal]; ring
      rw [e1]
      calc (q8 * A) * ((Q + 1) * 244) = (q8 * (Q + 1) * 244) * A := by ring
        _ ≤ (q9 * (2 * Q) * 243) * A := Nat.mul_le_mul_right _ core
        _ = q9 * (2 * Q * 243 * A) := by ring
    exact Nat.le_of_mul_le_mul_right key (by positivity)
  · -- upper weight
    set A := ∏ p ∈ P, p
    set A1 := ∏ p ∈ P, (p + 1)
    set Q := 2 ^ m with hQ
    have hA : 0 < A := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
    have hbal : (Q + 1) * 244 * A1 = 2 * Q * 243 * A := by
      have hb := balance
      have e : 2 ^ (m + 1) = 2 * Q := by rw [hQ, pow_succ, Nat.mul_comm]
      rw [e] at hb
      norm_num at hb
      linarith
    have key : (122 * A1) * ((Q + 1) * 244) < (243 * A) * ((Q + 1) * 244) := by
      have e1 : (122 * A1) * ((Q + 1) * 244) = 122 * (2 * Q * 243 * A) := by rw [← hbal]; ring
      rw [e1]
      have : 122 * (2 * Q) < (Q + 1) * 244 := by omega
      calc 122 * (2 * Q * 243 * A) = (122 * (2 * Q)) * (243 * A) := by ring
        _ < ((Q + 1) * 244) * (243 * A) := Nat.mul_lt_mul_of_pos_right this (by positivity)
        _ = (243 * A) * ((Q + 1) * 244) := by ring
    exact Nat.lt_of_mul_lt_mul_right key

/-- The initial state is in the invariant. -/
theorem q94 {P : Finset ℕ} {q : ℕ} (hc : Ctx P q) : InvX P q 5 5 (q27 []) {31, 61} := by
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _, le_refl _, by norm_num⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc.m31
    · rw [Finset.mem_singleton.mp hx]; exact hc.m61
  · intro p hp hp5
    exact absurd (hc.ge5 hp) (by omega)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · right; left; rfl
    · right; right; exact Finset.mem_singleton.mp hx
  · decide
  · decide
  · intro c hcX p hp hpX hdv
    exfalso
    rcases Finset.mem_insert.mp hcX with rfl | hcX
    · have := hc.uniq 31 (by norm_num) (by norm_num) (by norm_num) p hp 61 hc.m61 hdv (by norm_num)
      exact hpX (by rw [this]; simp)
    · rw [Finset.mem_singleton.mp hcX] at hdv
      exact hc.no61 p hp hdv
  · intro o ho; simp [q27, q26] at ho
  · decide
  · intro hdiv
    apply hc.ledger
    have : ∏ p ∈ P \ {31, 61}, (p + 1) ∣ ∏ p ∈ P, (p + 1) :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
    exact hdiv.trans this
  · intro _ hq
    have hqm := hc.qm
    unfold q7 at hqm
    rcases Finset.mem_insert.mp hq with rfl | hq
    · omega
    · rw [Finset.mem_singleton.mp hq] at hqm; omega

theorem q95 : ∀ c' ∈ ([] : List Cut), q63 c' := by simp

theorem q96 {c : Cut} {cs : List Cut} (h : q63 c) (hs : ∀ c' ∈ cs, q63 c') :
    ∀ c' ∈ c :: cs, q63 c' := by
  intro c' hc'
  rcases List.mem_cons.mp hc' with rfl | hc'
  · exact h
  · exact hs c' hc'

set_option maxRecDepth 100000 in
open Tr in
def q97 : Tr := (n (n (n (n (n (n (n (n (n (n (n e 9 3 e) 15 3 (n e 21 3 e)) 25 5 (n (n e 27 3 e) 33 3 e)) 35 5 (n (n (n e 39 3 e) 45 3 (n e 51 3 e)) 55 5 (n (n e 57 3 e) 63 3 e))) 65 5 (n (n (n (n e 69 3 e) 75 3 (n e 77 7 e)) 81 3 (n (n e 85 5 e) 87 3 e)) 91 7 (n (n (n e 93 3 e) 95 5 (n e 105 3 e)) 111 3 (n (n e 115 5 e) 117 3 e)))) 119 7 (n (n (n (n (n e 125 5 e) 129 3 (n e 133 7 e)) 135 3 (n (n e 141 3 e) 143 11 e)) 145 5 (n (n (n e 147 3 e) 153 3 (n e 155 5 e)) 159 3 (n (n e 165 3 e) 169 13 e))) 171 3 (n (n (n (n e 175 5 e) 183 3 (n e 187 11 e)) 201 3 (n (n e 203 7 e) 205 5 e)) 207 3 (n (n (n e 215 5 e) 217 7 e) 219 3 (n (n e 221 13 e) 225 3 e))))) 231 3 (n (n (n (n (n (n e 235 5 e) 237 3 (n e 245 5 e)) 253 11 (n (n e 255 3 e) 259 7 e)) 261 3 (n (n (n e 267 3 e) 273 3 (n e 275 5 e)) 285 3 (n (n e 287 7 e) 291 3 e))) 295 5 (n (n (n (n e 301 7 e) 303 3 (n e 315 3 e)) 319 11 (n (n e 321 3 e) 325 5 e)) 327 3 (n (n (n e 335 5 e) 339 3 (n e 341 11 e)) 343 7 (n (n e 351 3 e) 375 3 e)))) 381 3 (n (n (n (n (n e 393 3 e) 395 5 (n e 407 11 e)) 411 3 (n (n e 413 7 e) 415 5 e)) 417 3 (n (n (n e 425 5 e) 429 3 (n e 435 3 e)) 437 19 (n (n e 441 3 e) 445 5 e))) 447 3 (n (n (n (n e 451 11 e) 453 3 (n e 455 5 e)) 459 3 (n (n e 465 3 e) 469 7 e)) 471 3 (n (n (n e 473 11 e) 475 5 e) 493 17 (n (n e 497 7 e) 505 5 e)))))) 507 3 (n (n (n (n (n (n (n e 511 7 e) 513 3 (n e 515 5 e)) 525 3 (n (n e 527 17 e) 535 5 e)) 543 3 (n (n (n e 551 19 e) 561 3 (n e 565 5 e)) 567 3 (n (n e 575 5 e) 583 11 e))) 591 3 (n (n (n (n e 597 3 e) 603 3 (n e 621 3 e)) 623 7 (n (n e 625 5 e) 627 3 e)) 645 3 (n (n (n e 651 3 e) 665 5 (n e 687 3 e)) 703 19 (n (n e 735 3 e) 745 5 e)))) 747 3 (n (n (n (n (n e 763 7 e) 765 3 (n e 767 13 e)) 785 5 (n (n e 791 7 e) 803 11 e)) 813 3 (n (n (n e 815 5 e) 831 3 (n e 835 5 e)) 845 5 (n (n e 851 23 e) 873 3 e))) 875 5 (n (n (n (n e 885 3 e) 891 3 (n e 903 3 e)) 905 5 (n (n e 935 5 e) 961 31 e)) 987 3 (n (n (n e 1011 3 e) 1015 5 e) 1023 3 (n (n e 1027 13 e) 1045 5 e))))) 1047 3 (n (n (n (n (n (n e 1055 5 e) 1071 3 (n e 1081 23 e)) 1083 3 (n (n e 1095 3 e) 1121 19 e)) 1125 3 (n (n (n e 1127 7 e) 1131 3 (n e 1135 5 e)) 1141 7 (n (n e 1143 3 e) 1145 5 e))) 1167 3 (n (n (n (n e 1183 7 e) 1195 5 (n e 1207 17 e)) 1215 3 (n (n e 1221 3 e) 1233 3 e)) 1235 5 (n (n (n e 1243 11 e) 1247 29 e) 1257 3 (n (n e 1313 13 e) 1325 5 e)))) 1331 11 (n (n (n (n (n e 1355 5 e) 1375 5 (n e 1407 3 e)) 1461 3 (n (n e 1465 5 e) 1467 3 e)) 1473 3 (n (n (n e 1491 3 e) 1495 5 (n e 1501 19 e)) 1503 3 (n (n e 1517 37 e) 1521 3 e))) 1527 3 (n (n (n (n e 1535 5 e) 1541 23 (n e 1547 7 e)) 1577 19 (n (n e 1605 3 e) 1625 5 e)) 1631 7 (n (n (n e 1633 23 e) 1643 31 e) 1645 5 (n (n e 1647 3 e) 1655 5 e))))))) 1685 5 (n (n (n (n (n (n (n (n e 1691 19 e) 1701 3 (n e 1703 13 e)) 1715 5 (n (n e 1751 17 e) 1765 5 e)) 1767 3 (n (n (n e 1771 7 e) 1773 3 (n e 1775 5 e)) 1785 3 (n (n e 1793 11 e) 1807 13 e))) 1853 17 (n (n (n (n e 1865 5 e) 1897 7 (n e 1923 3 e)) 1937 13 (n (n e 1975 5 e) 1977 3 e)) 2023 7 (n (n (n e 2031 3 e) 2047 23 (n e 2055 3 e)) 2061 3 (n (n e 2065 5 e) 2067 3 e)))) 2091 3 (n (n (n (n (n e 2095 5 e) 2101 11 (n e 2103 3 e)) 2163 3 (n (n e 2167 11 e) 2173 41 e)) 2175 3 (n (n (n e 2185 5 e) 2187 3 (n e 2191 7 e)) 2201 31 (n (n e 2205 3 e) 2233 7 e))) 2235 3 (n (n (n (n e 2245 5 e) 2247 3 (n e 2255 5 e)) 2265 3 (n (n e 2283 3 e) 2285 5 e)) 2291 29 (n (n (n e 2303 7 e) 2335 5 e) 2367 3 (n (n e 2391 3 e) 2415 3 e))))) 2425 5 (n (n (n (n (n (n e 2427 3 e) 2431 11 (n e 2443 7 e)) 2471 7 (n (n e 2481 3 e) 2487 3 e)) 2495 5 (n (n (n e 2515 5 e) 2545 5 (n e 2627 37 e)) 2651 11 (n (n e 2751 3 e) 2793 3 e))) 2815 5 (n (n (n (n e 2885 5 e) 2923 37 (n e 2931 3 e)) 2935 5 (n (n e 2941 17 e) 2943 3 e)) 2947 7 (n (n (n e 2983 19 e) 2991 3 (n e 3003 3 e)) 3007 31 (n (n e 3013 23 e) 3035 5 e)))) 3043 17 (n (n (n (n (n e 3045 3 e) 3047 11 (n e 3055 5 e)) 3063 3 (n (n e 3071 37 e) 3095 5 e)) 3101 7 (n (n (n e 3143 7 e) 3155 5 (n e 3211 13 e)) 3215 5 (n (n e 3245 5 e) 3255 3 e))) 3263 13 (n (n (n (n e 3267 3 e) 3281 17 (n e 3287 19 e)) 3291 3 (n (n e 3295 5 e) 3311 7 e)) 3325 5 (n (n (n e 3327 3 e) 3353 7 e) 3357 3 (n (n e 3377 11 e) 3383 17 e)))))) 3403 41 (n (n (n (n (n (n (n e 3425 5 e) 3431 47 (n e 3477 3 e)) 3481 59 (n (n e 3483 3 e) 3493 7 e)) 3495 3 (n (n (n e 3501 3 e) 3503 31 (n e 3531 3 e)) 3535 5 (n (n e 3543 3 e) 3551 53 e))) 3561 3 (n (n (n (n e 3587 17 e) 3641 11 (n e 3647 7 e)) 3665 5 (n (n e 3707 11 e) 3731 7 e)) 3743 19 (n (n (n e 3773 7 e) 3795 3 (n e 3913 7 e)) 3925 5 (n (n e 3955 5 e) 4041 3 e)))) 4047 3 (n (n (n (n (n e 4063 17 e) 4095 3 (n e 18036973 4241 e)) 20888191 4283 (n (n e 25257983 4877 e) 27210751 4259 e)) 29884187 4271 (n (n (n e 31096831 5087 e) 31334873 4973 (n e 33562883 4567 e)) 33812447 5261 (n (n e 36231751 5927 e) 37404671 5897 e))) 37465633 5693 (n (n (n (n e 40814567 6089 e) 40829483 5003 (n e 43542347 4241 e)) 46360333 4297 (n (n e 48234127 6451 e) 48578297 5333 e)) 50323423 4099 (n (n (n e 50331647 6563 e) 53996297 4159 e) 53998367 4507 (n (n e 54121943 5669 e) 54421903 5879 e))))) 55157671 4993 (n (n (n (n (n (n e 58185311 7001 e) 58185727 5233 (n e 58188863 4289 e)) 59301887 7481 (n (n e 59306483 4219 e) 60271151 5851 e)) 61181327 4703 (n (n (n e 67104761 5939 e) 67125767 5399 (n e 67624637 7703 e)) 67624891 6199 (n (n e 70243763 8263 e) 71591231 5527 e))) 74257153 4217 (n (n (n (n e 74375263 8263 e) 75205631 4421 (n e 75482111 4289 e)) 76545463 4987 (n (n e 77135711 6599 e) 77416447 5381 e)) 77575543 6131 (n (n (n e 77621503 4253 e) 77689393 6451 e) 78176243 8263 (n (n e 79069183 4999 e) 81778847 7723 e)))) 83315711 8599 (n (n (n (n (n e 87130271 9161 e) 87282851 8447 (n e 87293951 5107 e)) 89456701 7951 (n (n e 93658351 9043 e) 97499071 8629 e)) 100650463 4451 (n (n (n e 100650911 5821 e) 100651007 6761 (n e 101185151 5783 e)) 101436827 9011 (n (n e 104555543 9293 e) 106249063 8237 e))) 108838843 4673 (n (n (n (n e 108846587 7829 e) 108847103 8689 (n e 109735201 6829 e)) 112396901 6269 (n (n e 117090041 7717 e) 117686927 4357 e)) 120233657 5653 (n (n (n e 121257887 9173 e) 122222263 6653 e) 123903223 6827 (n (n e 124861951 4723 e) 125352911 5431 e)))))))) 125837983 6829 (n (n (n (n (n (n (n (n (n e 134176513 4973 e) 134743423 6521 (n e 135238783 6133 e)) 135265271 6101 (n (n e 138394343 9059 e) 140488463 5107 e)) 141602267 8237 (n (n (n e 144295807 11171 e) 144326647 9403 (n e 144703211 11897 e)) 145092097 6229 (n (n e 145417043 11399 e) 145423247 10711 e))) 147410687 11887 (n (n (n (n e 147628031 4993 e) 149814527 10799 (n e 150208511 4817 e)) 150417023 7681 (n (n e 150583343 11311 e) 150966911 8641 e)) 155155001 4231 (n (n (n e 155163263 4423 e) 156760441 10061 (n e 159382297 9967 e)) 161985191 9199 (n (n e 163240991 5281 e) 163547897 7253 e)))) 163547903 8737 (n (n (n (n (n e 163850303 11987 e) 166858687 5087 (n e 167313407 4463 e)) 173205467 7219 (n (n e 184786061 11071 e) 185825183 13553 e)) 185836051 12433 (n (n (n e 192795143 4657 e) 194409983 10499 (n e 200572927 11813 e)) 200667127 12823 (n (n e 205626857 9181 e) 212388863 5653 e))) 212726783 8297 (n (n (n (n e 214318087 13963 e) 215366167 7817 (n e 216440831 5273 e)) 216489983 4649 (n (n e 217694207 6763 e) 218077183 14639 e)) 219610751 13537 (n (n (n e 222755783 14629 e) 229638137 4643 e) 230729503 4253 (n (n e 232767487 10223 e) 234595391 11909 e))))) 240534001 14411 (n (n (n (n (n (n e 252522481 6247 e) 254081171 9043 (n e 256505063 5441 e)) 267479591 7951 (n (n e 268370303 10159 e) 268418687 4993 e)) 268534633 10133 (n (n (n e 268535831 14173 e) 270498551 14929 (n e 274169143 7349 e)) 280352207 9371 (n (n e 286333183 14683 e) 288591871 4783 e))) 295220021 5351 (n (n (n (n e 299383283 7817 e) 299714647 8923 (n e 301203443 17047 e)) 301940543 11987 (n (n e 306146377 14447 e) 307246273 10009 e)) 307953661 10771 (n (n (n e 310310003 8233 e) 312692711 13171 (n e 320553511 6133 e)) 321446143 13267 (n (n e 321454271 15497 e) 321466367 10391 e)))) 323521837 15919 (n (n (n (n (n e 324005887 16787 e) 326479511 4271 (n e 328385423 6709 e)) 345490511 4909 (n (n e 346409471 7949 e) 346433831 6449 e)) 348237797 18127 (n (n (n e 349175807 6343 e) 366686591 5483 (n e 374587391 5623 e)) 374636543 15173 (n (n e 384731807 6947 e) 384803141 7949 e))) 387800143 8123 (n (n (n (n e 389996287 6277 e) 390662143 7841 (n e 391184383 8819 e)) 399434303 17597 (n (n e 405724607 11399 e) 405747311 18121 e)) 413796223 6151 (n (n (n e 416841727 9437 e) 417067921 7331 e) 424818011 9241 (n (n e 425459711 6211 e) 429547367 11863 e)))))) 431970431 20719 (n (n (n (n (n (n (n e 432828821 6863 e) 432868991 8929 (n e 432887801 6599 e)) 432975551 8783 (n (n e 435387647 5501 e) 438466183 16097 e)) 438940807 4951 (n (n (n e 451710463 4691 e) 455118847 7247 (n e 461918111 20107 e)) 465477631 4871 (n (n e 469005311 16001 e) 469116191 20431 e))) 469118543 4111 (n (n (n (n e 469134767 6143 e) 469143551 4889 (n e 474451871 5623 e)) 481036441 12007 (n (n e 484933583 6673 e) 485279471 8521 e)) 485978111 8009 (n (n (n e 502619267 4337 e) 503326391 19219 (n e 517111807 6961 e)) 534176681 11987 (n (n e 536740223 6011 e) 536803327 5197 e)))) 536837347 5279 (n (n (n (n (n e 536837351 12263 e) 539655847 7057 (n e 540867857 6317 e)) 541064527 8233 (n (n e 544120831 5903 e) 553647071 5783 e)) 566484991 15541 (n (n (n e 572729063 16561 e) 576450257 15581 (n e 577306591 7121 e)) 578742743 4691 (n (n e 585036167 23311 e) 598867967 11617 e))) 599256611 7129 (n (n (n (n e 599258111 8681 e) 599687167 14713 (n e 603902591 5563 e)) 603903737 6247 (n (n e 603975023 17839 e) 603979007 23087 e)) 614610943 4591 (n (n (n e 615809023 16699 e) 616929737 19697 e) 617040383 5659 (n (n e 624480223 23041 e) 624492541 14633 e))))) 625492991 14731 (n (n (n (n (n (n e 625524733 9679 e) 631504883 8093 (n e 641334271 16477 e)) 648011647 14891 (n (n e 648978377 4787 e) 653082431 7879 e)) 658345151 24623 (n (n (n e 674489471 7151 e) 674562047 12583 (n e 684834431 7537 e)) 685321751 17923 (n (n e 696532547 4813 e) 715653247 10333 e))) 716102143 5237 (n (n (n (n e 747605503 6691 e) 747605941 4679 (n e 749262847 10909 e)) 753490271 11161 (n (n e 769560823 11003 e) 769607791 4603 e)) 771227551 21841 (n (n (n e 777725183 12347 e) 802128247 6599 e) 805109891 22147 (n (n e 805175263 5059 e) 805206911 7681 e)))) 805306367 15683 (n (n (n (n (n e 822507431 28493 e) 822607871 17729 (n e 827592361 9851 e)) 841916407 27953 (n (n e 844253327 11351 e) 856530943 17957 e)) 857119441 12161 (n (n (n e 859094783 23879 e) 861464671 6571 (n e 863112143 13903 e)) 863783897 11057 (n (n e 864026623 6091 e) 868864141 8741 e))) 870670523 9467 (n (n (n (n e 870688681 26021 e) 891023207 21893 (n e 892551551 5849 e)) 896702843 7949 (n (n e 896763961 4651 e) 911327231 5431 e)) 918439133 5779 (n (n (n e 923686051 4423 e) 923856253 5309 e) 924197783 6101 (n (n e 928992971 29851 e) 929509751 6679 e))))))) 931135483 11471 (n (n (n (n (n (n (n (n e 956124671 28547 e) 958220701 24337 (n e 961662287 5717 e)) 969130697 31039 (n (n e 969130703 26759 e) 972017663 6359 e)) 991091743 4679 (n (n (n e 991120177 12539 e) 994992127 25013 (n e 1002715871 18211 e)) 1004594893 12671 (n (n e 1016326607 29921 e) 1069834223 8461 e))) 1073733631 8941 (n (n (n (n e 1074716407 7027 e) 1081932287 16433 (n e 1081996787 18371 e)) 1107161087 20611 (n (n e 1132843741 8641 e) 1134416407 4507 e)) 1154294263 7237 (n (n (n e 1154480707 12037 e) 1158611351 8243 (n e 1163499263 15497 e)) 1172092927 14173 (n (n e 1181024231 5849 e) 1199220247 6361 e)))) 1203326951 22343 (n (n (n (n (n e 1228914913 9277 e) 1241211317 15881 (n e 1255162297 8237 e)) 1285816991 20023 (n (n e 1295881511 8219 e) 1296039907 8273 e)) 1297956767 15733 (n (n (n e 1306062047 33863 e) 1316578181 16067 (n e 1324437791 12809 e)) 1334547443 20899 (n (n e 1385637881 30011 e) 1392807047 27917 e))) 1392951191 25969 (n (n (n (n e 1395277823 6073 e) 1396531403 4127 (n e 1476214783 31883 e)) 1476383347 4451 (n (n e 1478024861 16073 e) 1486725563 22343 e)) 1498340351 7681 (n (n (n e 1506892487 5477 e) 1509778883 6763 e) 1527283711 4987 (n (n e 1539121663 20149 e) 1551082927 17231 e))))) 1551332863 6421 (n (n (n (n (n (n e 1555279871 7411 e) 1559995711 6089 (n e 1574506783 4603 e)) 1597826623 20521 (n (n e 1616825423 14303 e) 1618952063 14851 e)) 1622863343 9283 (n (n (n e 1645005497 13339 e) 1655074471 38651 (n e 1667661823 26893 e)) 1699110911 4457 (n (n e 1718185367 5197 e) 1726224287 21277 e))) 1727839831 9007 (n (n (n (n e 1731901487 11717 e) 1741236863 7129 (n e 1741237151 22277 e)) 1741545401 10193 (n (n e 1761569023 26879 e) 1770662911 12373 e)) 1798287923 26171 (n (n (n e 1822654451 19157 e) 1847364097 37699 (n e 1847647103 12301 e)) 1847717881 23767 (n (n e 1848395903 8209 e) 1857695627 31237 e)))) 1862036447 6361 (n (n (n (n (n e 1862041847 25411 e) 1862256323 5749 (n e 1876464767 8081 e)) 1924579967 12959 (n (n e 1939734311 10253 e) 1940913977 6703 e)) 1944059867 22741 (n (n (n e 1944059903 34747 e) 1982122111 21323 (n e 1986643727 5309 e)) 1997555551 12713 (n (n e 2002197503 25951 e) 2035466591 12379 e))) 2036086783 20357 (n (n (n (n e 2074067503 4243 e) 2139780281 4513 (n e 2147090431 7247 e)) 2158602751 10513 (n (n e 2193350077 43499 e) 2214313727 9629 e)) 2214320063 9649 (n (n (n e 2214586103 4673 e) 2265525061 8069 e) 2308541551 24421 (n (n e 2308669283 9293 e) 2314969871 6571 e)))))) 2317222703 18587 (n (n (n (n (n (n (n e 2326738943 39461 e) 2343972863 24907 (n e 2365584383 8243 e)) 2397039401 36017 (n (n e 2403336191 17359 e) 2415231023 15401 e)) 2415525863 46703 (n (n (n e 2415900023 32143 e) 2449454263 6199 (n e 2468020223 48563 e)) 2483008357 15601 (n (n e 2496676043 18973 e) 2496680447 28099 e))) 2567667457 45893 (n (n (n (n e 2587885567 12473 e) 2588618111 6971 (n e 2592065533 27917 e)) 2592076567 5923 (n (n e 2610429823 46771 e) 2617225097 6689 e)) 2617225103 9431 (n (n (n e 2642515943 10253 e) 2648442287 22079 (n e 2648740333 36761 e)) 2669723647 36919 (n (n e 2786976713 5939 e) 2862616573 11393 e)))) 2952766783 40993 (n (n (n (n (n e 2952781471 5059 e) 2973092351 7681 (n e 2973451253 30977 e)) 2996865023 38303 (n (n e 3013784681 6791 e) 3020201663 7127 e)) 3054307327 15451 (n (n (n e 3084887053 4327 e) 3084910207 7247 (n e 3097880831 33581 e)) 3102664703 14533 (n (n e 3110558207 11621 e) 3110559743 26251 e))) 3212432407 5167 (n (n (n (n e 3220443167 47563 e) 3310413823 17291 (n e 3336148807 26683 e)) 3345777263 38971 (n (n e 3367602127 37831 e) 3398933171 54833 e)) 3436378943 36269 (n (n (n e 3455696891 44839 e) 3463442123 29683 e) 3489021847 4261 (n (n e 3531749503 32141 e) 3541324351 58189 e))))) 3559350271 13613 (n (n (n (n (n (n e 3564092927 21149 e) 3566927863 10079 (n e 3645115391 5573 e)) 3693051407 10589 (n (n e 3693124991 19333 e) 3695435767 13721 e)) 3724081967 25703 (n (n (n e 3726075263 8923 e) 3752746643 5273 (n e 3752957183 44887 e)) 3876522791 5279 (n (n e 3964480711 54979 e) 3995451983 10501 e))) 4005050303 8273 (n (n (n (n e 4026601247 7321 e) 4026814291 5987 (n e 4065306431 12119 e)) 4136142847 18427 (n (n e 4278773423 6719 e) 4279673471 29209 e)) 4293920207 40093 (n (n (n e 4293924343 6803 e) 4293924863 16451 e) 4294436863 21407 (n (n e 4294443007 33601 e) 4294967293 9241 e)))) 4296609311 10607 (n (n (n (n (n e 4316421127 59671 e) 4317246697 60737 (n e 4327976831 14621 e)) 4328513471 4373 (n (n e 4459691657 34429 e) 4530961867 23081 e)) 4530962431 64279 (n (n (n e 4581832511 6197 e) 4611628451 15667 (n e 4617364943 11447 e)) 4627365311 4591 (n (n e 4630475903 31091 e) 4634445407 5099 e))) 4644121021 11593 (n (n (n (n e 4694206511 10799 e) 4730570303 9419 (n e 4731137687 7219 e)) 4752123391 4603 (n (n e 4752998113 9283 e) 4794064511 32089 e)) 4797759487 12583 (n (n (n e 4813160447 32479 e) 4819206143 4253 e) 4819218527 22469 (n (n e 4831241087 5897 e) 4860408823 36979 e))))))))) 4897824823 67559 (n (n (n (n (n (n (n (n (n (n e 4915244023 36187 e) 4917562423 28031 (n e 4927058911 18517 e)) 4953855007 35747 (n (n e 4964927207 5669 e) 4965552623 16763 e)) 4968100351 21061 (n (n (n e 4993358423 15401 e) 5040891077 6211 (n e 5061104947 5827 e)) 5099035727 24631 (n (n e 5175770623 6217 e) 5183766527 46337 e))) 5213033327 11093 (n (n (n (n e 5223711407 8461 e) 5234451377 11903 (n e 5285031923 36319 e)) 5296919801 27733 (n (n e 5311985423 14071 e) 5339025401 9173 e)) 5347817983 4889 (n (n (n e 5461423103 41539 e) 5542551527 49499 (n e 5726273023 11351 e)) 5866648211 9067 (n (n e 5993361383 47363 e) 5993730047 28603 e)))) 6156338207 20939 (n (n (n (n (n e 6157226527 12619 e) 6173967871 61129 (n e 6173968291 66089 e)) 6204331711 10979 (n (n e 6205341503 27647 e) 6250594303 53197 e)) 6425673343 5179 (n (n (n e 6441664511 30431 e) 6442400057 13789 (n e 6475808243 15647 e)) 6492731507 4481 (n (n e 6581492647 16223 e) 6582255103 7481 e))) 6582255583 48341 (n (n (n (n e 6691527383 40351 e) 6721880653 10867 (n e 6797088383 7669 e)) 6872757887 4493 (n (n e 6911688703 25097 e) 6926105831 6599 e)) 6926884247 26881 (n (n (n e 6966161507 18427 e) 6967855393 12659 e) 6982095583 7741 (n (n e 7046709247 64499 e) 7062506161 30931 e))))) 7117831561 63793 (n (n (n (n (n (n e 7119306751 36709 e) 7140415487 54193 (n e 7185634943 62603 e)) 7290617783 16069 (n (n e 7348399571 5407 e) 7389652223 15937 e)) 7430594623 63421 (n (n (n e 7452150527 16729 e) 7486350863 6791 (n e 7493812223 14489 e)) 7505493287 5711 (n (n e 7506296393 24551 e) 7650350303 41897 e))) 7650388607 6197 (n (n (n (n e 7755400703 37951 e) 7757961377 11173 (n e 7775093783 52957 e)) 7928481031 7873 (n (n e 7973957713 29153 e) 7989734461 15299 e)) 8009146367 12143 (n (n (n e 8052856687 26177 e) 8053628711 6427 (n e 8589397631 16633 e)) 8589409151 54319 (n (n e 8589410131 13921 e) 8654380997 10867 e)))) 8655634087 23209 (n (n (n (n (n e 8920078847 71479 e) 9061924111 83063 (n e 9222135413 19853 e)) 9234729983 30013 (n (n e 9235000517 58211 e) 9236905471 21193 e)) 9253601663 31051 (n (n (n e 9260950367 11059 e) 9307377707 18731 (n e 9345996263 40699 e)) 9520553983 48299 (n (n e 9581887487 6673 e) 9586959743 33487 e))) 9594994621 9293 (n (n (n (n e 9626320883 32887 e) 9636745631 24851 (n e 9661698047 80849 e)) 9662444537 67829 (n (n e 9720823711 14071 e) 9854119927 83857 e)) 9854517247 26489 (n (n (n e 10006560743 26959 e) 10007887871 17489 e) 10104078071 43067 (n (n e 10368188407 8297 e) 10368289823 5857 e)))))) 10368299093 11069 (n (n (n (n (n (n (n e 10447421183 80141 e) 10468900391 38183 (n e 10595248511 34261 e)) 10595501743 19717 (n (n e 10616901311 45403 e) 10708088207 83933 e)) 10737627253 13331 (n (n (n e 11148388373 64601 e) 11173625831 6967 (n e 11538514303 66697 e)) 11540594437 59393 (n (n e 11540611063 58099 e) 11541299071 5647 e))) 11542636543 5527 (n (n (n (n e 11826352127 10691 e) 11892369407 101999 (n e 11894230703 4969 e)) 11940593663 66337 (n (n e 11988269053 6529 e) 12408334591 42509 e)) 12409793287 45427 (n (n (n e 12442106903 17789 e) 12836667391 21227 (n e 12851216383 97973 e)) 12881677043 24821 (n (n e 12881760377 4373 e) 12882280447 8039 e)))) 12883263487 55163 (n (n (n (n (n e 12884803367 6203 e) 12884865023 84067 (n e 12887433941 28687 e)) 12981866753 6271 (n (n e 12983205497 53629 e) 12983451647 11579 e)) 12985165631 17401 (n (n (n e 13058899871 28603 e) 13162674103 5119 (n e 13162723207 11621 e)) 13343817727 8219 (n (n e 13593150371 92693 e) 13716357631 24821 e))) 13745553407 63029 (n (n (n (n e 13822736383 7879 e) 13824386431 88747 (n e 13824425983 19571 e)) 13932429311 6397 (n (n e 14044431601 10487 e) 14065958243 76333 e)) 14165297407 37139 (n (n (n e 14236820341 21157 e) 14256371711 80929 e) 14563794943 5279 (n (n e 14581235561 66403 e) 14747793791 25219 e))))) 14781176831 13729 (n (n (n (n (n (n e 14781179891 17939 e) 14781186047 8707 (n e 14862143567 24373 e)) 14894535443 40883 (n (n e 14896327871 49697 e) 14898050591 13537 e)) 14898167807 7237 (n (n (n e 15529279487 10979 e) 15739724977 28687 (n e 15981346687 68389 e)) 15982297087 55243 (n (n e 15983273983 5693 e) 16017308357 55763 e))) 16045006847 13241 (n (n (n (n e 16106440991 4177 e) 16547451607 104347 (n e 17051728073 10597 e)) 17118242087 104149 (n (n e 17175680831 11887 e) 17175687167 5923 e)) 17265684511 5591 (n (n (n e 17310941177 8423 e) 17311907111 6763 e) 17311956863 54601 (n (n e 17313430531 49363 e) 17313554143 38543 e)))) 17716740071 8737 (n (n (n (n (n e 18152943607 65437 e) 18468332543 41969 (n e 18469354271 20071 e)) 18509461247 7877 (n (n e 18518654423 77783 e) 18521993471 130051 e)) 18542060357 5477 (n (n (n e 18576572071 37831 e) 18613876271 5323 (n e 18754610983 10909 e)) 19176333311 5449 (n (n e 19187523967 15349 e) 19249706243 43441 e))) 19254854183 31751 (n (n (n (n e 19324206911 18593 e) 19324882943 5407 (n e 19592069143 50459 e)) 19593635077 5399 (n (n e 19746766847 17939 e) 19818516727 89273 e)) 19872401407 4973 (n (n (n e 20015624191 38327 e) 20018806783 21937 e) 20165641967 86371 (n (n e 20514748403 4481 e) 20574536447 22619 e))))))) 20736524287 43013 (n (n (n (n (n (n (n (n e 20736638591 32143 e) 21065251001 5903 (n e 21138828287 4127 e)) 21187520687 26987 (n (n e 21188802251 52121 e) 21247939487 25229 e)) 21415885817 9473 (n (n (n e 21415885823 13807 e) 21520705307 4987 (n e 22291783823 31723 e)) 22422956711 5581 (n (n e 22900903933 27793 e) 23466673751 12821 e))) 23785623527 61909 (n (n (n (n e 23786983343 16937 e) 23788461407 5867 (n e 23881580543 142421 e)) 23972020031 9283 (n (n e 23974910951 8741 e) 24160886201 29347 e)) 24624442657 44917 (n (n (n e 24679237663 53173 e) 24695611393 7949 (n e 24722747143 26849 e)) 24887205887 6199 (n (n e 25565209727 73877 e) 25568444287 89899 e)))) 25671135103 73613 (n (n (n (n (n e 25702694911 29959 e) 25763546063 13879 (n e 25763546111 16993 e)) 25765085183 39983 (n (n e 25767450623 90481 e) 25769601023 4241 e)) 25769754613 10667 (n (n (n e 25866829487 7229 e) 25966886591 18803 (n e 25966903037 29383 e)) 26322235063 96289 (n (n e 26322310381 135617 e) 26325446431 117353 e))) 26330267647 67477 (n (n (n (n e 26479138303 9377 e) 26766218111 160019 (n e 26978847737 6101 e)) 27229016057 28349 (n (n e 27229415231 51521 e) 27615243217 146647 e)) 27705212921 10139 (n (n (n e 27707572223 10733 e) 27859795967 25933 e) 27861456533 36821 (n (n e 27862740991 126337 e) 28470345727 5693 e))))) 28474731407 13411 (n (n (n (n (n (n e 28477145533 80683 e) 28561661951 7883 (n e 28772606201 137587 e)) 29723129951 63667 (n (n e 29727891371 5279 e) 29764439591 21169 e)) 29789070881 6353 (n (n (n e 29789070887 7699 e) 29975642111 14827 (n e 30021973151 5953 e)) 31058551967 7993 (n (n e 31097897483 5861 e) 31104786431 43499 e))) 31968833023 35797 (n (n (n (n e 32040402431 95917 e) 32212888891 79399 (n e 34091033671 74887 e)) 34351355903 29753 (n (n e 34351362047 9473 e) 34353184807 89519 e)) 34357592063 82493 (n (n (n e 34357638143 8467 e) 34359670783 33773 (n e 34621620223 47857 e)) 34622515327 100769 (n (n e 34628105711 14347 e) 35433377663 30491 e)))) 35683832111 156941 (n (n (n (n (n e 36247652383 32233 e) 36938116297 4591 (n e 36938884691 22039 e)) 36938919551 42331 (n (n e 37043986943 14957 e) 37044020063 185797 e)) 37225990013 12941 (n (n (n e 37842468863 9371 e) 37849110527 113647 (n e 38352667007 79697 e)) 38379423793 114613 (n (n e 38509891997 163483 e) 38546982527 49277 e))) 38648119343 136519 (n (n (n (n e 38649765887 22409 e) 39191276983 24109 (n e 39416479741 4937 e)) 39488169647 112103 (n (n e 39721787327 33461 e) 39723444223 8627 e)) 39723446143 10837 (n (n (n e 39927204607 9397 e) 40416197711 20753 e) 40801868287 104347 (n (n e 41362110721 71249 e) 41469815831 86263 e)))))) 41472960917 12241 (n (n (n (n (n (n (n e 41790484607 149183 e) 42495905471 6569 (n e 42618345157 22937 e)) 43363130623 17729 (n (n e 44583567647 45707 e) 46170545401 7253 e)) 47305233407 5393 (n (n (n e 47305408511 55609 e) 47944040447 43717 (n e 47953076221 80953 e)) 47953250291 67231 (n (n e 49257765247 4889 e) 49383078463 109819 e))) 49633338367 182239 (n (n (n (n e 49642732031 8839 e) 50465865727 190759 (n e 51335487793 51839 e)) 51532922927 84533 (n (n e 51533266937 5051 e) 51533266943 93893 e)) 51539202047 73061 (n (n (n e 51539213567 119653 e) 51738413567 19717 (n e 51933806591 18587 e)) 51941852057 15661 (n (n e 52235596823 9049 e) 53881634047 210601 e)))) 54862544887 43133 (n (n (n (n (n e 55136749567 4507 e) 55194970367 37049 (n e 55281079877 14621 e)) 55293404167 27617 (n (n e 55715365631 84719 e) 55719327791 31219 e)) 55827679231 213589 (n (n (n e 56260521983 5009 e) 57883705471 6971 (n e 58324497863 4421 e)) 58324942463 13553 (n (n e 58779964391 68737 e) 58780905233 6689 e))) 58786900583 14461 (n (n (n (n e 59010749087 8539 e) 59117666303 102259 (n e 59124744191 57179 e)) 59148668927 40739 (n (n e 59504997911 170111 e) 59592215687 243479 e)) 59617204223 21757 (n (n (n e 59951284061 29333 e) 62047279103 17681 e) 62650316327 79433 (n (n e 63431955583 75781 e) 63917875711 146743 e))))) 64180027157 86453 (n (n (n (n (n (n e 65661185503 20549 e) 66181978321 125107 (n e 68719345663 20897 e)) 68726424191 19013 (n (n e 69235312127 6389 e) 69243566627 42223 e)) 69243632663 32359 (n (n (n e 69256347647 92849 e) 69647462431 102539 (n e 70866400637 21163 e)) 71925432703 32203 (n (n e 73309616143 9173 e) 73876373503 245527 e))) 73880567807 13693 (n (n (n (n e 74037854207 51787 e) 77308803071 69019 (n e 77308820207 15287 e)) 77309313023 7079 (n (n e 77766589951 5333 e) 78824342353 11987 e)) 78832992253 8641 (n (n (n e 79274369023 13841 e) 79274377183 122131 e) 79489605631 7193 (n (n e 80048442983 47119 e) 80062906271 62303 e)))) 80832395291 47441 (n (n (n (n (n e 82293814271 19963 e) 82812397783 161411 (n e 82940264447 8311 e)) 83751697487 25409 (n (n e 83751861503 4691 e) 85234237447 18223 e)) 86726261071 93179 (n (n (n e 88491953903 160367 e) 89382617087 124643 (n e 94489010131 80513 e)) 94489280467 71719 (n (n e 95147507711 6449 e) 95514296837 114593 e))) 95524749311 24659 (n (n (n (n e 95906168431 4723 e) 95906500607 127807 (n e 96643544807 203051 e)) 98491637423 4637 (n (n e 98507141911 9857 e) 99150200573 27851 e)) 99273252641 37139 (n (n (n e 99285417977 116423 e) 100913250301 54181 e) 100930961311 11927 (n (n e 102255181823 133103 e) 102809970751 29959 e)))))))) 102810779647 77617 (n (n (n (n (n (n (n (n (n e 103054184447 5393 e) 103066042367 207497 (n e 103066435607 5209 e)) 103467317951 7607 (n (n e 103865415977 13463 e) 103865515031 4373 e)) 103867545983 37561 (n (n (n e 106730995213 52727 e) 107064437951 28181 (n e 107763268051 230081 e)) 109723025407 40177 (n (n e 109731381247 273073 e) 110562225791 7877 e))) 110595195901 40763 (n (n (n (n e 110812245707 112573 e) 111430731263 36433 (n e 111713518087 71261 e)) 112521043967 114593 (n (n e 113081094011 38321 e) 113322355711 6689 e)) 113898925631 5501 (n (n (n e 117553200383 8609 e) 117561810467 31123 (n e 117989271871 70373 e)) 118234430543 5483 (n (n e 118249402367 25577 e) 118251036671 53309 e)))) 118253600767 80909 (n (n (n (n (n e 118254206207 72383 e) 118911562751 124991 (n e 119163518951 4957 e)) 119185077247 208213 (n (n e 120065359871 120623 e) 124418254847 330233 e)) 124419145727 4451 (n (n (n e 127859724361 94613 e) 128845707007 41357 (n e 130089388367 19031 e)) 132380244103 46811 (n (n e 136340238367 210437 e) 137405494271 41947 e))) 137421651967 28627 (n (n (n (n e 137421914143 7817 e) 138470492183 190783 (n e 138495654911 40693 e)) 138511636463 44159 (n (n e 138512299007 31271 e) 141733515263 8839 e)) 141733920767 333563 (n (n (n e 146606751743 6379 e) 147554166623 6323 e) 147572101667 92461 (n (n e 147773436287 39847 e) 148075284767 31583 e))))) 148157435891 36979 (n (n (n (n (n (n e 148174798847 71329 e) 148585544671 89527 (n e 151396441961 8969 e)) 151865234167 84463 (n (n e 153409656083 40487 e) 153410064383 64613 e)) 154187930111 6143 (n (n (n e 154214596607 124529 e) 154590506471 393103 (n e 154599727103 40847 e)) 154617606047 392113 (n (n e 156730170391 16139 e) 156737596831 331691 e))) 157665918847 9377 (n (n (n (n e 157981605311 11213 e) 157981605503 322249 (n e 158548754173 110023 e)) 158868781457 163637 (n (n e 158912574871 6607 e) 158913789877 198571 e)) 159708818431 9007 (n (n (n e 160681189327 126173 e) 164158916413 9173 (n e 164584574591 14563 e)) 164587609337 43271 (n (n e 164587634663 6967 e) 165691686911 133187 e)))) 165891843671 151849 (n (n (n (n (n e 167502434207 47431 e) 167503395071 5659 (n e 168522008063 23561 e)) 171329518487 204361 (n (n e 172186069871 66883 e) 175882199231 22679 e)) 177380400767 196687 (n (n (n e 178778012927 19423 e) 183321276871 11119 (n e 184649676097 99089 e)) 189220933487 114467 (n (n e 191788744703 222461 e) 191812304863 272287 e))) 193287089663 20921 (n (n (n (n e 197014471711 28961 e) 198534476561 64717 (n e 201264714271 28547 e)) 204522653183 213407 (n (n e 204547817471 7559 e) 206108245997 134341 e)) 206124867583 223211 (n (n (n e 206133264383 13103 e) 206139604991 45667 e) 207225863807 13009 (n (n e 207564569087 14759 e) 207762157073 69539 e)))))) 207762649727 70051 (n (n (n (n (n (n (n e 207762751487 51899 e) 211373459893 16693 (n e 213461990431 21821 e)) 215551968763 398759 (n (n e 217835372543 105143 e) 219928264691 138799 e)) 221189128183 304961 (n (n (n e 221660577773 7727 e) 222891444623 26227 (n e 222918868883 9311 e)) 224494685791 44843 (n (n e 225174372223 20333 e) 227817163537 7333 e))) 229581419797 76949 (n (n (n (n e 230292455423 16349 e) 233299769081 35491 (n e 235095255587 15149 e)) 235119857663 37441 (n (n e 236498804543 12889 e) 236498829311 81817 e)) 236498878271 6661 (n (n (n e 236498878463 47417 e) 236498952191 438833 (n e 237705734143 42293 e)) 237823131263 48781 (n (n e 238341359603 8419 e) 238370684413 52069 e)))) 239805136121 89603 (n (n (n (n (n e 239805136127 70163 e) 248468471807 219757 (n e 260178783611 14767 e)) 262644882943 72221 (n (n e 264761114623 15731 e) 274810994663 7681 e)) 274860736511 176903 (n (n (n e 274982967551 13613 e) 276941248511 36583 (n e 276975058847 221807 e)) 276980301823 58271 (n (n e 295495285817 354643 e) 295546855727 44809 e))) 295580145823 35023 (n (n (n (n e 297171091453 128291 e) 302792883923 33403 (n e 302792884223 142897 e)) 302794801151 181763 (n (n e 308431456511 281767 e) 309199503407 30469 e)) 313475193631 32423 (n (n (n e 313531715437 7949 e) 317788479487 15131 e) 317958422527 11071 (n (n e 320192985641 50549 e) 320192985647 18401 e))))) 322617028991 8219 (n (n (n (n (n (n e 323330506313 364337 e) 329175220223 10867 (n e 331290347911 197341 e)) 331786217471 35677 (n (n e 335006789951 10853 e) 338914423487 5647 e)) 339053862863 15991 (n (n (n e 339736287767 150967 e) 344372139743 55541 (n e 354760802303 4549 e)) 378441867263 11257 (n (n e 382104195491 16097 e) 386537121023 14369 e))) 390981554077 406037 (n (n (n (n e 393523370263 113089 e) 394014770047 38047 (n e 397069707263 468463 e)) 397093380503 225217 (n (n e 397141671911 300851 e) 403653001207 8807 e)) 403723845631 494341 (n (n (n e 410723022847 236507 e) 412313603711 5011 e) 412316073853 4903 (n (n e 414380390447 449921 e) 415474583063 8539 e)))) 435670745063 13709 (n (n (n (n (n e 438925524991 16693 e) 442378268677 13291 (n e 442381631281 303469 e)) 443239968767 14341 (n (n e 443270773247 9967 e) 443282608127 8707 e)) 446854072351 162709 (n (n (n e 471903538367 9623 e) 472997756927 41453 (n e 472997904377 30773 e)) 476682719231 222029 (n (n e 476707684351 148303 e) 476740308991 224131 e))) 480223684607 232549 (n (n (n (n e 480261437951 12041 e) 485892605567 177929 (n e 492613392223 194101 e)) 497676582527 4871 (n (n e 501202530623 4729 e) 509410801663 12437 e)) 511417853951 85223 (n (n (n e 512553867647 41453 e) 529453774021 9349 e) 545360953471 109537 (n (n e 549655150591 18719 e) 549751611391 18583 e))))))) 553505521663 6121 (n (n (n (n (n (n (n (n e 553959547051 370571 e) 554049195773 81041 (n e 554050781183 169913 e)) 566935682303 319483 (n (n e 570868213217 412987 e) 580889739103 40357 e)) 590289567743 475081 (n (n (n e 591044542457 477721 e) 591090205847 13171 (n e 592302833663 239753 e)) 592596941567 6571 (n (n e 594342313777 173431 e) 594449266687 8233 e))) 595644040703 472751 (n (n (n (n e 616864272383 185723 e) 618475290623 786431 (n e 627063431167 18041 e)) 634195530271 72953 (n (n e 635576655871 56671 e) 635653340887 25469 e)) 640503250943 447817 (n (n (n e 645182919587 670577 e) 645234057983 4441 (n e 658307808083 5953 e)) 662766747647 209717 (n (n e 663522115583 417283 e) 663567384551 414269 e)))) 670013579903 9103 (n (n (n (n (n e 678095927141 6869 e) 713117202431 17737 (n e 756883734527 10859 e)) 761111642111 23831 (n (n e 767153469857 22381 e) 767249347453 220673 e)) 788120274463 49739 (n (n (n e 789637695487 70901 e) 790267741183 357611 (n e 794283737087 32771 e)) 824433451007 352949 (n (n e 824499494911 292661 e) 830940905471 775811 e))) 884601257983 12959 (n (n (n (n e 884694466687 95189 e) 886565240831 194263 (n e 891673900031 139907 e)) 900168351743 872257 (n (n e 911268654151 5737 e) 921113198591 18947 e)) 921168064703 4987 (n (n (n e 933198987263 919253 e) 933199076351 36541 e) 945995317247 35153 (n (n e 945995513087 8543 e) 945995513807 57493 e))))) 951292428287 24133 (n (n (n (n (n (n e 951293313023 39541 e) 953364983807 5011 (n e 953365438463 470417 e)) 953480008703 9433 (n (n e 960522875903 23857 e) 971785211087 287747 e)) 995196655967 685939 (n (n (n e 1058954805247 186859 e) 1099301914111 19427 (n e 1108101561851 22027 e)) 1133871364607 646669 (n (n e 1182189748127 11437 e) 1188684357373 97613 e))) 1192685473157 56611 (n (n (n (n e 1261606991641 13381 e) 1261838040823 727241 (n e 1270997009707 6247 e)) 1281009647171 42187 (n (n e 1326982668287 24083 e) 1327033790231 724099 e)) 1576059080191 106397 (n (n (n e 1642942398463 704303 e) 1644967768063 5171 e) 1648962306623 587677 (n (n e 1649053532921 6133 e) 1649064542207 8713 e)))) 1649264197631 32839 (n (n (n (n (n e 1661869131017 107441 e) 1767374622721 95723 (n e 1769300444167 13177 e)) 1769526493183 805061 (n (n e 1773130432511 1055981 e) 1783026536063 1075231 e)) 1842226397183 584053 (n (n (n e 1842238967423 59921 e) 1866157054571 342239 (n e 1881195675647 52457 e)) 1891708641343 211663 (n (n e 1892057612287 378823 e) 1902585047807 546863 e))) 1906829164543 553193 (n (n (n (n e 1921045757951 6857 e) 2018356625407 90703 (n e 2045596297951 38377 e)) 2045998260223 70667 (n (n e 2198740140823 24169 e) 2199006478303 26627 e)) 2199023255551 13367 (n (n (n e 2215800470783 99103 e) 2216136015871 93103 e) 2415176571263 46703 (n (n e 2454554496773 50723 e) 2467006832831 134089 e)))))) 2562005673797 11083 (n (n (n (n (n (n (n e 2562013000697 7901 e) 2562019294343 7417 (n e 2654269612067 618287 e)) 2654284568063 100183 (n (n e 2681124434111 19949 e) 2831742690383 93901 e)) 2859720020543 13001 (n (n (n e 2909418624127 31387 e) 3068613879431 61057 (n e 3092296968191 9463 e)) 3152481097951 544171 (n (n e 3158948446207 33721 e) 3161056157761 747463 e))) 3298129084391 57557 (n (n (n (n e 3298132230143 4507 e) 3298534883327 144899 (n e 3323757282311 28573 e)) 3324177869591 26821 (n (n e 3370274250751 76283 e) 3416017334263 40801 e)) 3440975571133 1306667 (n (n (n e 3532513920863 626117 e) 3538777866751 1431413 (n e 3644765620031 28477 e)) 3785514122471 1065319 (n (n e 4059262091263 102533 e) 4091216981503 16453 e)))) 4091493220351 11047 (n (n (n (n (n e 4106578569503 8297 e) 4246905823231 597781 (n e 4364127936191 10369 e)) 4398012891133 4421 (n (n e 4431600941567 1029521 e) 4728356339711 579239 e)) 4729282333183 67189 (n (n (n e 4729295863807 317771 e) 4754737429501 6257 (n e 4947171603431 585737 e)) 5045367941377 5813 (n (n e 5307498580217 13711 e) 5308176924671 35977 e))) 5392753063211 33721 (n (n (n (n e 5675125924031 1940699 e) 6088881523253 297641 (n e 6089846115503 19417 e)) 6136837177343 5443 (n (n e 6137994779647 177091 e) 6595996024831 1457891 e)) 6596258168777 5843 (n (n (n e 6597019435007 4217 e) 6597050892287 8971 e) 6830783693311 6577 (n (n e 8118508697671 1074299 e) 8182385191807 192601 e))))) 8213157139007 733687 (n (n (n (n (n (n e 8471325450751 7069 e) 8796023816191 20333 (n e 8864812498847 927403 e)) 9660706285037 152147 (n (n e 9893975165951 40519 e) 10221364379647 72313 e)) 10246175539871 191627 (n (n (n e 10248052002791 4817 e) 12634203127807 7547 (n e 13157369775103 723263 e)) 13194038673407 1539691 (n (n e 14044809396223 118163 e) 14114237088961 12853 e))) 14183967450623 471187 (n (n (n (n e 14185289288783 99223 e) 14264215530671 5113 (n e 15136103824133 36677 e)) 15142060130303 20231 (n (n e 17589832533073 958289 e) 18765628430567 147583 e)) 18767211921407 98123 (n (n (n e 18911698292351 10069 e) 18953636450303 61583 e) 18953690677247 5717 (n (n e 19634093362271 697729 e) 19715431759871 405577 e)))) 21699069668543 18793 (n (n (n (n (n e 23636613791743 13997 e) 24545107185023 9157 (n e 25414145736703 34231 e)) 26385819111923 4549 (n (n e 26388021117323 807707 e) 28367934901247 15661 e)) 30272265388031 27763 (n (n (n e 30441360801407 56113 e) 35177929637887 559201 (n e 35179873706503 99793 e)) 35184095264767 31013 (n (n e 38757734547017 59113 e) 38757734547023 1158887 e))) 50536812511231 857431 (n (n (n (n e 51676979396023 1591237 e) 52767966101503 225263 (n e 52767968174083 195479 e)) 52776407138303 5832719 (n (n e 52776558108671 2715617 e) 53187264380927 14321 e)) 56179076854807 22921 (n (n (n e 58951646957471 1639159 e) 70359885807487 7129 e) 70368188432383 73523 (n (n e 70909841375231 5501 e) 161452115099647 32299 e))))))))))

theorem q98 : Tr.ok q97 = true := by decide +kernel

def q99 : Cut := ⟨5, []⟩
def q100 : Cut := ⟨17, [13, 11, 7, 5]⟩
def q101 : Cut := ⟨33, [19, 17, 13, 11, 7, 5]⟩

def q102 : Cut := ⟨33, [23, 19, 13, 11, 7, 5]⟩
def q103 : Cut := ⟨65, [43, 37, 23, 19, 13, 11, 7, 5]⟩
def q104 : Cut := ⟨129, [73, 43, 37, 23, 19, 13, 11, 7, 5]⟩

def q105 : Cut := ⟨513, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q106 : Cut := ⟨4097, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q107 : Cut := ⟨8193, [7621, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q108 : Cut := ⟨8193, [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩

def q109 : Cut := ⟨8193, [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩

def q110 : Cut := ⟨8193, [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q111 : Cut := ⟨131073, [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q112 : Cut := ⟨1048577, [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q113 : Cut := ⟨16777217, [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q114 : Cut := ⟨1048577, [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q115 : Cut := ⟨33554433, [25161727, 1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q116 : Cut := ⟨2097153, [1209631, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q117 : Cut := ⟨2097153, [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q118 : Cut := ⟨4194305, [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q119 : Cut := ⟨524289, [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q120 : Cut := ⟨262145, [262111, 210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q121 : Cut := ⟨262145, [262111, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q122 : Cut := ⟨65537, [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q123 : Cut := ⟨8193, [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q124 : Cut := ⟨524289, [524287, 131071, 24571, 9397, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q125 : Cut := ⟨16385, [13183, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q126 : Cut := ⟨8193, [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q127 : Cut := ⟨32769, [26161, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q128 : Cut := ⟨65537, [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q129 : Cut := ⟨262145, [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q130 : Cut := ⟨131073, [131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q131 : Cut := ⟨262145, [262111, 210943, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q132 : Cut := ⟨262145, [262111, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q133 : Cut := ⟨8193, [7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q134 : Cut := ⟨8193, [8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q135 : Cut := ⟨524289, [524287, 15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q136 : Cut := ⟨8388609, [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q137 : Cut := ⟨33554433, [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q138 : Cut := ⟨131073, [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q139 : Cut := ⟨262145, [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q140 : Cut := ⟨8193, [7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q141 : Cut := ⟨8193, [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q142 : Cut := ⟨16385, [13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q143 : Cut := ⟨524289, [524287, 131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q144 : Cut := ⟨1048577, [524287, 131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q145 : Cut := ⟨16385, [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q146 : Cut := ⟨131073, [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q147 : Cut := ⟨262145, [262111, 131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q148 : Cut := ⟨16385, [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q149 : Cut := ⟨131073, [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q150 : Cut := ⟨262145, [210943, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q151 : Cut := ⟨262145, [262111, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q152 : Cut := ⟨16385, [13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q153 : Cut := ⟨262145, [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q154 : Cut := ⟨524289, [524287, 524221, 504991, 262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q155 : Cut := ⟨524289, [524287, 524221, 262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q156 : Cut := ⟨262145, [131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q157 : Cut := ⟨16385, [16381, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q158 : Cut := ⟨16385, [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q159 : Cut := ⟨524289, [524287, 131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q160 : Cut := ⟨262145, [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q161 : Cut := ⟨65537, [39551, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q162 : Cut := ⟨65537, [53147, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q163 : Cut := ⟨65537, [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q164 : Cut := ⟨131073, [131071, 66047, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q165 : Cut := ⟨131073, [131071, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q166 : Cut := ⟨16385, [11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q167 : Cut := ⟨262145, [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q168 : Cut := ⟨4194305, [4194271, 524287, 262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q169 : Cut := ⟨16385, [16381, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q170 : Cut := ⟨16385, [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q171 : Cut := ⟨65537, [33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q172 : Cut := ⟨131073, [131071, 33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q173 : Cut := ⟨65537, [37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q174 : Cut := ⟨524289, [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q175 : Cut := ⟨1048577, [1048447, 786431, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q176 : Cut := ⟨1048577, [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q177 : Cut := ⟨2097153, [2096893, 1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q178 : Cut := ⟨1048577, [1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q179 : Cut := ⟨65537, [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q180 : Cut := ⟨16385, [14207, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q181 : Cut := ⟨16385, [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q182 : Cut := ⟨32769, [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q183 : Cut := ⟨65537, [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q184 : Cut := ⟨131073, [131071, 70457, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q185 : Cut := ⟨131073, [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q186 : Cut := ⟨262145, [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q187 : Cut := ⟨524289, [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q188 : Cut := ⟨1048577, [566911, 563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q189 : Cut := ⟨16385, [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q190 : Cut := ⟨16385, [16381, 13183, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q191 : Cut := ⟨16385, [16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q192 : Cut := ⟨524289, [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q193 : Cut := ⟨1048577, [1048573, 524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q194 : Cut := ⟨8193, [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q195 : Cut := ⟨513, [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩

def q196 : Cut := ⟨513, [127, 103, 43, 37, 23, 19, 13, 11, 7, 5]⟩

def q197 : Cut := ⟨129, [103, 43, 37, 23, 19, 13, 11, 7, 5]⟩
def q198 : Cut := ⟨129, [127, 73, 47, 37, 23, 19, 13, 11, 7, 5]⟩

def q199 : Cut := ⟨129, [127, 103, 47, 37, 23, 19, 13, 11, 7, 5]⟩

def q200 : Cut := ⟨129, [127, 103, 73, 37, 23, 19, 13, 11, 7, 5]⟩

def q201 : Cut := ⟨65, [47, 43, 23, 19, 13, 11, 7, 5]⟩

theorem q202 : q63 q201 :=
  q64 (p := 37) (by decide) (by decide) (by decide +kernel)

theorem q203 : q63 q200 :=
  q65 (p := 73) (by decide) (by norm_num) (by decide +kernel)

theorem q204 : q63 q199 :=
  q64 (p := 43) (by decide) (by decide) (by decide +kernel)

theorem q205 : q63 q198 :=
  q65 (p := 73) (by decide) (by norm_num) (by decide +kernel)
def q206 : q31 q97 1000000 q197 [] = true := by decide +kernel
theorem q207 : q63 q197 :=
  q91 q97 q98 1000000 q197 [] q206 q95

theorem q208 : q63 q196 :=
  q64 (p := 367) (by decide) (by decide) (by decide +kernel)

theorem q209 : q63 q195 :=
  q64 (p := 367) (by decide) (by decide) (by decide +kernel)
def q210 : q31 q97 1000000 q194 [] = true := by decide +kernel
theorem q211 : q63 q194 :=
  q91 q97 q98 1000000 q194 [] q210 q95
def q212 : q31 q97 1000000 q193 [] = true := by decide +kernel
theorem q213 : q63 q193 :=
  q91 q97 q98 1000000 q193 [] q212 q95
def q214 : q31 q97 1000000 q192 [q193] = true := by decide +kernel
theorem q215 : q63 q192 :=
  q91 q97 q98 1000000 q192 [q193] q214 (q96 q213 q95)
def q216 : q31 q97 1000000 q191 [q192] = true := by decide +kernel
theorem q217 : q63 q191 :=
  q91 q97 q98 1000000 q191 [q192] q216 (q96 q215 q95)
def q218 : q31 q97 1000000 q190 [] = true := by decide +kernel
theorem q219 : q63 q190 :=
  q91 q97 q98 1000000 q190 [] q218 q95
def q220 : q31 q97 1000000 q189 [] = true := by decide +kernel
theorem q221 : q63 q189 :=
  q91 q97 q98 1000000 q189 [] q220 q95
def q222 : q31 q97 1000000 q188 [] = true := by decide +kernel
theorem q223 : q63 q188 :=
  q91 q97 q98 1000000 q188 [] q222 q95
def q224 : q31 q97 1000000 q187 [q188] = true := by decide +kernel
theorem q225 : q63 q187 :=
  q91 q97 q98 1000000 q187 [q188] q224 (q96 q223 q95)
def q226 : q31 q97 1000000 q186 [q187] = true := by decide +kernel
theorem q227 : q63 q186 :=
  q91 q97 q98 1000000 q186 [q187] q226 (q96 q225 q95)
def q228 : q31 q97 1000000 q185 [q186] = true := by decide +kernel
theorem q229 : q63 q185 :=
  q91 q97 q98 1000000 q185 [q186] q228 (q96 q227 q95)
def q230 : q31 q97 1000000 q184 [] = true := by decide +kernel
theorem q231 : q63 q184 :=
  q91 q97 q98 1000000 q184 [] q230 q95
def q232 : q31 q97 1000000 q183 [q184, q185] = true := by decide +kernel
theorem q233 : q63 q183 :=
  q91 q97 q98 1000000 q183 [q184, q185] q232 (q96 q231 (q96 q229 q95))
def q234 : q31 q97 1000000 q182 [q183] = true := by decide +kernel
theorem q235 : q63 q182 :=
  q91 q97 q98 1000000 q182 [q183] q234 (q96 q233 q95)
def q236 : q31 q97 1000000 q181 [q182] = true := by decide +kernel
theorem q237 : q63 q181 :=
  q91 q97 q98 1000000 q181 [q182] q236 (q96 q235 q95)
def q238 : q31 q97 1000000 q180 [] = true := by decide +kernel
theorem q239 : q63 q180 :=
  q91 q97 q98 1000000 q180 [] q238 q95
def q240 : q31 q97 1000000 q179 [] = true := by decide +kernel
theorem q241 : q63 q179 :=
  q91 q97 q98 1000000 q179 [] q240 q95
def q242 : q31 q97 1000000 q178 [] = true := by decide +kernel
theorem q243 : q63 q178 :=
  q91 q97 q98 1000000 q178 [] q242 q95
def q244 : q31 q97 1000000 q177 [] = true := by decide +kernel
theorem q245 : q63 q177 :=
  q91 q97 q98 1000000 q177 [] q244 q95
def q246 : q31 q97 1000000 q176 [q177] = true := by decide +kernel
theorem q247 : q63 q176 :=
  q91 q97 q98 1000000 q176 [q177] q246 (q96 q245 q95)
def q248 : q31 q97 1000000 q175 [] = true := by decide +kernel
theorem q249 : q63 q175 :=
  q91 q97 q98 1000000 q175 [] q248 q95
def q250 : q31 q97 1000000 q174 [q175, q176, q178] = true := by decide +kernel
theorem q251 : q63 q174 :=
  q91 q97 q98 1000000 q174 [q175, q176, q178] q250 (q96 q249 (q96 q247 (q96 q243 q95)))
def q252 : q31 q97 1000000 q173 [q174] = true := by decide +kernel
theorem q253 : q63 q173 :=
  q91 q97 q98 1000000 q173 [q174] q252 (q96 q251 q95)
def q254 : q31 q97 1000000 q172 [] = true := by decide +kernel
theorem q255 : q63 q172 :=
  q91 q97 q98 1000000 q172 [] q254 q95
def q256 : q31 q97 1000000 q171 [q172] = true := by decide +kernel
theorem q257 : q63 q171 :=
  q91 q97 q98 1000000 q171 [q172] q256 (q96 q255 q95)
def q258 : q31 q97 1000000 q170 [q171, q173, q179] = true := by decide +kernel
theorem q259 : q63 q170 :=
  q91 q97 q98 1000000 q170 [q171, q173, q179] q258 (q96 q257 (q96 q253 (q96 q241 q95)))
def q260 : q31 q97 1000000 q169 [] = true := by decide +kernel
theorem q261 : q63 q169 :=
  q91 q97 q98 1000000 q169 [] q260 q95
def q262 : q31 q97 1000000 q168 [] = true := by decide +kernel
theorem q263 : q63 q168 :=
  q91 q97 q98 1000000 q168 [] q262 q95
def q264 : q31 q97 1000000 q167 [q168] = true := by decide +kernel
theorem q265 : q63 q167 :=
  q91 q97 q98 1000000 q167 [q168] q264 (q96 q263 q95)
def q266 : q31 q97 1000000 q166 [q167] = true := by decide +kernel
theorem q267 : q63 q166 :=
  q91 q97 q98 1000000 q166 [q167] q266 (q96 q265 q95)
def q268 : q31 q97 1000000 q165 [] = true := by decide +kernel
theorem q269 : q63 q165 :=
  q91 q97 q98 1000000 q165 [] q268 q95
def q270 : q31 q97 1000000 q164 [] = true := by decide +kernel
theorem q271 : q63 q164 :=
  q91 q97 q98 1000000 q164 [] q270 q95
def q272 : q31 q97 1000000 q163 [q164, q165] = true := by decide +kernel
theorem q273 : q63 q163 :=
  q91 q97 q98 1000000 q163 [q164, q165] q272 (q96 q271 (q96 q269 q95))
def q274 : q31 q97 1000000 q162 [] = true := by decide +kernel
theorem q275 : q63 q162 :=
  q91 q97 q98 1000000 q162 [] q274 q95
def q276 : q31 q97 1000000 q161 [] = true := by decide +kernel
theorem q277 : q63 q161 :=
  q91 q97 q98 1000000 q161 [] q276 q95
def q278 : q31 q97 1000000 q160 [] = true := by decide +kernel
theorem q279 : q63 q160 :=
  q91 q97 q98 1000000 q160 [] q278 q95
def q280 : q31 q97 1000000 q159 [] = true := by decide +kernel
theorem q281 : q63 q159 :=
  q91 q97 q98 1000000 q159 [] q280 q95
def q282 : q31 q97 1000000 q158 [q159, q160, q161, q162, q163] = true := by decide +kernel
theorem q283 : q63 q158 :=
  q91 q97 q98 1000000 q158 [q159, q160, q161, q162, q163] q282 (q96 q281 (q96 q279 (q96 q277 (q96 q275 (q96 q273 q95)))))
def q284 : q31 q97 1000000 q157 [] = true := by decide +kernel
theorem q285 : q63 q157 :=
  q91 q97 q98 1000000 q157 [] q284 q95
def q286 : q31 q97 1000000 q156 [] = true := by decide +kernel
theorem q287 : q63 q156 :=
  q91 q97 q98 1000000 q156 [] q286 q95
def q288 : q31 q97 1000000 q155 [] = true := by decide +kernel
theorem q289 : q63 q155 :=
  q91 q97 q98 1000000 q155 [] q288 q95
def q290 : q31 q97 1000000 q154 [] = true := by decide +kernel
theorem q291 : q63 q154 :=
  q91 q97 q98 1000000 q154 [] q290 q95
def q292 : q31 q97 1000000 q153 [q154, q155] = true := by decide +kernel
theorem q293 : q63 q153 :=
  q91 q97 q98 1000000 q153 [q154, q155] q292 (q96 q291 (q96 q289 q95))
def q294 : q31 q97 1000000 q152 [q153, q156] = true := by decide +kernel
theorem q295 : q63 q152 :=
  q91 q97 q98 1000000 q152 [q153, q156] q294 (q96 q293 (q96 q287 q95))
def q296 : q31 q97 1000000 q151 [] = true := by decide +kernel
theorem q297 : q63 q151 :=
  q91 q97 q98 1000000 q151 [] q296 q95
def q298 : q31 q97 1000000 q150 [] = true := by decide +kernel
theorem q299 : q63 q150 :=
  q91 q97 q98 1000000 q150 [] q298 q95
def q300 : q31 q97 1000000 q149 [] = true := by decide +kernel
theorem q301 : q63 q149 :=
  q91 q97 q98 1000000 q149 [] q300 q95
def q302 : q31 q97 1000000 q148 [q149, q150, q151] = true := by decide +kernel
theorem q303 : q63 q148 :=
  q91 q97 q98 1000000 q148 [q149, q150, q151] q302 (q96 q301 (q96 q299 (q96 q297 q95)))
def q304 : q31 q97 1000000 q147 [] = true := by decide +kernel
theorem q305 : q63 q147 :=
  q91 q97 q98 1000000 q147 [] q304 q95
def q306 : q31 q97 1000000 q146 [q147] = true := by decide +kernel
theorem q307 : q63 q146 :=
  q91 q97 q98 1000000 q146 [q147] q306 (q96 q305 q95)
def q308 : q31 q97 1000000 q145 [q146] = true := by decide +kernel
theorem q309 : q63 q145 :=
  q91 q97 q98 1000000 q145 [q146] q308 (q96 q307 q95)
def q310 : q31 q97 1000000 q144 [] = true := by decide +kernel
theorem q311 : q63 q144 :=
  q91 q97 q98 1000000 q144 [] q310 q95
def q312 : q31 q97 1000000 q143 [q144] = true := by decide +kernel
theorem q313 : q63 q143 :=
  q91 q97 q98 1000000 q143 [q144] q312 (q96 q311 q95)
def q314 : q31 q97 1000000 q142 [q143] = true := by decide +kernel
theorem q315 : q63 q142 :=
  q91 q97 q98 1000000 q142 [q143] q314 (q96 q313 q95)
def q316 : q31 q97 1000000 q141 [q142, q145, q148, q152, q157, q158, q166, q169, q170, q180, q181, q189, q190, q191] = true := by decide +kernel
theorem q317 : q63 q141 :=
  q91 q97 q98 1000000 q141 [q142, q145, q148, q152, q157, q158, q166, q169, q170, q180, q181, q189, q190, q191] q316 (q96 q315 (q96 q309 (q96 q303 (q96 q295 (q96 q285 (q96 q283 (q96 q267 (q96 q261 (q96 q259 (q96 q239 (q96 q237 (q96 q221 (q96 q219 (q96 q217 q95))))))))))))))
def q318 : q31 q97 1000000 q140 [] = true := by decide +kernel
theorem q319 : q63 q140 :=
  q91 q97 q98 1000000 q140 [] q318 q95
def q320 : q31 q97 1000000 q139 [] = true := by decide +kernel
theorem q321 : q63 q139 :=
  q91 q97 q98 1000000 q139 [] q320 q95
def q322 : q31 q97 1000000 q138 [q139] = true := by decide +kernel
theorem q323 : q63 q138 :=
  q91 q97 q98 1000000 q138 [q139] q322 (q96 q321 q95)
def q324 : q31 q97 1000000 q137 [] = true := by decide +kernel
theorem q325 : q63 q137 :=
  q91 q97 q98 1000000 q137 [] q324 q95
def q326 : q31 q97 1000000 q136 [q137] = true := by decide +kernel
theorem q327 : q63 q136 :=
  q91 q97 q98 1000000 q136 [q137] q326 (q96 q325 q95)
def q328 : q31 q97 1000000 q135 [] = true := by decide +kernel
theorem q329 : q63 q135 :=
  q91 q97 q98 1000000 q135 [] q328 q95
def q330 : q31 q97 1000000 q134 [q135, q136, q138] = true := by decide +kernel
theorem q331 : q63 q134 :=
  q91 q97 q98 1000000 q134 [q135, q136, q138] q330 (q96 q329 (q96 q327 (q96 q323 q95)))
def q332 : q31 q97 1000000 q133 [] = true := by decide +kernel
theorem q333 : q63 q133 :=
  q91 q97 q98 1000000 q133 [] q332 q95
def q334 : q31 q97 1000000 q132 [] = true := by decide +kernel
theorem q335 : q63 q132 :=
  q91 q97 q98 1000000 q132 [] q334 q95
def q336 : q31 q97 1000000 q131 [] = true := by decide +kernel
theorem q337 : q63 q131 :=
  q91 q97 q98 1000000 q131 [] q336 q95
def q338 : q31 q97 1000000 q130 [q131, q132] = true := by decide +kernel
theorem q339 : q63 q130 :=
  q91 q97 q98 1000000 q130 [q131, q132] q338 (q96 q337 (q96 q335 q95))
def q340 : q31 q97 1000000 q129 [] = true := by decide +kernel
theorem q341 : q63 q129 :=
  q91 q97 q98 1000000 q129 [] q340 q95
def q342 : q31 q97 1000000 q128 [q129] = true := by decide +kernel
theorem q343 : q63 q128 :=
  q91 q97 q98 1000000 q128 [q129] q342 (q96 q341 q95)
def q344 : q31 q97 1000000 q127 [] = true := by decide +kernel
theorem q345 : q63 q127 :=
  q91 q97 q98 1000000 q127 [] q344 q95
def q346 : q31 q97 1000000 q126 [q127, q128, q130] = true := by decide +kernel
theorem q347 : q63 q126 :=
  q91 q97 q98 1000000 q126 [q127, q128, q130] q346 (q96 q345 (q96 q343 (q96 q339 q95)))
def q348 : q31 q97 1000000 q125 [] = true := by decide +kernel
theorem q349 : q63 q125 :=
  q91 q97 q98 1000000 q125 [] q348 q95
def q350 : q31 q97 1000000 q124 [] = true := by decide +kernel
theorem q351 : q63 q124 :=
  q91 q97 q98 1000000 q124 [] q350 q95
def q352 : q31 q97 1000000 q123 [q124, q125] = true := by decide +kernel
theorem q353 : q63 q123 :=
  q91 q97 q98 1000000 q123 [q124, q125] q352 (q96 q351 (q96 q349 q95))
def q354 : q31 q97 1000000 q122 [] = true := by decide +kernel
theorem q355 : q63 q122 :=
  q91 q97 q98 1000000 q122 [] q354 q95
def q356 : q31 q97 1000000 q121 [] = true := by decide +kernel
theorem q357 : q63 q121 :=
  q91 q97 q98 1000000 q121 [] q356 q95
def q358 : q31 q97 1000000 q120 [] = true := by decide +kernel
theorem q359 : q63 q120 :=
  q91 q97 q98 1000000 q120 [] q358 q95
def q360 : q31 q97 1000000 q119 [] = true := by decide +kernel
theorem q361 : q63 q119 :=
  q91 q97 q98 1000000 q119 [] q360 q95
def q362 : q31 q97 1000000 q118 [] = true := by decide +kernel
theorem q363 : q63 q118 :=
  q91 q97 q98 1000000 q118 [] q362 q95
def q364 : q31 q97 1000000 q117 [q118] = true := by decide +kernel
theorem q365 : q63 q117 :=
  q91 q97 q98 1000000 q117 [q118] q364 (q96 q363 q95)
def q366 : q31 q97 1000000 q116 [] = true := by decide +kernel
theorem q367 : q63 q116 :=
  q91 q97 q98 1000000 q116 [] q366 q95
def q368 : q31 q97 1000000 q115 [] = true := by decide +kernel
theorem q369 : q63 q115 :=
  q91 q97 q98 1000000 q115 [] q368 q95
def q370 : q31 q97 1000000 q114 [q115] = true := by decide +kernel
theorem q371 : q63 q114 :=
  q91 q97 q98 1000000 q114 [q115] q370 (q96 q369 q95)
def q372 : q31 q97 1000000 q113 [] = true := by decide +kernel
theorem q373 : q63 q113 :=
  q91 q97 q98 1000000 q113 [] q372 q95
def q374 : q31 q97 1000000 q112 [q113] = true := by decide +kernel
theorem q375 : q63 q112 :=
  q91 q97 q98 1000000 q112 [q113] q374 (q96 q373 q95)
def q376 : q31 q97 1000000 q111 [q112, q114, q116, q117, q119] = true := by decide +kernel
theorem q377 : q63 q111 :=
  q91 q97 q98 1000000 q111 [q112, q114, q116, q117, q119] q376 (q96 q375 (q96 q371 (q96 q367 (q96 q365 (q96 q361 q95)))))
def q378 : q31 q97 1000000 q110 [q111, q120, q121, q122] = true := by decide +kernel
theorem q379 : q63 q110 :=
  q91 q97 q98 1000000 q110 [q111, q120, q121, q122] q378 (q96 q377 (q96 q359 (q96 q357 (q96 q355 q95))))

theorem q380 : q63 q109 :=
  q65 (p := 5503) (by decide) (by norm_num) (by decide +kernel)

theorem q381 : q63 q108 :=
  q65 (p := 5503) (by decide) (by norm_num) (by decide +kernel)

theorem q382 : q63 q107 :=
  q65 (p := 5503) (by decide) (by norm_num) (by decide +kernel)
def q383 : q31 q97 1000000 q106 [q107, q108, q109, q110, q123, q126, q133, q134, q140, q141, q194] = true := by decide +kernel
theorem q384 : q63 q106 :=
  q91 q97 q98 1000000 q106 [q107, q108, q109, q110, q123, q126, q133, q134, q140, q141, q194] q383 (q96 q382 (q96 q381 (q96 q380 (q96 q379 (q96 q353 (q96 q347 (q96 q333 (q96 q331 (q96 q319 (q96 q317 (q96 q211 q95)))))))))))
def q385 : q31 q97 1000000 q105 [q106] = true := by decide +kernel
theorem q386 : q63 q105 :=
  q91 q97 q98 1000000 q105 [q106] q385 (q96 q384 q95)

theorem q387 : q63 q104 :=
  q65 (p := 73) (by decide) (by norm_num) (by decide +kernel)
def q388 : q31 q97 1000000 q103 [q104, q105, q195, q196, q197] = true := by decide +kernel
theorem q389 : q63 q103 :=
  q91 q97 q98 1000000 q103 [q104, q105, q195, q196, q197] q388 (q96 q387 (q96 q386 (q96 q209 (q96 q208 (q96 q207 q95)))))
def q390 : q31 q97 1000000 q102 [q103, q198, q199, q200, q201] = true := by decide +kernel
theorem q391 : q63 q102 :=
  q91 q97 q98 1000000 q102 [q103, q198, q199, q200, q201] q390 (q96 q389 (q96 q205 (q96 q204 (q96 q203 (q96 q202 q95)))))

theorem q392 : q63 q101 :=
  q65 (p := 17) (by decide) (by norm_num) (by decide +kernel)
def q393 : q31 q97 1000000 q100 [q101, q102] = true := by decide +kernel
theorem q394 : q63 q100 :=
  q91 q97 q98 1000000 q100 [q101, q102] q393 (q96 q392 (q96 q391 q95))
def q395 : q31 q97 1000000 q99 [q100] = true := by decide +kernel
theorem q396 : q63 q99 :=
  q91 q97 q98 1000000 q99 [q100] q395 (q96 q394 q95)

end Specified1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R3_H1_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n h hi he hd no17 base _ p37 p43 no73 p367 no5503
  by_contra hlt
  have hneed : ∀ z ∈ Specified1052.q0, Nat.Prime z ∧ z ≠ 2 ∧ z ≠ 3 ∧ z ∣ n := by
    intro z hz
    simp only [Specified1052.q0, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by decide, by decide, ?_⟩ <;> first | assumption | exact base _ (by decide)
  have hban : ∀ z ∈ Specified1052.q1, ¬ z ∣ n := by
    intro z hz
    simp only [Specified1052.q1, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  obtain ⟨P, q, hc⟩ := Specified1052.q93 h hi he hd (by omega) hneed hban
  exact Specified1052.q396 P q hc {31, 61} (Specified1052.q94 hc)
