import OMAReductions.R_oeis_a343419_R1

-- Step oeis-a343419.R1.H2 of reduction oeis-a343419.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a343419.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a343419, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a343419).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# A343419: A doubling bound for signed difference sets of permutations

Credit: @1-LuoChen. Constructed with OpenAI agents.
The necessary fingerprint conditions also occur in the earlier R2.H1 work.

The proof uses an exact two-colour closure criterion, followed by a
partition by the last monochromatic block. The odd arithmetic window is
verified by a proved packed natural-number calculation in the kernel.
-/

/- Base -/
noncomputable section
open scoped Classical
open Finset

namespace FP343

abbrev FP := Bool → Finset ℕ

def Force (C : FP) (b : Bool) (k : ℕ) : Prop :=
  ∃ x ∈ C b, ∃ y ∈ C b, ∃ z, (z = 0 ∨ z ∈ C (!b)) ∧ z < x ∧ z < y ∧ x + y = k + z

structure Valid (M : ℕ) (C : FP) : Prop where
  ran : ∀ b, C b ⊆ Icc 1 M
  sep : ∀ b, ∀ x ∈ C b, x ∉ C (!b)
  cls : ∀ b k, k ≤ M → Force C b k → k ∈ C b

def Full (M : ℕ) (C : FP) : Prop := Valid M C ∧ ∃ b, M ∈ C b

def prefs (M : ℕ) : Finset FP :=
  (Fintype.piFinset fun _ : Bool => (Icc 1 M).powerset).filter (Valid M)

def fulls (M : ℕ) : Finset FP := (prefs M).filter (fun C => ∃ b, M ∈ C b)

@[simp] theorem mem_prefs {M : ℕ} {C : FP} : C ∈ prefs M ↔ Valid M C := by
  simp only [prefs, mem_filter, Fintype.mem_piFinset, mem_powerset]
  exact ⟨And.right, fun h => ⟨h.ran,h⟩⟩

@[simp] theorem mem_fulls {M : ℕ} {C : FP} : C ∈ fulls M ↔ Full M C := by
  simp only [fulls, mem_filter, mem_prefs, Full]

def Rep (N : ℕ) (C : FP) (P : ℕ → ℕ) : Prop :=
  Set.InjOn P (Set.Iic N) ∧
    ∀ d, 1 ≤ d → d ≤ N →
    (d ∈ C true ↔ ∀ x, x+d ≤ N → P x < P (x+d)) ∧
    (d ∈ C false ↔ ∀ x, x+d ≤ N → P (x+d) < P x)

def cut (k : ℕ) (C : FP) : FP := fun b => (C b).filter (· ≤ k)

def exts (N M : ℕ) (C : FP) : Finset FP :=
  (fulls M).filter (fun W => cut (N-2) W = C)

def charge (N : ℕ) (C : FP) : ℤ :=
  ((exts N N C).card : ℤ) - 2 * (exts N (N-1) C).card

def tails (L : ℕ) (D F : Finset ℕ) : Finset (Finset ℕ) :=
  (Icc 1 (L-2)).powerset.filter fun T =>
    T.Nonempty ∧ F ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ D, x+y+c ≤ L-2 → x+y+c ∈ T

def Hit (D T : Finset ℕ) (k : ℕ) : Prop :=
  ∃ x ∈ T, ∃ y ∈ T, ∃ c ∈ D, x+y+c = k

def weight (L : ℕ) (D T : Finset ℕ) : ℤ :=
  if Hit D T (L-1) then
    if Hit D T L ∨ 1 ∈ T then -1 else 0
  else
    2 - (if L-2 ∈ T then 1 else 0) - (if Hit D T L ∨ 1 ∈ T then 3 else 0)

end FP343
end

/- Bridge -/
noncomputable section
open scoped Classical
open Finset
namespace FP343

def ds (n : ℕ) (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p => p.1 ≤ p.2)).image
    fun p => ((σ p.1 : ℕ) : ℤ) - ((σ p.2 : ℕ) : ℤ)

def fam (n : ℕ) : Finset (Finset ℤ) :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).image (ds n)


def BCode (N : ℕ) (S : Finset ℤ) : FP :=
  fun b => (Icc 1 N).filter fun d => (if b then (d:ℤ) else -(d:ℤ)) ∉ S

private def Obeys {N : ℕ} (P : ℕ → ℕ) (σ : Equiv.Perm (Fin (N+1))) : Prop :=
  ∀ i j, i ≤ j ↔ P (σ i).val ≤ P (σ j).val

private theorem order_perm (N : ℕ) (P : ℕ → ℕ) (hP : Set.InjOn P (Set.Iic N)) :
    ∃ σ : Equiv.Perm (Fin (N+1)), Obeys P σ := by
  let A (i : Fin (N+1)) := univ.filter (fun j : Fin (N+1) => P j.val < P i.val)
  have hA (i : Fin (N+1)) : (A i).card < N+1 := by
    have h : A i ⊂ univ := by
      refine ssubset_def.mpr ⟨subset_univ _, fun h => ?_⟩
      have hi := h (mem_univ i)
      simp [A] at hi
    simpa using card_lt_card h
  let f (i : Fin (N+1)) : Fin (N+1) := ⟨(A i).card,hA i⟩
  have hlt (i j : Fin (N+1)) (h : P i.val < P j.val) : f i < f j := by
    change (A i).card < (A j).card
    apply card_lt_card
    refine ssubset_def.mpr ⟨fun x hx => ?_,fun h' => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hx).2 h⟩
    · have hi := h' (show i ∈ A j from mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [A] at hi
  have hf : Function.Injective f := by
    intro i j h
    have hi : i.val ∈ Set.Iic N := Set.mem_Iic.mpr (by omega)
    have hj : j.val ∈ Set.Iic N := Set.mem_Iic.mpr (by omega)
    rcases lt_trichotomy (P i.val) (P j.val) with hl | he | hg
    · exact ((hlt i j hl).ne h).elim
    · exact Fin.ext (hP hi hj he)
    · exact ((hlt j i hg).ne h.symm).elim
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have he (i j : Fin (N+1)) : e i ≤ e j ↔ P i.val ≤ P j.val := by
    change f i ≤ f j ↔ _
    constructor
    · exact fun h => le_of_not_gt fun hg => (hlt j i hg).not_ge h
    · intro h
      rcases h.eq_or_lt with he|hl
      · have := hP (show i.val ∈ Set.Iic N from Set.mem_Iic.mpr (by omega))
            (show j.val ∈ Set.Iic N from Set.mem_Iic.mpr (by omega)) he
        rw [Fin.ext this]
      · exact (hlt i j hl).le
  refine ⟨e.symm, fun i j => ?_⟩
  simpa only [Equiv.apply_symm_apply] using he (e.symm i) (e.symm j)

private theorem perm_order {N : ℕ} (σ : Equiv.Perm (Fin (N+1))) :
    ∃ P : ℕ → ℕ, Set.InjOn P (Set.Iic N) ∧ Obeys P σ := by
  let P (x : ℕ) := if h : x < N+1 then (σ.symm ⟨x,h⟩).val else 0
  have hP (i : Fin (N+1)) : P i.val = (σ.symm i).val := by unfold P; rw [dif_pos i.isLt]
  refine ⟨P,?_,?_⟩
  · intro x hx y hy he
    simp only [Set.mem_Iic] at hx hy
    have e : (σ.symm ⟨x,by omega⟩).val = (σ.symm ⟨y,by omega⟩).val := by
      rw [← hP,← hP]; exact he
    exact congrArg Fin.val (σ.symm.injective (Fin.ext e))
  · intro i j
    rw [hP,hP,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact Iff.rfl

private theorem ds_iff {N : ℕ} {P : ℕ → ℕ} {σ : Equiv.Perm (Fin (N+1))}
    (h : Obeys P σ) (d : ℤ) :
    d ∈ ds (N+1) σ ↔ ∃ x ≤ N, ∃ y ≤ N, P x ≤ P y ∧ (x:ℤ) - (y:ℤ) = d := by
  constructor
  · intro hd
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp hd
    exact ⟨(σ i).val,by omega,(σ j).val,by omega,(h i j).mp (mem_filter.mp hij).2,he⟩
  · rintro ⟨x,hx,y,hy,hxy,he⟩
    let i : Fin (N+1) := ⟨x,by omega⟩
    let j : Fin (N+1) := ⟨y,by omega⟩
    refine mem_image.mpr ⟨(σ.symm i,σ.symm j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · apply (h _ _).mpr
      simpa only [Equiv.apply_symm_apply] using (show P i.val ≤ P j.val from hxy)
    · simpa only [Equiv.apply_symm_apply] using (show (i.val:ℤ) - (j.val:ℤ) = d from he)

private theorem bcode_rep {N : ℕ} {P : ℕ → ℕ} {σ : Equiv.Perm (Fin (N+1))}
    (hinj : Set.InjOn P (Set.Iic N)) (h : Obeys P σ) : Rep N (BCode N (ds (N+1) σ)) P := by
  refine ⟨hinj,fun d hd hn => ?_⟩
  simp only [BCode, mem_filter, mem_Icc, hd, hn, true_and, Bool.false_eq_true, if_false,
    if_true, ds_iff h]
  constructor
  · constructor
    · intro he x hx
      exact lt_of_not_ge (fun hg => he ⟨x+d,hx,x,by omega,hg,by omega⟩)
    · rintro hp ⟨x,hx,y,hy,hxy,he⟩
      have eq : y+d=x := by omega
      have hh := hp y (by omega)
      rw [eq] at hh
      exact hh.not_ge hxy
  · constructor
    · intro he x hx
      exact lt_of_not_ge (fun hg => he ⟨x,by omega,x+d,hx,hg,by omega⟩)
    · rintro hp ⟨x,hx,y,hy,hxy,he⟩
      have eq : x+d=y := by omega
      have hh := hp x (by omega)
      rw [eq] at hh
      exact hh.not_ge hxy

private theorem bcode_ran (N : ℕ) (S : Finset ℤ) (b : Bool) :
    BCode N S b ⊆ Icc 1 N := filter_subset _ _

private theorem bcode_inj (N : ℕ) :
    Set.InjOn (BCode N) ↑(fam (N+1)) := by
  have step {S T : Finset ℤ} (hs : S ∈ fam (N+1)) (ht : T ∈ fam (N+1))
      (he : BCode N S = BCode N T) : S ⊆ T := by
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hs
    obtain ⟨τ,_,rfl⟩ := mem_image.mp ht
    obtain ⟨P,_,hP⟩ := perm_order σ
    obtain ⟨Q,_,hQ⟩ := perm_order τ
    intro d hd
    obtain ⟨x,hx,y,hy,hxy,heq⟩ := (ds_iff hP d).mp hd
    rcases lt_trichotomy x y with hl|hz|hg
    · by_contra h
      have hx' : -(↑(y-x):ℤ) = d := by omega
      have hm : y-x ∈ BCode N (ds (N+1) τ) false := by
        simp only [BCode, mem_filter, mem_Icc, Bool.false_eq_true, if_false, hx']
        exact ⟨⟨by omega,by omega⟩,h⟩
      rw [← he] at hm
      exact (mem_filter.mp hm).2 (by simpa only [Bool.false_eq_true, if_false, hx'] using hd)
    · exact (ds_iff hQ d).mpr ⟨0,Nat.zero_le _,0,Nat.zero_le _,le_rfl,by omega⟩
    · by_contra h
      have hx' : (↑(x-y):ℤ) = d := by omega
      have hm : x-y ∈ BCode N (ds (N+1) τ) true := by
        simp only [BCode, mem_filter, mem_Icc, if_true, hx']
        exact ⟨⟨by omega,by omega⟩,h⟩
      rw [← he] at hm
      exact (mem_filter.mp hm).2 (by simpa only [if_true, hx'] using hd)
  exact fun _ hs _ ht he => Subset.antisymm (step hs ht he) (step ht hs he.symm)

private def Forward (P : ℕ → ℕ) (b : Bool) (x y : ℕ) : Prop :=
  if b then P x < P y else P y < P x

private theorem forward_of_rep {N d : ℕ} {C : FP} {P : ℕ → ℕ} (h : Rep N C P)
    (b : Bool) (hd : 1 ≤ d) (hn : d ≤ N) :
    d ∈ C b ↔ ∀ x, x+d ≤ N → Forward P b x (x+d) := by
  cases b
  · exact (h.2 d hd hn).2
  · exact (h.2 d hd hn).1

private theorem full_of_rep {N : ℕ} {C : FP} {P : ℕ → ℕ} (hN : 1 ≤ N)
    (cran : ∀ b, C b ⊆ Icc 1 N) (h : Rep N C P) : Full N C := by
  have step (b : Bool) {d : ℕ} (hd : d ∈ C b) (x : ℕ) (hx : x+d ≤ N) :
      Forward P b x (x+d) :=
    let ⟨hl,hr⟩ := mem_Icc.mp (cran b hd)
    (forward_of_rep h b hl hr).mp hd x hx
  refine ⟨⟨cran,?_,?_⟩,?_⟩
  · intro b x hx hy
    have h1 := step b hx 0 (by have := mem_Icc.mp (cran b hx); omega)
    have h2 := step (!b) hy 0 (by have := mem_Icc.mp (cran b hx); omega)
    cases b <;> simp [Forward] at h1 h2 <;> omega
  · rintro b k hk ⟨x,hx,y,hy,z,hz,hzx,hzy,he⟩
    apply (forward_of_rep h b (by omega) hk).mpr
    intro i hi
    have h1 := step b hx i (by omega)
    have h2 := step b hy (i+x-z) (by omega)
    rw [show i+x-z+y=i+k by omega] at h2
    rcases hz with rfl|hz
    · cases b <;> simp [Forward] at h1 h2 ⊢ <;> omega
    · have h3 := step (!b) hz (i+x-z) (by omega)
      rw [show i+x-z+z=i+x by omega] at h3
      cases b <;> simp [Forward] at h1 h2 h3 ⊢ <;> omega
  · have hne : P 0 ≠ P N := by
      intro he
      have := h.1 (show 0 ∈ Set.Iic N from Set.mem_Iic.mpr (by omega))
        (show N ∈ Set.Iic N from Set.mem_Iic.mpr (by omega)) he
      omega
    rcases hne.lt_or_gt with hp|hp
    · refine ⟨true,(h.2 N hN le_rfl).1.mpr fun x hx => ?_⟩
      rw [show x=0 by omega,zero_add]; exact hp
    · refine ⟨false,(h.2 N hN le_rfl).2.mpr fun x hx => ?_⟩
      rw [show x=0 by omega,zero_add]; exact hp

private theorem rep_unique {N : ℕ} {C R : FP} {P : ℕ → ℕ}
    (hc : ∀ b, C b ⊆ Icc 1 N) (hr : ∀ b, R b ⊆ Icc 1 N)
    (h : Rep N C P) (g : Rep N R P) : C = R := by
  funext b
  ext d
  by_cases hd : d ∈ Icc 1 N
  · obtain ⟨hl,hu⟩ := mem_Icc.mp hd
    rw [forward_of_rep h b hl hu,forward_of_rep g b hl hu]
  · exact iff_of_false (fun h' => hd (hc b h')) (fun h' => hd (hr b h'))

theorem fam_fulls (N : ℕ) (hN : 1 ≤ N)
    (realize : ∀ C, Full N C → ∃ P, Rep N C P) :
    (fam (N+1)).card = (fulls N).card := by
  apply card_bij (fun S _ => BCode N S)
  · intro S hs
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hs
    obtain ⟨P,hinj,h⟩ := perm_order σ
    exact mem_fulls.mpr (full_of_rep hN (bcode_ran _ _) (bcode_rep hinj h))
  · exact fun _ hs _ ht he => bcode_inj N hs ht he
  · intro C hc
    have hC := mem_fulls.mp hc
    obtain ⟨P,hP⟩ := realize C hC
    obtain ⟨σ,hσ⟩ := order_perm N P hP.1
    refine ⟨ds (N+1) σ,mem_image.mpr ⟨σ,mem_univ _,rfl⟩,?_⟩
    exact rep_unique (bcode_ran _ _) hC.1.ran (bcode_rep hP.1 hσ) hP

theorem bridge
    (realize : ∀ N, 1 ≤ N → ∀ C, Full N C → ∃ P, Rep N C P)
    (bound : ∀ N, 3 ≤ N → (fulls N).card ≤ 2 * (fulls (N-1)).card) :
    ∀ n, 1 ≤ n → (fam n).card ≤ 2 * (fam (n-1)).card := by
  intro n hn
  by_cases hs : n ≤ 3
  · have h : n=1 ∨ n=2 ∨ n=3 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  · let N := n-1
    have he : n=N+1 := by omega
    have hN : 3 ≤ N := by omega
    have h1 := fam_fulls N (by omega) (realize N (by omega))
    have h2 := fam_fulls (N-1) (by omega) (realize (N-1) (by omega))
    rw [← he] at h1
    rw [show N-1+1=n-1 by omega] at h2
    rw [h1,h2]
    exact bound N hN

end FP343
end

/- Walk -/
noncomputable section
open scoped Classical
open Finset

namespace FP343

variable {N : ℕ} {C : FP} {b : Bool} {x y u v w a c d n : ℕ}

theorem Valid.pos (h : Valid N C) {g : ℕ} (hg : g ∈ C b) : 1 ≤ g :=
  (mem_Icc.mp (h.ran b hg)).1

theorem Valid.diff (h : Valid N C) (ha : a ∈ C b) (hc : c ∈ C (!b)) : a ≠ c :=
  fun e => h.sep b a ha (e.symm ▸ hc)

theorem Valid.add (h : Valid N C) (ha : a ∈ C b) (hc : c ∈ C b)
    (hs : a+c ≤ N) : a+c ∈ C b :=
  h.cls b _ hs ⟨a,ha,c,hc,0,Or.inl rfl,h.pos ha,h.pos hc,rfl⟩

theorem Valid.valley (h : Valid N C) (ha : a ∈ C b) (hc : c ∈ C (!b))
    (hd : d ∈ C b) (hca : c < a) (hcd : c < d) (hs : a+d-c ≤ N) :
    a+d-c ∈ C b :=
  h.cls b _ hs ⟨a,ha,d,hd,c,Or.inr hc,hca,hcd,by omega⟩

def coord (N : ℕ) (b : Bool) (x : ℕ) := if b then x else N-x

theorem coord_bd (b : Bool) (hx : x ≤ N) : coord N b x ≤ N := by
  cases b <;> simp [coord,hx]

theorem coord_inv (b : Bool) (hx : x ≤ N) : coord N b (coord N b x) = x := by
  cases b <;> simp [coord]
  omega

theorem coord_sum (b : Bool) (hx : x ≤ N) : coord N (!b) x + coord N b x = N := by
  cases b <;> simp [coord] <;> omega

def Arc (N : ℕ) (C : FP) (x y : ℕ) : Prop :=
  x ≤ N ∧ y ≤ N ∧ ∃ b, ∃ a ∈ C b, coord N b y = coord N b x + a

inductive Path (N : ℕ) (C : FP) : ℕ → ℕ → ℕ → Prop
  | done {x : ℕ} : x ≤ N → Path N C 0 x x
  | step {x u y l : ℕ} : Arc N C x u → Path N C l u y → Path N C (l+1) x y

theorem Path.src (h : Path N C n x y) : x ≤ N := by
  cases h with
  | done h => exact h
  | step e _ => exact e.1

theorem Path.dst (h : Path N C n x y) : y ≤ N := by
  induction h with
  | done h => exact h
  | step _ _ ih => exact ih

theorem Path.append {m : ℕ} (p : Path N C n x u) (q : Path N C m u y) :
    Path N C (m+n) x y := by
  induction p with
  | done _ => exact q
  | step e _ ih => exact .step e (ih q)

def Reaches (N : ℕ) (C : FP) (x y : ℕ) := ∃ n, Path N C (n+1) x y

theorem Arc.reaches (e : Arc N C x y) : Reaches N C x y :=
  ⟨0,.step e (.done e.2.1)⟩

theorem Reaches.trans (p : Reaches N C x u) (q : Reaches N C u y) :
    Reaches N C x y := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,g⟩ := q
  exact ⟨m+1+n,h.append g⟩

theorem Reaches.src (h : Reaches N C x y) : x ≤ N := by
  obtain ⟨_,h⟩ := h; exact h.src

theorem Reaches.dst (h : Reaches N C x y) : y ≤ N := by
  obtain ⟨_,h⟩ := h; exact h.dst

def Short (N : ℕ) (C : FP) (n x y : ℕ) := ∀ m, Path N C (m+1) x y → n ≤ m

theorem Reaches.short (h : Reaches N C x y) :
    ∃ n, Path N C (n+1) x y ∧ Short N C n x y :=
  ⟨Nat.find h,Nat.find_spec h,fun _ g => Nat.find_min' h g⟩

theorem Short.tail (h : Short N C (n+1) x y) (e : Arc N C x u) :
    Short N C n u y := by
  intro m g
  exact Nat.le_of_succ_le_succ (h (m+1) (.step e g))

theorem Short.flip (h : Short N C (n+1) x y) (hv : Valid N C)
    (hx : x ≤ N) (ha : a ∈ C b) (he : coord N b u = coord N b x + a)
    (f : Arc N C u v) (p : Path N C n v y) :
    ∃ c ∈ C (!b), coord N (!b) v = coord N (!b) u + c := by
  obtain ⟨hu,hv',b',c,hc,hf⟩ := f
  by_cases hb : b' = b
  · subst b'
    have hs : a+c ≤ N := by have := coord_bd b hv'; omega
    have ee : Arc N C x v := ⟨hx,hv',b,a+c,hv.add ha hc hs,by omega⟩
    have := h n (.step ee p)
    omega
  · have : b' = !b := by cases b <;> cases b' <;> simp_all
    subst b'; exact ⟨c,hc,hf⟩

theorem Short.fall (h : Short N C (n+2) x y) (hv : Valid N C)
    (hx : x ≤ N) (hu : u ≤ N) (hv' : v ≤ N) (hw : w ≤ N)
    (ha : a ∈ C b) (hc : c ∈ C (!b)) (hd : d ∈ C b)
    (he : coord N b u = coord N b x + a)
    (hf : coord N (!b) v = coord N (!b) u + c)
    (hg : coord N b w = coord N b v + d)
    (hca : c < a) (p : Path N C n w y) : d < c := by
  by_contra h'
  have h1 := coord_sum b hu
  have h2 := coord_sum b hv'
  have h3 := coord_bd b hw
  have hcd : c < d := by have := hv.diff hd hc; omega
  have he' : Arc N C x w :=
    ⟨hx,hw,b,a+d-c,hv.valley ha hc hd hca hcd (by omega),by omega⟩
  have := h n (.step he' p)
  omega

theorem Short.bracket (h : Short N C (n+1) x y) (hv : Valid N C)
    (hx : x ≤ N) (hu : u ≤ N) (ha : a ∈ C b) (hc : c ∈ C (!b))
    (he : coord N b u = coord N b x + a)
    (hf : coord N (!b) v = coord N (!b) u + c)
    (hca : c < a) (p : Path N C n v y) :
    coord N b v ≤ coord N b y ∧ coord N b y < coord N b u := by
  induction n generalizing x u v b a c with
  | zero =>
    cases p with
    | done hy =>
      have := coord_sum b hu
      have := coord_sum b hy
      have := hv.pos hc
      omega
  | succ n ih =>
    cases p with
    | @step _ w _ _ g t =>
      have hv' := g.1
      have hw := g.2.1
      have hy := t.dst
      have ht := h.tail (show Arc N C x u from ⟨hx,hu,b,a,ha,he⟩)
      obtain ⟨d,hd,hg⟩ := ht.flip hv hu hc hf g t
      simp only [Bool.not_not] at hd hg
      have hdc := h.fall hv hx hu hv' hw ha hc hd he hf hg hca t
      have hh := ih ht hu hv' hc (by simpa using hd : d ∈ C (!(!b))) hf
        (by simpa using hg) hdc t
      have := coord_sum b hv'
      have := coord_sum b hu
      have := coord_sum b hw
      have := coord_sum b hy
      omega

theorem no_cycle (hv : Valid N C) (x : ℕ) : ¬Reaches N C x x := by
  intro h
  have hex : ∃ z, Reaches N C z z := ⟨x,h⟩
  let z := Nat.find hex
  have hz : Reaches N C z z := Nat.find_spec hex
  obtain ⟨n,hp,hs⟩ := hz.short
  cases hp with
  | @step _ u _ _ e t =>
    obtain ⟨hzn,hu,b,a,ha,he⟩ := e
    have heu : Arc N C z u := ⟨hzn,hu,b,a,ha,he⟩
    have hzu : z ≤ u := Nat.find_min' hex ⟨n,by
      have hh := t.append (Path.step heu (Path.done hu))
      rw [show 1+n=n+1 by omega] at hh
      exact hh⟩
    have hb : b = true := by
      cases b
      · simp [coord] at he; have := hv.pos ha; omega
      · rfl
    subst b
    cases t with
    | done _ => have := hv.pos ha; omega
    | @step _ v _ m f g =>
      obtain ⟨c,hc,hf⟩ := hs.flip hv hzn ha he f g
      have hzv : z ≤ v := Nat.find_min' hex ⟨m+1,by
        have hh := g.append (Path.step heu (Path.step f (Path.done f.2.1)))
        rw [show 2+m=m+1+1 by omega] at hh
        exact hh⟩
      have hv' := f.2.1
      have hca : c < a := by
        have := hv.diff ha hc
        simp [coord] at he hf
        omega
      have hh := hs.bracket hv hzn hu ha hc he hf hca g
      simp [coord] at he hf hh
      omega

end FP343
end

/- Rank -/
noncomputable section
open scoped Classical
open Finset

namespace FP343

variable {N x y z r : ℕ} {C : FP} {f : ℕ → ℕ}

def Pre (N : ℕ) (C : FP) (x y : ℕ) : Prop := x=y ∨ Reaches N C x y

theorem Pre.trans (h : Pre N C x y) (g : Pre N C y z) : Pre N C x z := by
  rcases h with rfl|h
  · exact g
  rcases g with rfl|g
  · exact Or.inr h
  exact Or.inr (h.trans g)

def route (f : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => f (route f r n)

def OnChain (f : ℕ → ℕ) (r x : ℕ) : Prop := ∃ n, route f r n = x

theorem OnChain.start (f : ℕ → ℕ) (r : ℕ) : OnChain f r r := ⟨0,rfl⟩

theorem OnChain.move (h : OnChain f r x) : OnChain f r (f x) := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n+1,rfl⟩

theorem OnChain.compare (h : OnChain f r x) (g : OnChain f r y)
    (hf : ∀ u, Pre N C u (f u)) : Pre N C x y ∨ Pre N C y x := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  have step (i j : ℕ) (hij : i ≤ j) : Pre N C (route f r i) (route f r j) := by
    induction j, hij using Nat.le_induction with
    | base => exact Or.inl rfl
    | succ j _ ih => exact ih.trans (hf _)
  rcases le_total i j with h|h
  · exact Or.inl (step i j h)
  · exact Or.inr (step j i h)

structure ChainOrder (N : ℕ) (C : FP) (f : ℕ → ℕ) (r : ℕ) (P : ℕ → ℕ) : Prop where
  inj : Set.InjOn P (Set.Iic N)
  mono : ∀ {x y}, Reaches N C x y → P x < P y
  spec : ∀ {x y}, OnChain f r x → x ≤ N → y ≤ N → P x < P y → Reaches N C x y

private theorem code_lt {a b u v : ℕ} (hu : u ≤ N+1) (hab : a < b) :
    a * (N+2) + u < b * (N+2) + v := by
  have hh := Nat.mul_le_mul_right (N+2) (show a+1 ≤ b from hab)
  rw [Nat.succ_mul] at hh
  omega

theorem chain_order (hv : Valid N C) (f : ℕ → ℕ) (r : ℕ) (hf : ∀ u, Pre N C u (f u)) :
    ∃ P : ℕ → ℕ, ChainOrder N C f r P := by
  let A (u : ℕ) := (range (N+1)).filter (fun i => Pre N C i u)
  let B (u : ℕ) := (A u).filter (OnChain f r)
  have own (u : ℕ) (hu : u ≤ N) : u ∈ A u :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩
  have bound (u : ℕ) : (A u).card ≤ N+1 := by
    simpa using (card_le_card (show A u ⊆ range (N+1) from filter_subset _ _))
  let aux (u : ℕ) := (B u).card * (N+2) + (A u).card
  let P (u : ℕ) := aux u * (N+2) + u
  have lt {u v : ℕ} (hu : u ≤ N) (h : aux u < aux v) : P u < P v :=
    code_lt (by omega) h
  refine ⟨P,?_,?_,?_⟩
  · intro x hx y hy he
    simp only [Set.mem_Iic] at hx hy
    rcases lt_trichotomy (aux x) (aux y) with h|h|h
    · exact ((lt hx h).ne he).elim
    · unfold P at he; rw [h] at he; omega
    · exact ((lt hy h).ne he.symm).elim
  · intro x y h
    have sub : A x ⊆ A y := by
      intro i hi
      have hh := mem_filter.mp hi
      exact mem_filter.mpr ⟨hh.1,hh.2.trans (Or.inr h)⟩
    have hs : A x ⊂ A y := by
      refine ssubset_def.mpr ⟨sub,fun ha => ?_⟩
      have hh := (mem_filter.mp (ha (own y h.dst))).2
      rcases hh with rfl|g
      · exact no_cycle hv _ h
      · exact no_cycle hv _ (h.trans g)
    have hb : B x ⊆ B y := filter_subset_filter _ sub
    have ha := card_lt_card hs
    have hm := Nat.mul_le_mul_right (N+2) (card_le_card hb)
    exact lt h.src (by unfold aux; omega)
  · intro x y hxc hx hy h
    by_contra he
    have hne : ¬Pre N C x y := by
      rintro (rfl|hh)
      · exact lt_irrefl _ h
      · exact he hh
    have hb : B y ⊂ B x := by
      refine ssubset_def.mpr ⟨?_,?_⟩
      · intro i hi
        obtain ⟨hiy,hic⟩ := mem_filter.mp hi
        obtain ⟨hir,hp⟩ := mem_filter.mp hiy
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hir,?_⟩,hic⟩
        rcases hic.compare hxc hf with u|u
        · exact u
        · exact (hne (u.trans hp)).elim
      · intro h'
        have hxB : x ∈ B x := mem_filter.mpr ⟨own x hx,hxc⟩
        exact hne (mem_filter.mp (mem_filter.mp (h' hxB)).1).2
    have h' : aux y < aux x := code_lt (bound _) (card_lt_card hb)
    exact (lt hy h').not_ge h.le

end FP343
end

/- Guard -/
noncomputable section
open scoped Classical
open Finset

namespace FP343
variable {N x y u v a c d : ℕ} {C : FP} {b : Bool}

structure Guard (N : ℕ) (C : FP) (b : Bool) (x : ℕ) : Prop where
  bd : x ≤ N
  stop : ∀ t ∈ C (!b), coord N b x < t
  down : ∀ i ∈ C b, coord N b x + i ≤ N →
    ∀ j ∈ C (!b), j ≤ coord N b x + i → j < i

structure Peak (N : ℕ) (C : FP) (b : Bool) (x y a : ℕ) : Prop where
  src : x ≤ N
  dst : y ≤ N
  mem : a ∈ C b
  disp : coord N b y = coord N b x + a
  top : ∀ i ∈ C b, coord N b x + i ≤ N → i ≤ a

theorem Peak.arc (e : Peak N C b x y a) : Arc N C x y :=
  ⟨e.src,e.dst,b,a,e.mem,e.disp⟩

theorem guard_start (h : Valid N C) (b : Bool) : Guard N C b (coord N b 0) := by
  have h0 := coord_inv b (Nat.zero_le N)
  refine ⟨coord_bd b (Nat.zero_le N),fun t ht => ?_,fun i hi _ j hj hj' => ?_⟩
  · have := h.pos ht; omega
  · have := h.diff hi hj; omega

theorem Guard.turn (g : Guard N C b x) (h : Valid N C)
    (e : Peak N C b x y a) : Guard N C (!b) y := by
  have hy := coord_sum b e.dst
  have he := e.disp
  have ha := e.mem
  refine ⟨e.dst,?_,?_⟩
  · intro t ht
    simp only [Bool.not_not] at ht
    by_contra h'
    have hh := e.top (a+t) (h.add ha ht (by omega)) (by omega)
    have := h.pos ht
    omega
  · intro i hi hi' j hj hj'
    simp only [Bool.not_not] at hj
    have hia := g.down a ha (by omega) i hi (by omega)
    by_contra hn
    have hij : i < j := by have := h.diff hj hi; omega
    have hh := e.top (a+j-i) (h.valley ha hi hj hia hij (by omega)) (by omega)
    omega

theorem Guard.direction (g : Guard N C b x) {b' : Bool} (hy : y ≤ N)
    (ha : a ∈ C b') (he : coord N b' y = coord N b' x + a) : b'=b := by
  by_contra hn
  have h : b' = !b := by cases b <;> cases b' <;> simp_all
  subst b'
  have := g.stop a ha
  have := coord_sum b g.bd
  have := coord_bd (!b) hy
  omega

def advance (N : ℕ) (C : FP) (x : ℕ) : ℕ :=
  if h : ∃ y, ∃ b a, Peak N C b x y a then Classical.choose h else x

theorem pre_advance (N : ℕ) (C : FP) (x : ℕ) : Pre N C x (advance N C x) := by
  unfold advance
  split
  · rename_i h
    obtain ⟨b,a,hp⟩ := Classical.choose_spec h
    exact Or.inr hp.arc.reaches
  · exact Or.inl rfl

theorem Guard.peak (g : Guard N C b x) (ha : a ∈ C b) (hax : coord N b x+a ≤ N) :
    ∃ i, Peak N C b x (advance N C x) i := by
  have hex : ∃ y, ∃ b' a', Peak N C b' x y a' := by
    let S := (C b).filter fun i => coord N b x + i ≤ N
    have hn : S.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hax⟩⟩
    let i := S.max' hn
    have hi : i ∈ S := S.max'_mem hn
    have hi' := mem_filter.mp hi
    refine ⟨coord N b (coord N b x+i),b,i,g.bd,coord_bd b hi'.2,hi'.1,
      coord_inv b hi'.2,?_⟩
    exact fun j hj hj' => S.le_max' _ (mem_filter.mpr ⟨hj,hj'⟩)
  unfold advance
  rw [dif_pos hex]
  obtain ⟨b',i,hp⟩ := Classical.choose_spec hex
  have := g.direction hp.dst hp.mem hp.disp
  subst b'
  exact ⟨i,hp⟩

theorem chain_root (h : Valid N C) (hb : N ∈ C b) (b' : Bool) :
    OnChain (advance N C) (coord N b 0) (coord N b' 0) := by
  by_cases he : b'=b
  · subst b'; exact OnChain.start _ _
  have g := guard_start h b
  have h0 := coord_inv b (Nat.zero_le N)
  obtain ⟨a,e⟩ := g.peak hb (by omega)
  have ha := e.top N hb (by omega)
  have hy := e.dst
  have hf := e.disp
  have h' : b' = !b := by cases b <;> cases b' <;> simp_all
  subst b'
  have hEq : advance N C (coord N b 0) = coord N (!b) 0 := by
    cases b <;> simp [coord] at hf hy ⊢ <;> omega
  rw [← hEq]
  exact (OnChain.start _ _).move

end FP343
end

/- Realize -/
noncomputable section
open scoped Classical
open Finset

namespace FP343

variable {N x y u v a c d r : ℕ} {C : FP} {b : Bool} {P : ℕ → ℕ}

theorem Guard.miss (g : Guard N C b x) (hv : Valid N C)
    (h : Reaches N C x y) (he : coord N b y = coord N b x+d) (hm : d ∉ C b) :
    ∃ a ∈ C b, ∃ c ∈ C (!b), ∃ t, coord N b x+a ≤ N ∧
      (t=0 ∨ t ∈ C b) ∧ t < c ∧ c < a ∧ d+c ≤ a+t := by
  obtain ⟨n,hp,hs⟩ := h.short
  cases hp with
  | @step _ u _ n e p =>
    obtain ⟨hx,hu,b',a,ha,h1⟩ := e
    have hb := g.direction hu ha h1
    subst b'
    have hu' := coord_bd b hu
    have e' : Arc N C x u := ⟨hx,hu,b,a,ha,h1⟩
    cases p with
    | done _ =>
      have : d=a := by omega
      exact (hm (this.symm ▸ ha)).elim
    | @step _ v _ m f q =>
      obtain ⟨c,hc,h2⟩ := hs.flip hv hx ha h1 f q
      have h₁ := coord_sum b hu
      have h₂ := coord_sum b f.2.1
      have hca := g.down a ha (by omega) c hc (by omega)
      refine ⟨a,ha,c,hc,?_⟩
      cases q with
      | done _ => exact ⟨0,by omega,Or.inl rfl,hv.pos hc,hca,by omega⟩
      | @step _ w _ l j s =>
        have sh := hs.tail e'
        obtain ⟨t,ht,h3⟩ := sh.flip hv hu hc h2 j s
        simp only [Bool.not_not] at ht h3
        have htc := hs.fall hv hx hu f.2.1 j.2.1 ha hc ht h1 h2 h3 hca s
        have hh := sh.bracket hv hu f.2.1 hc (by simpa using ht : t ∈ C (!(!b))) h2
          (by simpa using h3) htc s
        have h₃ := coord_sum b j.2.1
        have h₄ := coord_sum b s.dst
        exact ⟨t,by omega,Or.inr ht,htc,hca,by omega⟩

theorem Guard.jump (g : Guard N C b x) (hv : Valid N C)
    (h : Reaches N C x y) (he : coord N b y = coord N b x+d) (hm : d ∉ C b) :
    let f := advance N C
    Guard N C b (f (f x)) ∧ coord N b (f (f x))+d ≤ N ∧ Reaches N C x (f (f x)) := by
  obtain ⟨a,ha,c,hc,t,ha',ht,htc,hca,hq⟩ := g.miss hv h he hm
  obtain ⟨i,e⟩ := g.peak ha ha'
  have g' := g.turn hv e
  have h1 := e.top a ha ha'
  have h2 := e.disp
  have h3 := coord_sum b e.dst
  obtain ⟨j,f⟩ := g'.peak hc (by omega)
  have h4 := f.top c hc (by omega)
  have hj : d < j := by
    by_contra hn
    have hmj : j+c-t ∈ C (!b) := by
      rcases ht with rfl|ht
      · rw [Nat.sub_zero]
        exact hv.add f.mem hc (by omega)
      · exact hv.valley f.mem (by simpa using ht : t ∈ C (!(!b))) hc
          (by omega) htc (by omega)
    have := f.top _ hmj (by omega)
    omega
  have h5 := f.disp
  have h6 := coord_sum b f.dst
  have g'' := g'.turn hv f
  simp only [Bool.not_not] at g''
  exact ⟨g'',by omega,e.arc.reaches.trans f.arc.reaches⟩

theorem ChainOrder.direction (h : ChainOrder N C (advance N C) r P)
    (hv : Valid N C) (h0 : OnChain (advance N C) r (coord N b 0)) (hd : d ≤ N)
    (hp : ∀ x y, x ≤ N → y ≤ N → coord N b y = coord N b x + d → P x < P y) :
    d ∈ C b := by
  by_contra hm
  let S := (range (N+1)).filter fun z =>
    OnChain (advance N C) r z ∧ Guard N C b z ∧ coord N b z + d ≤ N
  have hs : S.Nonempty := by
    have g := guard_start hv b
    refine ⟨coord N b 0,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g.bd),h0,g,?_⟩⟩
    rw [coord_inv b (Nat.zero_le N), zero_add]
    exact hd
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image P hs
  obtain ⟨_,hx',g,ha⟩ := mem_filter.mp hx
  have hxy := hp _ _ g.bd (coord_bd b ha) (coord_inv b ha)
  have hR := h.spec hx' g.bd (coord_bd b ha) hxy
  obtain ⟨g',ha',h'⟩ := g.jump hv hR (coord_inv b ha) hm
  have hh := hmax _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le g'.bd),hx'.move.move,g',ha'⟩)
  exact (h.mono h').not_ge hh

theorem realize (N : ℕ) (_hN : 1 ≤ N) (C : FP) (hC : Full N C) :
    ∃ P, Rep N C P := by
  obtain ⟨hv,b,hb⟩ := hC
  obtain ⟨P,hP⟩ := chain_order hv (advance N C) (coord N b 0) (pre_advance N C)
  refine ⟨P,hP.inj,fun d _ hd => ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · intro ha x hx
    exact hP.mono (Arc.reaches ⟨by omega,hx,true,d,ha,rfl⟩)
  · intro hg
    apply hP.direction hv (chain_root hv hb true) hd
    intro x y _ hy he
    simp [coord] at he
    rw [he]
    exact hg x (by omega)
  · intro ha x hx
    refine hP.mono (Arc.reaches ⟨hx,by omega,false,d,ha,?_⟩)
    simp [coord]; omega
  · intro hg
    apply hP.direction hv (chain_root hv hb false) hd
    intro x y hx hy he
    simp [coord] at he
    have hxy : x = y+d := by omega
    rw [hxy]
    exact hg y (by omega)

end FP343
end

/- Charge -/
noncomputable section
open scoped Classical
open Finset

namespace FP343

@[simp] theorem mem_cut {k x : ℕ} {C : FP} {b : Bool} :
    x ∈ cut k C b ↔ x ∈ C b ∧ x ≤ k :=
  mem_filter

namespace EndCount

theorem lift_force {C W : FP} {b : Bool} {k : ℕ}
    (h : ∀ d, C d ⊆ W d) (hf : Force C b k) : Force W b k := by
  obtain ⟨x,hx,y,hy,z,hz,hzx,hzy,he⟩ := hf
  exact ⟨x,h b hx,y,h b hy,z,hz.imp_right (fun h' => h (!b) h'),hzx,hzy,he⟩

theorem cut_sub {C W : FP} {m : ℕ} (he : cut m W = C) : ∀ b, C b ⊆ W b := by
  subst C
  exact fun _ _ h => (mem_cut.mp h).1

end EndCount

theorem Valid.trunc {M k : ℕ} {C : FP} (h : Valid M C) (hk : k ≤ M) :
    Valid k (cut k C) where
  ran b x hx := by
    obtain ⟨hc,hl⟩ := mem_cut.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (h.ran b hc)).1,hl⟩
  sep b x hx hy := h.sep b x (mem_cut.mp hx).1 (mem_cut.mp hy).1
  cls b x hx hf := mem_cut.mpr ⟨h.cls b x (hx.trans hk)
    (EndCount.lift_force (EndCount.cut_sub rfl) hf),hx⟩

namespace EndCount

def paint (C : FP) (k : ℕ) (b : Bool) : FP :=
  fun d => if d = b then insert k (C d) else C d

theorem paint_iff {C : FP} {k x : ℕ} {b d : Bool} :
    x ∈ paint C k b d ↔ x ∈ C d ∨ (x = k ∧ d = b) := by
  by_cases e : d = b
  · simp [paint,e,or_comm]
  · simp [paint,e]

theorem paint_mem (N : ℕ) (C : FP) (b : Bool) (hN : 3 ≤ N)
    (hC : Valid (N-2) C) (hx : ¬ Force C (!b) (N-1)) :
    paint C (N-1) b ∈ exts N (N-1) C := by
  have small : ∀ d x, x ∈ C d → x < N-1 := by
    intro d x hx'
    have := (mem_Icc.mp (hC.ran d hx')).2
    omega
  have old : ∀ d x, x < N-1 → x ∈ paint C (N-1) b d → x ∈ C d := by
    intro d x hs h
    exact (paint_iff.mp h).resolve_right (fun ht => hs.ne ht.1)
  refine mem_filter.mpr ⟨mem_fulls.mpr ⟨?_,b,paint_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩,?_⟩
  · constructor
    · intro d x h
      apply mem_Icc.mpr
      rcases paint_iff.mp h with h|⟨rfl,_⟩
      · have := mem_Icc.mp (hC.ran d h)
        omega
      · omega
    · intro d x hd he
      rcases paint_iff.mp hd with h|⟨rfl,h⟩
      · exact hC.sep d x h (old _ _ (small _ _ h) he)
      · rcases paint_iff.mp he with j|⟨_,j⟩
        · exact (small _ _ j).false
        · subst b
          cases d <;> contradiction
    · intro d k hle hf
      obtain ⟨x,hx',y,hy,z,hz,hzx,hzy,e⟩ := hf
      have hf' : Force C d k :=
        ⟨x,old d x (by omega) hx',y,old d y (by omega) hy,z,
          hz.imp_right (old _ _ (by omega)),hzx,hzy,e⟩
      apply paint_iff.mpr
      by_cases hk : k = N-1
      · right
        refine ⟨hk,?_⟩
        subst k
        by_contra hne
        have he : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
        exact hx (he ▸ hf')
      · exact Or.inl (hC.cls d k (by omega) hf')
  · funext d
    apply Finset.ext
    intro x
    rw [mem_cut]
    exact ⟨fun h => old _ _ (by omega) h.1,
      fun h => ⟨paint_iff.mpr (.inl h),(by have := small _ _ h; omega)⟩⟩

def color (W : FP) (k : ℕ) : Option Bool :=
  if k ∈ W true then some true else if k ∈ W false then some false else none

theorem color_some {W : FP} {M : ℕ} (h : Valid M W) (k : ℕ) (b : Bool) :
    color W k = some b ↔ k ∈ W b := by
  by_cases ht : k ∈ W true
  · have hn : k ∉ W false := h.sep true k ht
    cases b <;> simp [color,ht,hn]
  · by_cases hf : k ∈ W false <;> cases b <;> simp [color,ht,hf]

def label (N : ℕ) (W : FP) : Option Bool × Bool :=
  (color W (N-1), (color W N).getD false)

theorem last_iff {W : FP} {N : ℕ} (h : Full N W) (b : Bool) :
    (label N W).2 = b ↔ N ∈ W b := by
  obtain ⟨d,hd⟩ := h.2
  have he := (color_some h.1 N d).mpr hd
  rw [← color_some h.1 N b]
  simp only [label,he,Option.getD_some,Option.some.injEq]

def budget (b u v i : Bool) : Finset (Option Bool × Bool) :=
  ({(none,false),(none,true),(some false,false),(some false,true),
     (some true,false),(some true,true)} : Finset (Option Bool × Bool)).filter fun e =>
    (u = true → e.1 = some b) ∧ (v = true → e.2 = b) ∧
      (i = true → e ≠ (some (!b),b))

theorem budget_card (b u v i : Bool) : (budget b u v i).card =
    if u then (if v then 1 else 2) else (if v then 3 else 6) - (if i then 1 else 0) := by
  cases b <;> cases u <;> cases v <;> cases i <;> decide

theorem budget_mem {e : Option Bool × Bool} {b u v i : Bool}
    (h1 : u = true → e.1 = some b) (h2 : v = true → e.2 = b)
    (h3 : i = true → e ≠ (some (!b),b)) : e ∈ budget b u v i := by
  refine mem_filter.mpr ⟨?_,h1,h2,h3⟩
  obtain ⟨_|a,d⟩ := e
  · cases d <;> decide
  · cases a <;> cases d <;> decide

theorem ext_info {N : ℕ} {C W : FP} (h : W ∈ exts N N C) :
    Full N W ∧ cut (N-2) W = C :=
  ⟨mem_fulls.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem inj_label (N : ℕ) (C : FP) : Set.InjOn (label N) ↑(exts N N C) := by
  intro W hW U hU he
  obtain ⟨w,cw⟩ := ext_info hW
  obtain ⟨u,cu⟩ := ext_info hU
  funext b
  apply Finset.ext
  intro k
  by_cases h1 : k = N
  · subst k
    rw [← last_iff w b, ← last_iff u b, he]
  by_cases h2 : k = N-1
  · subst k
    have hh : color W (N-1) = color U (N-1) := congrArg Prod.fst he
    rw [← color_some w.1 _ b, ← color_some u.1 _ b, hh]
  constructor
  · intro hw
    have := (mem_Icc.mp (w.1.ran b hw)).2
    apply cut_sub cu b
    rw [← cw]
    exact mem_cut.mpr ⟨hw,by omega⟩
  · intro hu
    have := (mem_Icc.mp (u.1.ran b hu)).2
    apply cut_sub cw b
    rw [← cu]
    exact mem_cut.mpr ⟨hu,by omega⟩

theorem card_bound (N : ℕ) (C : FP) (b : Bool) (U V I : Prop)
    (hN : 3 ≤ N)
    (hu : U → Force C b (N-1))
    (hv : V → Force C b N ∨ (U ∧ ∃ z, (z = 0 ∨ z ∈ C (!b)) ∧ z < N-1 ∧
                                      ∃ x ∈ C b, x=z+1))
    (hi : I → N-2 ∈ C b) :
    (exts N N C).card ≤ (budget b (decide U) (decide V) (decide I)).card := by
  apply card_le_card_of_injOn (label N) _ (inj_label N C)
  intro W hW
  obtain ⟨w,cw⟩ := ext_info hW
  have inc := cut_sub cw
  have pred : U → N-1 ∈ W b := fun h =>
    w.1.cls b _ (by omega) (lift_force inc (hu h))
  apply budget_mem
  · intro h
    exact (color_some w.1 _ b).mpr (pred (of_decide_eq_true h))
  · intro h
    apply (last_iff w b).mpr
    apply w.1.cls b _ le_rfl
    rcases hv (of_decide_eq_true h) with hf|⟨hu',z,hz,hl,x,hx,he⟩
    · exact lift_force inc hf
    · exact ⟨x,inc _ hx,N-1,pred hu',z,hz.imp_right (fun h' => inc _ h'),
             by omega,hl,by omega⟩
  · intro h he
    have hprev : N-1 ∈ W (!b) := (color_some w.1 _ (!b)).mp (congrArg Prod.fst he)
    have hlast : N ∈ W b := (last_iff w b).mp (congrArg Prod.snd he)
    apply w.1.sep b N hlast
    apply w.1.cls (!b) _ le_rfl
    refine ⟨N-1,hprev,N-1,hprev,N-2,.inr ?_,by omega,by omega,by omega⟩
    rw [Bool.not_not]
    exact inc _ (hi (of_decide_eq_true h))

end EndCount

open EndCount

theorem charge_tail (N : ℕ) (C : FP) (b : Bool) (U V I : Prop)
    (hN : 3 ≤ N) (hC : Valid (N-2) C)
    (hu : U ↔ Force C b (N-1)) (hx : ¬ Force C (!b) (N-1))
    (hv : V → Force C b N ∨ (U ∧ ∃ z, (z = 0 ∨ z ∈ C (!b)) ∧ z < N-1 ∧
                                      ∃ x ∈ C b, x=z+1))
    (hi : I → N-2 ∈ C b) :
    charge N C ≤ (if U then (if V then -1 else 0)
                  else 2 - (if I then 1 else 0) - (if V then 3 else 0)) := by
  have hb := card_bound N C b U V I hN hu.mp hv hi
  rw [budget_card] at hb
  have ep := paint_mem N C b hN hC hx
  unfold charge
  by_cases h : U
  · have hl : 1 ≤ (exts N (N-1) C).card := one_le_card.mpr ⟨_,ep⟩
    by_cases v : V <;> simp [h,v] at hb ⊢ <;> omega
  · have hn : ¬ Force C (!(!b)) (N-1) := by
      rw [Bool.not_not]
      exact mt hu.mpr h
    have en := paint_mem N C (!b) hN hC hn
    have he : paint C (N-1) b ≠ paint C (N-1) (!b) := by
      intro eq
      have hi' : N-1 ∈ paint C (N-1) b b := paint_iff.mpr (.inr ⟨rfl,rfl⟩)
      rw [eq,paint_iff] at hi'
      rcases hi' with h'|⟨_,h'⟩
      · have := mem_Icc.mp (hC.ran b h')
        omega
      · cases b <;> contradiction
    have hl : 1 < (exts N (N-1) C).card := one_lt_card.mpr ⟨_,ep,_,en,he⟩
    by_cases v : V <;> by_cases i : I <;> simp [h,v,i] at hb ⊢ <;> omega

theorem charge_forced (N : ℕ) (C : FP) (hN : 3 ≤ N) (hC : Valid (N-2) C)
    (hf : ∃ b, Force C b (N-1) ∨ Force C b N) : charge N C ≤ 0 := by
  by_cases hp : ∃ b, Force C b (N-1)
  · obtain ⟨b,hb⟩ := hp
    by_cases h : Force C (!b) (N-1)
    · have he : exts N N C = ∅ := by
        apply eq_empty_of_forall_notMem
        intro W hw
        obtain ⟨w,cw⟩ := ext_info hw
        exact w.1.sep b _ (w.1.cls b _ (by omega) (lift_force (cut_sub cw) hb))
          (w.1.cls (!b) _ (by omega) (lift_force (cut_sub cw) h))
      unfold charge
      rw [he,card_empty]
      omega
    · simpa using charge_tail N C b True False False hN hC (iff_true_intro hb).symm
        h False.elim False.elim
  · obtain ⟨b,hb⟩ := hf
    have hn : ∀ d, ¬ Force C d (N-1) := fun d h => hp ⟨d,h⟩
    have hh := charge_tail N C b False True False hN hC
      (iff_false_intro (hn b)).symm (hn (!b)) (fun _ => .inl (hb.resolve_left (hn b)))
      False.elim
    simp at hh
    omega

theorem charge_blank (N : ℕ) (hN : 3 ≤ N) : charge N (fun _ => ∅) ≤ 2 := by
  have hc : Valid (N-2) (fun _ => ∅) := by
    constructor <;> simp [Force]
  simpa using charge_tail N (fun _ => ∅) true False False False hN hc
    (by simp [Force]) (by simp [Force]) False.elim False.elim

theorem EndCount.fiber_card {N M : ℕ} (hm : N-2 ≤ M) :
    (fulls M).card = ∑ C ∈ prefs (N-2), (exts N M C).card := by
  apply Finset.card_eq_sum_card_fiberwise (f := cut (N-2))
  intro W hW
  exact mem_prefs.mpr ((mem_fulls.mp hW).1.trunc hm)

theorem EndCount.sum_charges (N : ℕ) (S : Finset FP) :
    (∑ C ∈ S, charge N C) =
    (((∑ C ∈ S, (exts N N C).card) : ℕ) : ℤ) -
    2 * (((∑ C ∈ S, (exts N (N-1) C).card) : ℕ) : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert C S h ih =>
    rw [sum_insert h,sum_insert h,sum_insert h,ih]
    unfold charge
    omega

theorem fulls_bound (N : ℕ) (hN : 3 ≤ N)
    (hs : (∑ C ∈ prefs (N-2), charge N C) ≤ 0) :
    (fulls N).card ≤ 2 * (fulls (N-1)).card := by
  rw [sum_charges, ← fiber_card (N := N) (M := N) (by omega),
    ← fiber_card (N := N) (M := N-1) (by omega)] at hs
  omega

end FP343
end

/- Groups -/
noncomputable section
open scoped Classical
open Finset
namespace FP343
namespace LastGroup

abbrev Key := Option (Bool × ℕ × FP)

def top (C : FP) (b : Bool) : ℕ := (C b).sup id

theorem le_top {C : FP} {b : Bool} {x : ℕ} (h : x ∈ C b) : x ≤ top C b :=
  Finset.le_sup (f := id) h

theorem top_mem {C : FP} {b : Bool} (h : 0 < top C b) : top C b ∈ C b := by
  by_cases hn : (C b).Nonempty
  · obtain ⟨x,hx,he⟩ := Finset.sup_mem_of_nonempty (f := id) hn
    change x = top C b at he
    exact he ▸ hx
  · have h0 := not_nonempty_iff_eq_empty.mp hn
    simp [top,h0] at h

theorem top_le {M : ℕ} {C : FP} (hC : Valid M C) (b : Bool) : top C b ≤ M := by
  by_cases h : 0 < top C b
  · exact (mem_Icc.mp (hC.ran b (top_mem h))).2
  · omega

def key (C : FP) : Key :=
  if top C false < top C true then some (true,top C false,cut (top C false) C)
  else if top C true < top C false then some (false,top C true,cut (top C true) C)
  else none

theorem key_iff {C : FP} {b : Bool} {p : ℕ} {P : FP} :
    key C = some (b,p,P) ↔ top C (!b) = p ∧ p < top C b ∧ cut p C = P := by
  cases b <;> unfold key <;> split
  · rename_i h
    simp
    intro he
    omega
  · split
    · rename_i h
      simp
      rintro rfl
      simp [h]
    · simp
      intro he
      omega
  · rename_i h
    simp
    rintro rfl
    simp [h]
  · split <;> simp <;> intro he <;> omega

def blank : FP := fun _ => ∅

theorem eq_blank {M : ℕ} {C : FP} (hC : Valid M C) (he : key C = none) :
    C = blank := by
  have h : top C false = top C true := by
    unfold key at he
    split at he
    · contradiction
    · split at he
      · contradiction
      · omega
  have h0 : top C false = 0 := by
    by_contra hn
    have hp : 0 < top C false := by omega
    have ht := top_mem (show 0 < top C true by omega)
    exact hC.sep false _ (top_mem hp) (by rw [h]; exact ht)
  funext b
  apply eq_empty_of_forall_notMem
  intro x hx
  have := (mem_Icc.mp (hC.ran b hx)).1
  have := le_top hx
  cases b <;> omega

def piece (N : ℕ) (k : Key) : Finset FP :=
  (prefs (N-2)).filter (fun C => key C = k)

theorem mem_piece {N : ℕ} {b : Bool} {p : ℕ} {P C : FP} :
    C ∈ piece N (some (b,p,P)) ↔ Valid (N-2) C ∧
       top C (!b) = p ∧ p < top C b ∧ cut p C = P := by
  rw [piece,mem_filter,mem_prefs,key_iff]

def addTail (P : FP) (p : ℕ) (b : Bool) (T : Finset ℕ) : FP :=
  fun d => if d=b then P d ∪ T.image (p+·) else P d

def strip (p : ℕ) (b : Bool) (C : FP) : Finset ℕ :=
  ((C b).filter (p < ·)).image (· - p)

theorem strip_iff {p x : ℕ} {b : Bool} {C : FP} :
    x ∈ strip p b C ↔ 0 < x ∧ p+x ∈ C b := by
  rw [strip,mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hc,hl⟩ := mem_filter.mp hy
    exact ⟨by omega,by rw [show p+(y-p)=y by omega]; exact hc⟩
  · rintro ⟨hx,hm⟩
    exact ⟨p+x,mem_filter.mpr ⟨hm,by omega⟩,by omega⟩

theorem add_iff {P : FP} {p x : ℕ} {b d : Bool} {T : Finset ℕ} :
    x ∈ addTail P p b T d ↔ x ∈ P d ∨ d=b ∧ ∃ t ∈ T, p+t=x := by
  by_cases h : d=b <;> simp [addTail,h]

theorem add_old {P : FP} {p : ℕ} {b : Bool} {T : Finset ℕ} :
    ∀ d, P d ⊆ addTail P p b T d := fun _ _ hx => add_iff.mpr (.inl hx)

theorem add_new {P : FP} {p t : ℕ} {b : Bool} {T : Finset ℕ} (h : t ∈ T) :
    p+t ∈ addTail P p b T b := add_iff.mpr (.inr ⟨rfl,t,h,rfl⟩)

theorem add_opp {P : FP} {p : ℕ} {b : Bool} {T : Finset ℕ} :
    addTail P p b T (!b) = P (!b) := by simp [addTail]

theorem cut_add {P : FP} {p : ℕ} {b : Bool} {T : Finset ℕ}
    (hp : Valid p P) (ht : ∀ t ∈ T, 0 < t) :
    cut p (addTail P p b T) = P := by
  funext d
  apply Finset.ext
  intro x
  rw [mem_cut,add_iff]
  constructor
  · rintro ⟨hx,hl⟩
    rcases hx with hx|⟨_,t,hm,rfl⟩
    · exact hx
    · have := ht t hm
      omega
  · exact fun hx => ⟨.inl hx,(mem_Icc.mp (hp.ran d hx)).2⟩

theorem strip_add {P : FP} {p : ℕ} {b : Bool} {T : Finset ℕ}
    (hp : Valid p P) (ht : ∀ t ∈ T, 0 < t) :
    strip p b (addTail P p b T) = T := by
  apply Finset.ext
  intro x
  rw [strip_iff]
  constructor
  · rintro ⟨hx,h⟩
    rcases add_iff.mp h with h|⟨_,t,hm,he⟩
    · have := (mem_Icc.mp (hp.ran _ h)).2
      omega
    · rw [show x=t by omega]
      exact hm
  · exact fun h => ⟨ht _ h,add_new h⟩

theorem add_strip {P C : FP} {p : ℕ} {b : Bool}
    (h : top C (!b) = p) (he : cut p C = P) :
    addTail P p b (strip p b C) = C := by
  subst P
  funext d
  apply Finset.ext
  intro x
  rw [add_iff,mem_cut]
  constructor
  · rintro (⟨hx,_⟩|⟨rfl,t,ht,rfl⟩)
    · exact hx
    · exact (strip_iff.mp ht).2
  · intro hx
    by_cases hl : x ≤ p
    · exact Or.inl ⟨hx,hl⟩
    have hd : d = b := by
      by_contra hne
      have hh := le_top hx
      rw [Bool.eq_not_of_ne hne] at hh
      omega
    subst d
    have hh : p+(x-p)=x := by omega
    exact Or.inr ⟨rfl,x-p,strip_iff.mpr ⟨by omega,by rw [hh]; exact hx⟩,hh⟩

def forced (N : ℕ) (P : FP) : Prop :=
  ∃ d, Force P d (N-1) ∨ Force P d N

structure Core (N p : ℕ) (b : Bool) (P : FP) : Prop where
  gap : p+3 ≤ N
  valid : Valid p P
  edge : p = 0 ∨ p ∈ P (!b)
  noX : ∀ k, k ≤ N → Force P (!b) k → k ≤ p
  noY : ∀ k, k ≤ N → Force P b k → k ≤ N-2

variable {N p : ℕ} {b : Bool} {P C : FP} {T : Finset ℕ}

theorem core_of_mem (hc : C ∈ piece N (some (b,p,P))) (hn : ¬ forced N P) :
    Core N p b P := by
  obtain ⟨hv,hx,hy,he⟩ := mem_piece.mp hc
  have hmax := top_le hv b
  have hlo : p+3 ≤ N := by omega
  have small : ∀ d k, k ≤ N → Force P d k → k ≤ N-2 := by
    intro d k hk hf
    by_contra hl
    have ee : k=N-1 ∨ k=N := by omega
    rcases ee with rfl|rfl
    · exact hn ⟨d,.inl hf⟩
    · exact hn ⟨d,.inr hf⟩
  refine ⟨hlo,he ▸ hv.trunc (show p ≤ N-2 by omega),?_,?_,small b⟩
  · by_cases h0 : p=0
    · exact .inl h0
    right
    rw [← he,mem_cut]
    have hm := top_mem (show 0 < top C (!b) by omega)
    rw [hx] at hm
    exact ⟨hm,le_rfl⟩
  · intro k hk hf
    have h := hv.cls (!b) k (small _ _ hk hf)
      (EndCount.lift_force (EndCount.cut_sub he) hf)
    exact hx ▸ le_top h

def Dset (p : ℕ) (b : Bool) (P : FP) : Finset ℕ :=
  (insert 0 (P (!b))).image (p - ·)

def Fset (N p : ℕ) (b : Bool) (P : FP) : Finset ℕ :=
  (Icc 1 (N-p-2)).filter fun t => Force P b (p+t)

theorem Core.dzero (h : Core N p b P) : 0 ∈ Dset p b P :=
  mem_image.mpr ⟨p,mem_insert.mpr h.edge,Nat.sub_self _⟩

theorem Core.x_space (h : Core N p b P) {x z : ℕ}
    (hx : x ∈ P (!b)) (hz : z=0 ∨ z ∈ P b) (hl : z < x) :
    N-p < x-z := by
  have hr := mem_Icc.mp (h.valid.ran (!b) hx)
  have hp : p ∈ P (!b) := h.edge.resolve_left (by omega)
  by_contra hn
  have hf : Force P (!b) (p+x-z) := by
    refine ⟨p,hp,x,hx,z,?_,by omega,hl,by omega⟩
    rw [Bool.not_not]
    exact hz
  have hle := h.noX _ (by omega) hf
  have := h.gap
  omega

theorem Core.y_space (h : Core N p b P) {y z : ℕ}
    (hy : y ∈ P b) (hz : z=0 ∨ z ∈ P (!b)) (hl : z < y) :
    N-p < y-z := by
  have hr := mem_Icc.mp (h.valid.ran b hy)
  have hp : p ∈ P (!b) := h.edge.resolve_left (by omega)
  have hm : y ≤ top P b := le_top hy
  have hm' := top_mem (show 0 < top P b by omega)
  have hmp : top P b < p := by
    have := top_le h.valid b
    have hn : top P b ≠ p := fun e => h.valid.sep b _ hm' (e.symm ▸ hp)
    omega
  have hd := h.x_space hp (.inr hm') hmp
  by_contra hn
  have hf : Force P b (top P b + y - z) :=
    ⟨top P b,hm',y,hy,z,hz,by omega,hl,by omega⟩
  have hs := le_top (h.valid.cls b _ (by omega) hf)
  omega

theorem force_cut {k : ℕ} {d : Bool} (hk : k ≤ p) (hf : Force C d k) :
    Force (cut p C) d k := by
  obtain ⟨x,hx,y,hy,z,hz,hl,hr,he⟩ := hf
  exact ⟨x,mem_cut.mpr ⟨hx,by omega⟩,y,mem_cut.mpr ⟨hy,by omega⟩,z,
    hz.imp_right (fun h' => mem_cut.mpr ⟨h',by omega⟩),hl,hr,he⟩

theorem to_old (h : Core N p b P) (ht : ∀ t ∈ T, 0 < t) {k : ℕ}
    (hf : Force (addTail P p b T) (!b) k) : Force P (!b) k := by
  obtain ⟨x,hx,y,hy,z,hz,hl,hr,he⟩ := hf
  rw [add_opp] at hx hy
  have hs := (mem_Icc.mp (h.valid.ran _ hx)).2
  refine ⟨x,hx,y,hy,z,?_,hl,hr,he⟩
  apply hz.imp_right
  intro hz'
  rw [← cut_add (b:=b) h.valid ht]
  exact mem_cut.mpr ⟨hz',by omega⟩

theorem hit_force (h : Core N p b P) (ht : ∀ t ∈ T, 0 < t)
    {s : ℕ} (hh : Hit (Dset p b P) T s) : Force (addTail P p b T) b (p+s) := by
  obtain ⟨x,hx,y,hy,c,hc,he⟩ := hh
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  have hz' := mem_insert.mp hz
  have hs : z ≤ p := by
    rcases hz' with rfl|hz'
    · omega
    · exact (mem_Icc.mp (h.valid.ran _ hz')).2
  have ax := ht _ hx
  have ay := ht _ hy
  exact ⟨p+x,add_new hx,p+y,add_new hy,z,hz'.imp_right (fun r => add_old _ r),
    by omega,by omega,by omega⟩

theorem split_force (h : Core N p b P) {k : ℕ} (hk : k ≤ N)
    (hf : Force (addTail P p b T) b k) :
    Force P b k ∨ Hit (Dset p b P) T (k-p) := by
  obtain ⟨x,hx,y,hy,z,hz,hl,hr,he⟩ := hf
  rw [add_opp] at hz
  rcases add_iff.mp hx with hx|⟨_,x',hx',rfl⟩ <;>
    rcases add_iff.mp hy with hy|⟨_,y',hy',rfl⟩
  · exact .inl ⟨x,hx,y,hy,z,hz,hl,hr,he⟩
  · have := h.y_space hx hz hl
    omega
  · have := h.y_space hy hz hr
    omega
  · have hs : z ≤ p := by
      rcases hz with rfl|hz
      · omega
      · exact (mem_Icc.mp (h.valid.ran _ hz)).2
    exact .inr ⟨x',hx',y',hy',p-z,mem_image.mpr ⟨z,mem_insert.mpr hz,rfl⟩,by omega⟩

theorem tails_iff {L : ℕ} {D F : Finset ℕ} :
    T ∈ tails L D F ↔ T ⊆ Icc 1 (L-2) ∧ T.Nonempty ∧ F ⊆ T ∧
       ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ D, x+y+c ≤ L-2 → x+y+c ∈ T := by
  rw [tails,mem_filter,mem_powerset]

abbrev slots (N p : ℕ) (b : Bool) (P : FP) :=
  tails (N-p) (Dset p b P) (Fset N p b P)

theorem slot_pos (hT : T ∈ slots N p b P) : ∀ t ∈ T, 0 < t :=
  fun _ hx => (mem_Icc.mp ((tails_iff.mp hT).1 hx)).1

theorem slot_to_piece (h : Core N p b P) (hT : T ∈ slots N p b P) :
    addTail P p b T ∈ piece N (some (b,p,P)) := by
  have ht := slot_pos hT
  have hc := cut_add (b:=b) h.valid ht
  obtain ⟨hr,hn,hf,hcl⟩ := tails_iff.mp hT
  have hgap := h.gap
  apply mem_piece.mpr
  refine ⟨?_,?_,?_,hc⟩
  · constructor
    · intro d x hx
      apply mem_Icc.mpr
      rcases add_iff.mp hx with hx|⟨_,t,hm,rfl⟩
      · have := mem_Icc.mp (h.valid.ran _ hx)
        omega
      · have := mem_Icc.mp (hr hm)
        omega
    · intro d x hx hy
      rcases add_iff.mp hx with hx|⟨he,t,hm,rfl⟩ <;>
        rcases add_iff.mp hy with hy|⟨he',u,hn',hh⟩
      · exact h.valid.sep d x hx hy
      · have := (mem_Icc.mp (h.valid.ran _ hx)).2
        have := ht _ hn'
        omega
      · have := (mem_Icc.mp (h.valid.ran _ hy)).2
        have := ht _ hm
        omega
      · rw [he] at he'
        exact (Bool.not_eq_self _).mp he'
    · intro d k hk hs
      by_cases hkp : k ≤ p
      · have hs' := force_cut hkp hs
        rw [hc] at hs'
        exact add_old _ (h.valid.cls _ _ hkp hs')
      by_cases hd : d=b
      · subst d
        have hpart : k-p ∈ T := by
          rcases split_force h (by omega) hs with hold|hh
          · apply hf
            apply mem_filter.mpr
            exact ⟨mem_Icc.mpr (by omega),by rw [show p+(k-p)=k by omega]; exact hold⟩
          · obtain ⟨x,hx,y,hy,c,hc',he⟩ := hh
            rw [←he]
            exact hcl x hx y hy c hc' (by omega)
        exact add_iff.mpr (.inr ⟨rfl,k-p,hpart,by omega⟩)
      · rw [Bool.eq_not_of_ne hd] at hs
        exact False.elim (hkp (h.noX k (by omega) (to_old h ht hs)))
  · have hle : top (addTail P p b T) (!b) ≤ p := by
      unfold top
      rw [add_opp]
      exact top_le h.valid _
    rcases h.edge with he|he
    · omega
    · exact le_antisymm hle (le_top (add_old _ he))
  · obtain ⟨x,hx⟩ := hn
    exact lt_of_lt_of_le (show p < p+x by have := ht x hx; omega) (le_top (add_new hx))

theorem piece_to_slot (h : Core N p b P) (hC : C ∈ piece N (some (b,p,P))) :
    strip p b C ∈ slots N p b P := by
  obtain ⟨hv,hx,hy,he⟩ := mem_piece.mp hC
  have hgap := h.gap
  have ht : ∀ t ∈ strip p b C, 0 < t := fun _ he' => (strip_iff.mp he').1
  have hc := add_strip hx he
  apply tails_iff.mpr
  refine ⟨?_,?_,?_,?_⟩
  · intro x hm
    obtain ⟨hp,hh⟩ := strip_iff.mp hm
    have := mem_Icc.mp (hv.ran _ hh)
    exact mem_Icc.mpr (by omega)
  · refine ⟨top C b-p,strip_iff.mpr ⟨by omega,?_⟩⟩
    rw [show p+(top C b-p)=top C b by omega]
    exact top_mem (by omega)
  · intro t hm
    obtain ⟨hr,hf⟩ := mem_filter.mp hm
    have := mem_Icc.mp hr
    exact strip_iff.mpr ⟨by omega,hv.cls _ _ (by omega)
      (EndCount.lift_force (EndCount.cut_sub he) hf)⟩
  · intro x h1 y h2 c h3 hl
    have hhit : Hit (Dset p b P) (strip p b C) (x+y+c) := ⟨x,h1,y,h2,c,h3,rfl⟩
    have hf := hit_force h ht hhit
    rw [hc] at hf
    have := ht x h1
    exact strip_iff.mpr ⟨by omega,hv.cls _ _ (by omega) hf⟩

theorem fiber_change (h : Core N p b P) :
    (∑ C ∈ piece N (some (b,p,P)), charge N C) =
    ∑ T ∈ slots N p b P, charge N (addTail P p b T) := by
  apply sum_bij' (fun C _ => strip p b C) (fun T _ => addTail P p b T)
  · exact fun C hC => piece_to_slot h hC
  · exact fun T hT => slot_to_piece h hT
  · intro C hC
    obtain ⟨_,hx,_,he⟩ := mem_piece.mp hC
    exact add_strip hx he
  · intro T hT
    exact strip_add h.valid (slot_pos hT)
  · intro C hC
    obtain ⟨_,hx,_,he⟩ := mem_piece.mp hC
    exact congrArg (charge N) (add_strip hx he).symm

theorem hit_first {L : ℕ} {D F : Finset ℕ} (hl : 3 ≤ L) (hd : 0 ∈ D)
    (ht : T ∈ tails L D F) (h1 : 1 ∈ T) : Hit D T (L-1) := by
  have hcl := (tails_iff.mp ht).2.2.2
  have hh : ∀ k : ℕ, 1 ≤ k → k ≤ L-2 → k ∈ T := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h1
    | succ n hn ih =>
      intro hu
      exact hcl n (ih (by omega)) 1 h1 0 hd hu
  exact ⟨L-2,hh _ (by omega) le_rfl,1,h1,0,hd,by omega⟩

theorem tail_charge (h : Core N p b P) (hT : T ∈ slots N p b P) :
    charge N (addTail P p b T) ≤ weight (N-p) (Dset p b P) T := by
  have ht := slot_pos hT
  have hg := h.gap
  have hu : Hit (Dset p b P) T (N-p-1) ↔ Force (addTail P p b T) b (N-1) := by
    constructor
    · intro hh
      have hf := hit_force h ht hh
      rw [show p+(N-p-1)=N-1 by omega] at hf
      exact hf
    · intro hf
      rcases split_force h (by omega) hf with ho|hh
      · have := h.noY _ (by omega) ho
        omega
      · rwa [show N-p-1=N-1-p by omega]
  have hx : ¬ Force (addTail P p b T) (!b) (N-1) := by
    intro hf
    have := h.noX (N-1) (by omega) (to_old h ht hf)
    omega
  have hv : Hit (Dset p b P) T (N-p) ∨ 1 ∈ T → Force (addTail P p b T) b N ∨
      (Hit (Dset p b P) T (N-p-1) ∧ ∃ z, (z=0 ∨ z ∈ addTail P p b T (!b)) ∧
                                     z<N-1 ∧ ∃ x ∈ addTail P p b T b, x=z+1) := by
    rintro (hh|h1)
    · have hf := hit_force h ht hh
      rw [show p+(N-p)=N by omega] at hf
      exact Or.inl hf
    · exact .inr ⟨hit_first (by omega) h.dzero hT h1,p,
        h.edge.imp_right (fun r => add_old _ r),by omega,p+1,add_new h1,rfl⟩
  have hi : N-p-2 ∈ T → N-2 ∈ addTail P p b T b :=
    fun hm => add_iff.mpr (.inr ⟨rfl,N-p-2,hm,by omega⟩)
  have hc := charge_tail N _ b _ _ _ (by omega)
    (mem_piece.mp (slot_to_piece h hT)).1 hu hx hv hi
  by_cases u : Hit (Dset p b P) T (N-p-1) <;>
    by_cases v : Hit (Dset p b P) T (N-p) ∨ 1 ∈ T <;>
    by_cases i : N-p-2 ∈ T <;>
    simpa only [weight,u,v,i,if_true,if_false] using hc

def groupTotal (N : ℕ) (k : Key) : ℤ :=
  ∑ C ∈ piece N k, charge N C

def keys (N : ℕ) : Finset Key := (prefs (N-2)).image key

def baseKey (b : Bool) : Key := some (b,0,blank)

theorem valid_blank (M : ℕ) : Valid M blank := by
  constructor <;> simp [blank,Force]

theorem valid_zero (h : Valid 0 P) : P = blank := by
  funext d
  apply eq_empty_of_forall_notMem
  intro x hx
  have := mem_Icc.mp (h.ran d hx)
  omega

theorem piece_mem {k : Key} (h : k ∈ keys N) : (piece N k).Nonempty := by
  obtain ⟨C,hC,he⟩ := mem_image.mp h
  exact ⟨C,mem_filter.mpr ⟨hC,he⟩⟩

theorem none_mem (N : ℕ) : none ∈ keys N :=
  mem_image.mpr ⟨blank,mem_prefs.mpr (valid_blank _),by simp [key,top,blank]⟩

theorem none_bound (hN : 3 ≤ N) : groupTotal N none ≤ 2 := by
  have he : piece N none = {blank} := by
    apply Finset.ext
    intro C
    rw [piece,mem_filter,mem_prefs,mem_singleton]
    constructor
    · exact fun h => eq_blank h.1 h.2
    · rintro rfl
      exact ⟨valid_blank _,by simp [key,top,blank]⟩
  rw [groupTotal,he,sum_singleton]
  exact charge_blank N hN

theorem base_mem (hN : 3 ≤ N) (b : Bool) : baseKey b ∈ keys N := by
  have h : Core N 0 b blank := by
    exact ⟨by omega,valid_blank 0,.inl rfl,by simp [Force,blank],by simp [Force,blank]⟩
  have ht : Icc 1 (N-2) ∈ slots N 0 b blank := by
    apply tails_iff.mpr
    refine ⟨by simp,⟨1,mem_Icc.mpr (by omega)⟩,?_,?_⟩
    · exact fun _ hx => (mem_filter.mp hx).1
    · intro x hx y hy c hc hu
      have := mem_Icc.mp hx
      exact mem_Icc.mpr (by omega)
  obtain ⟨hc,he⟩ := mem_filter.mp (slot_to_piece h ht)
  exact mem_image.mpr ⟨_,hc,he⟩

abbrev TailClaim : Prop :=
  ∀ (L : ℕ) (D F : Finset ℕ), 3 ≤ L → 0 ∈ D → F ⊆ Icc 1 (L-2) →
    (∑ T ∈ tails L D F, weight L D T) ≤ (if F = ∅ then -1 else 0)

theorem some_bound (tails_bound : TailClaim) (hN : 3 ≤ N)
    (hk : some (b,p,P) ∈ keys N) :
    groupTotal N (some (b,p,P)) ≤ (if p = 0 then -1 else 0) := by
  obtain ⟨C,hC⟩ := piece_mem hk
  by_cases hf : forced N P
  · have hn : p ≠ 0 := by
      intro h0
      obtain ⟨hv,_,_,he⟩ := mem_piece.mp hC
      have hm : Valid 0 P := by rw [← he,h0]; exact hv.trunc (by omega)
      rw [valid_zero hm] at hf
      simp [forced,Force,blank] at hf
    rw [if_neg hn]
    apply sum_nonpos
    intro W hW
    obtain ⟨hw,_,_,he⟩ := mem_piece.mp hW
    obtain ⟨d,hd⟩ := hf
    exact charge_forced N W hN hw ⟨d,hd.imp
      (EndCount.lift_force (EndCount.cut_sub he))
      (EndCount.lift_force (EndCount.cut_sub he))⟩
  · have h := core_of_mem hC hf
    have hg := h.gap
    rw [groupTotal,fiber_change h]
    apply le_trans (Finset.sum_le_sum (g := weight (N-p) (Dset p b P))
        (fun _ ht => tail_charge h ht))
    apply le_trans (tails_bound (N-p) (Dset p b P) (Fset N p b P) (by omega)
      h.dzero (fun _ ht => (mem_filter.mp ht).1))
    by_cases hp : p=0
    · have ho := h.valid
      rw [hp] at ho
      have he : Fset N p b P = ∅ := by simp [Fset,valid_zero ho,Force,blank]
      rw [if_pos he,if_pos hp]
    · rw [if_neg hp]
      split <;> omega

theorem count_charge (tails_bound : TailClaim) (hN : 3 ≤ N) :
    (∑ C ∈ prefs (N-2), charge N C) ≤ 0 := by
  have partition : (∑ k ∈ keys N, groupTotal N k) =
      ∑ C ∈ prefs (N-2), charge N C :=
    sum_fiberwise_of_maps_to (g := key) (fun _ h => mem_image_of_mem key h) (charge N)
  rw [← partition]
  have h0 := none_mem N
  have ha := base_mem hN false
  have hb := base_mem hN true
  let S := (keys N).erase none
  let R := S.erase (baseKey false)
  have ha' : baseKey false ∈ S := mem_erase.mpr ⟨by simp [baseKey],ha⟩
  have hb' : baseKey true ∈ R :=
    mem_erase.mpr ⟨by simp [baseKey],mem_erase.mpr ⟨by simp [baseKey],hb⟩⟩
  have remainder : (∑ k ∈ R.erase (baseKey true), groupTotal N k) ≤ 0 := by
    apply sum_nonpos
    intro k hk
    have hS : k ∈ S := (mem_erase.mp (mem_erase.mp hk).2).2
    obtain ⟨hn,hm⟩ := mem_erase.mp hS
    rcases k with _|⟨b,p,P⟩
    · exact (hn rfl).elim
    · have h := some_bound tails_bound hN hm
      split at h <;> omega
  have ua : groupTotal N (baseKey false) ≤ -1 := some_bound tails_bound hN ha
  have ub : groupTotal N (baseKey true) ≤ -1 := some_bound tails_bound hN hb
  have u0 := none_bound hN
  rw [← add_sum_erase _ _ h0]
  change groupTotal N none + (∑ k ∈ S, groupTotal N k) ≤ 0
  rw [← add_sum_erase _ _ ha']
  change groupTotal N none + (groupTotal N (baseKey false) + (∑ k ∈ R, groupTotal N k)) ≤ 0
  rw [← add_sum_erase _ _ hb']
  omega

end LastGroup

theorem count_all
    (tails_bound : ∀ (L : ℕ) (D F : Finset ℕ), 3 ≤ L → 0 ∈ D → F ⊆ Icc 1 (L-2) →
      (∑ T ∈ tails L D F, weight L D T) ≤ (if F = ∅ then -1 else 0)) :
    ∀ N, 3 ≤ N → (fulls N).card ≤ 2 * (fulls (N-1)).card :=
  fun N hN => fulls_bound N hN (LastGroup.count_charge tails_bound hN)

end FP343
end

/- Switch -/
noncomputable section
open scoped Classical
open Finset

namespace FP343
namespace TailSwitch

abbrev Family := Finset (Finset ℕ)

def pool (L d : ℕ) (D F : Finset ℕ) : Family :=
  (tails L D F).filter (fun T => ∀ x ∈ T, d ≤ x)

def signAt (x : ℕ) (T : Finset ℕ) : ℤ := if x ∈ T then -1 else 1

/-- In an insertion-closed family, at least half the sets contain the switch. -/
theorem sign_nonpos (x : ℕ) (S : Family)
    (hS : ∀ T ∈ S, insert x T ∈ S) :
    (∑ T ∈ S, signAt x T) ≤ 0 := by
  have hcard : (S.filter (fun T => x ∉ T)).card ≤ (S.filter (fun T => x ∈ T)).card := by
    apply Finset.card_le_card_of_injOn (fun T => insert x T)
    · intro T hT
      exact mem_filter.mpr ⟨hS T (mem_filter.mp hT).1, mem_insert_self _ _⟩
    · intro T hT U hU e
      have h := congrArg (fun A : Finset ℕ => A.erase x) e
      simpa only [erase_insert (mem_filter.mp hT).2, erase_insert (mem_filter.mp hU).2] using h
  have ha : (∑ T ∈ S.filter (fun T => x ∈ T), signAt x T) =
      -((S.filter (fun T => x ∈ T)).card : ℤ) := by
    calc
      _ = ∑ _ ∈ S.filter (fun T => x ∈ T), (-1:ℤ) := by
        apply sum_congr rfl
        intro T hT
        exact if_pos (mem_filter.mp hT).2
      _ = _ := by simp
  have hb : (∑ T ∈ S.filter (fun T => x ∉ T), signAt x T) =
      ((S.filter (fun T => x ∉ T)).card : ℤ) := by
    calc
      _ = ∑ _ ∈ S.filter (fun T => x ∉ T), (1:ℤ) := by
        apply sum_congr rfl
        intro T hT
        exact if_neg (mem_filter.mp hT).2
      _ = _ := by simp
  rw [← sum_filter_add_sum_filter_not S (fun T => x ∈ T), ha, hb]
  omega

theorem old_terms {T : Finset ℕ} {L d z : ℕ}
    (hT : ∀ x ∈ T, d ≤ x) (hz : d ≤ z) (hm : L ≤ z+d)
    {x y c : ℕ} (hx : x ∈ insert z T) (hy : y ∈ insert z T)
    (he : x+y+c < L) : x ∈ T ∧ y ∈ T := by
  rcases mem_insert.mp hx with rfl|hx₀
  · rcases mem_insert.mp hy with rfl|hy₀
    · omega
    · have := hT y hy₀
      omega
  · have hdx := hT x hx₀
    rcases mem_insert.mp hy with rfl|hy₀
    · omega
    · exact ⟨hx₀,hy₀⟩

theorem pool_insert {L d : ℕ} {D F T : Finset ℕ}
    (hL : 3 ≤ L) (hd : 1 ≤ d) (hT : T ∈ pool L d D F)
    (z : ℕ) (hz : d ≤ z) (hb : z ≤ L-2) (hm : L ≤ z+d) :
    insert z T ∈ pool L d D F := by
  obtain ⟨ht,hmin⟩ := mem_filter.mp hT
  obtain ⟨hs,hne,hf,hc⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact insert_subset_iff.mpr ⟨mem_Icc.mpr ⟨hd.trans hz,hb⟩,mem_powerset.mp hs⟩
  · exact ⟨z,mem_insert_self _ _⟩
  · exact hf.trans (subset_insert _ _)
  · intro x hx y hy c hcd he
    obtain ⟨hx',hy'⟩ := old_terms hmin hz hm hx hy (c := c) (by omega)
    exact mem_insert_of_mem (hc x hx' y hy' c hcd he)
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hz
    · exact hmin x hx

/-- On the U=0 slice, twice the weight is bounded by three copies of
the first switch and one copy of the second.  No four-set orbits are needed. -/
theorem switches {L d p : ℕ} {D : Finset ℕ} {S : Family}
    (hL : 3 ≤ L) (_hd : 2 ≤ d)
    (hp : d ≤ p) (hb : p ≤ L-2) (hm : L ≤ p+d)
    (hmin : ∀ T ∈ S, ∀ x ∈ T, d ≤ x)
    (hins : ∀ T ∈ S, ∀ z : ℕ, d ≤ z → z ≤ L-2 → L ≤ z+d → insert z T ∈ S)
    (hhit : ∀ T ∈ S, p ∈ T → Hit D T L) :
    (∑ T ∈ S, weight L D T) ≤ 0 := by
  rw [← sum_filter_add_sum_filter_not S (fun T => Hit D T (L-1))]
  apply add_nonpos
  · apply sum_nonpos
    intro T hT
    rw [weight, if_pos (mem_filter.mp hT).2]
    split <;> omega
  · let S₀ := S.filter (fun T => ¬Hit D T (L-1))
    have link : ∀ z : ℕ, d ≤ z → z ≤ L-2 → L ≤ z+d →
        ∀ T ∈ S₀, insert z T ∈ S₀ := by
      intro z hz hz' hm' T hT
      obtain ⟨hs,hu⟩ := mem_filter.mp hT
      refine mem_filter.mpr ⟨hins T hs z hz hz' hm',?_⟩
      rintro ⟨x,hx,y,hy,c,hc,he⟩
      obtain ⟨hx',hy'⟩ := old_terms (hmin T hs) hz hm' hx hy (c := c) (by omega)
      exact hu ⟨x,hx',y,hy',c,hc,he⟩
    have hα := sign_nonpos p S₀ (link p hp hb hm)
    have hβ := sign_nonpos (L-2) S₀ (link (L-2) (by omega) le_rfl (by omega))
    have he : (∑ T ∈ S₀, (weight L D T + weight L D T)) ≤
        ∑ T ∈ S₀, (signAt p T + signAt p T + signAt p T + signAt (L-2) T) := by
      apply sum_le_sum
      intro T hT
      obtain ⟨hs,hu⟩ := mem_filter.mp hT
      have h := hhit T hs
      rw [weight, if_neg hu]
      unfold signAt
      split <;> split <;> split <;> first | omega | tauto
    simp only [sum_add_distrib] at he
    change (∑ T ∈ S₀, weight L D T) ≤ 0
    omega

theorem two_small {L : ℕ} {D F T : Finset ℕ}
    (ht : T ∈ tails L D F) (h2 : 2 ∈ T) (h0 : 0 ∈ D) :
    weight L D T ≤ 0 := by
  obtain ⟨hs,_,_,hc⟩ := mem_filter.mp ht
  have ex : ∀ n : ℕ, ∀ x ∈ T, L-2-x = n → Hit D T (L-1) ∨ Hit D T L := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx hn
      have hle := (mem_Icc.mp (mem_powerset.mp hs hx)).2
      have hL := (mem_Icc.mp (mem_powerset.mp hs h2)).2
      by_cases h : x+2+0 ≤ L-2
      · exact ih (L-2-(x+2+0)) (by omega) _ (hc x hx 2 h2 0 h0 h) rfl
      · by_cases e : x+2+0 = L
        · exact Or.inr ⟨x,hx,2,h2,0,h0,e⟩
        · exact Or.inl ⟨x,hx,2,h2,0,h0,by omega⟩
  rcases ex _ _ h2 rfl with h|h
  · rw [weight, if_pos h]
    split <;> omega
  · have hv : Hit D T L ∨ 1 ∈ T := Or.inl h
    simp only [weight, if_pos hv]
    split <;> omega

theorem peel_bound {L d : ℕ} {D F : Finset ℕ}
    (hL : 3 ≤ L) (hd : 2 ≤ d) (hlt : 2*d < L) (h0 : 0 ∈ D) :
    (∑ T ∈ (pool L d D F).filter (fun T => d ∈ T), weight L D T) ≤ 0 := by
  by_cases e : d = 2
  · subst d
    apply sum_nonpos
    intro T hT
    exact two_small (mem_filter.mp (mem_filter.mp hT).1).1 (mem_filter.mp hT).2 h0
  · apply switches (d:=d) (p:=L-d) hL hd (by omega) (by omega) (by omega)
    · intro T hT
      exact (mem_filter.mp (mem_filter.mp hT).1).2
    · intro T hT z hz hb hm
      obtain ⟨ht,hmem⟩ := mem_filter.mp hT
      exact mem_filter.mpr ⟨pool_insert hL (by omega) ht z hz hb hm,mem_insert_of_mem hmem⟩
    · intro T hT hp
      exact ⟨L-d,hp,d,(mem_filter.mp hT).2,0,h0,by omega⟩

theorem even_upper {r : ℕ} {D F : Finset ℕ}
    (hr : 2 ≤ r) (h0 : 0 ∈ D) :
    (∑ T ∈ pool (2*r) r D F, weight (2*r) D T) ≤ 0 := by
  apply switches (d:=r) (p:=r) (by omega) hr le_rfl (by omega) (by omega)
  · intro T hT
    exact (mem_filter.mp hT).2
  · intro T hT z hz hb hm
    exact pool_insert (by omega) (by omega) hT z hz hb hm
  · intro T _ hp
    exact ⟨r,hp,r,hp,0,h0,by omega⟩

theorem pool_small {L d : ℕ} (D F : Finset ℕ) (hd : d ≤ 1) :
    pool L d D F = tails L D F := by
  apply filter_true_of_mem
  intro T hT x hx
  exact hd.trans (mem_Icc.mp (mem_powerset.mp (mem_filter.mp hT).1 hx)).1

theorem peel (L d : ℕ) (D F : Finset ℕ) :
    (∑ T ∈ pool L d D F, weight L D T) =
      (∑ T ∈ (pool L d D F).filter (fun T => d ∈ T), weight L D T) +
      ∑ T ∈ pool L (d+1) D F, weight L D T := by
  have he : pool L (d+1) D F = (pool L d D F).filter (fun T => d ∉ T) := by
    ext T
    simp only [pool,mem_filter]
    constructor
    · rintro ⟨ht,hmin⟩
      exact ⟨⟨ht,fun x hx => Nat.le_of_succ_le (hmin x hx)⟩,
        fun hd => (Nat.not_succ_le_self d) (hmin d hd)⟩
    · rintro ⟨⟨ht,hmin⟩,hne⟩
      refine ⟨ht,?_⟩
      intro x hx
      have := hmin x hx
      have hxd : x ≠ d := fun e => hne (e ▸ hx)
      omega
  rw [he]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem peel_one {L : ℕ} {D F : Finset ℕ}
    (hL : 3 ≤ L) (hf : F ⊆ Icc 1 (L-2)) :
    (∑ T ∈ tails L D F, weight L D T) ≤ (∑ T ∈ pool L 2 D F, weight L D T) - 1 := by
  let S := (pool L 1 D F).filter (fun T => 1 ∈ T)
  have hmem : Icc 1 (L-2) ∈ S := by
    have hOne : 1 ∈ Icc 1 (L-2) := mem_Icc.mpr ⟨le_rfl,by omega⟩
    apply mem_filter.mpr
    rw [pool_small _ _ le_rfl]
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),⟨1,hOne⟩,hf,?_⟩,hOne⟩
    intro x hx y hy c _ he
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hx).1; omega,he⟩
  have hpos := one_le_card.mpr (show S.Nonempty from ⟨_,hmem⟩)
  have hb : (∑ T ∈ S, weight L D T) ≤ ∑ _ ∈ S, (-1:ℤ) := by
    apply sum_le_sum
    intro T hT
    have hv : Hit D T L ∨ 1 ∈ T := Or.inr (mem_filter.mp hT).2
    simp only [weight, if_pos hv]
    split <;> omega
  have hsum : (∑ _ ∈ S, (-1:ℤ)) = -(S.card : ℤ) := by simp
  rw [hsum] at hb
  rw [← pool_small D F (L:=L) (d:=1) le_rfl, peel]
  change (∑ T ∈ S, weight L D T) + (∑ T ∈ pool L 2 D F, weight L D T) ≤ _
  omega

theorem telescope {L : ℕ} {D F : Finset ℕ} (hL : 3 ≤ L)
    (h0 : 0 ∈ D) (hf : F ⊆ Icc 1 (L-2)) (k : ℕ) (hk : 2 ≤ k) (ht : 2*k ≤ L+1) :
    (∑ T ∈ tails L D F, weight L D T) ≤ (∑ T ∈ pool L k D F, weight L D T) - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 1
    · subst k
      exact peel_one hL hf
    · have hk2 : 2 ≤ k := by omega
      have hi := ih hk2 (by omega)
      have hb := peel_bound (d:=k) (F:=F) hL hk2 (by omega) h0
      rw [peel] at hi
      omega

def OddWindow : Prop :=
  ∀ (r : ℕ) (D F : Finset ℕ), 1 ≤ r → 0 ∈ D →
    (∀ x ∈ F, r+1 ≤ x ∧ x ≤ 2*r-1) →
    (∑ T ∈ (tails (2*r+1) D F).filter (fun T => ∀ x ∈ T, r-3 ≤ x),
      weight (2*r+1) D T) ≤ -1

theorem odd_total (hw : OddWindow) {r : ℕ} {D F : Finset ℕ}
    (hr : 1 ≤ r) (h0 : 0 ∈ D) (hf : F ⊆ Icc 1 (2*r+1-2)) :
    (∑ T ∈ tails (2*r+1) D F, weight (2*r+1) D T) ≤ -1 := by
  by_cases hhi : ∀ x ∈ F, r+1 ≤ x ∧ x ≤ 2*r-1
  · have hb : (∑ T ∈ pool (2*r+1) (r-3) D F, weight (2*r+1) D T) ≤ -1 :=
      hw r D F hr h0 hhi
    by_cases hsmall : r-3 ≤ 1
    · rw [pool_small _ _ hsmall] at hb
      exact hb
    · have h := telescope (by omega) h0 hf (r-3) (by omega) (by omega)
      omega
  · have hnil : pool (2*r+1) (r+1) D F = ∅ := by
      apply filter_false_of_mem
      intro T hT hm
      apply hhi
      intro x hx
      have hsub := (mem_filter.mp hT).2.2.1
      have hx' := (mem_Icc.mp (hf hx)).2
      exact ⟨hm x (hsub hx),by omega⟩
    have h := telescope (by omega) h0 hf (r+1) (by omega) (by omega)
    simpa only [hnil, sum_empty, zero_sub] using h

theorem total_neg (hw : OddWindow) (L : ℕ) (D F : Finset ℕ)
    (hL : 3 ≤ L) (h0 : 0 ∈ D) (hf : F ⊆ Icc 1 (L-2)) :
    (∑ T ∈ tails L D F, weight L D T) ≤ -1 := by
  obtain ⟨r,he|he⟩ : ∃ r, L = 2*r ∨ L = 2*r+1 := by
    exact ⟨L/2, by omega⟩
  · subst L
    have h := telescope hL h0 hf r (by omega) (by omega)
    have h' := even_upper (F:=F) (r:=r) (by omega) h0
    omega
  · subst L
    exact odd_total hw (by omega) h0 hf

end TailSwitch

theorem tails_bound
    (odd_window : ∀ (r : ℕ) (D F : Finset ℕ), 1 ≤ r → 0 ∈ D →
      (∀ x ∈ F, r+1 ≤ x ∧ x ≤ 2*r-1) →
      (∑ T ∈ (tails (2*r+1) D F).filter (fun T => ∀ x ∈ T, r-3 ≤ x),
        weight (2*r+1) D T) ≤ -1) :
    ∀ (L : ℕ) (D F : Finset ℕ), 3 ≤ L → 0 ∈ D → F ⊆ Icc 1 (L-2) →
      (∑ T ∈ tails L D F, weight L D T) ≤ (if F = ∅ then -1 else 0) := by
  intro L D F hL h0 hf
  have h := TailSwitch.total_neg odd_window L D F hL h0 hf
  split <;> omega

end FP343
end

/- WinPack -/
namespace FP343.Win
open Finset
/-- 18-bit independent counters, indexed by arbitrary subsets of a k-element set. -/
def full (k : ℕ) := (1 <<< (18 * 2^k)) - 1
def dup (k a : ℕ) := a ||| (a <<< (18 * 2^k))
def lit : ℕ → ℕ → ℕ
| 0, _ => 0
| k+1, i => if i = k then full k <<< (18 * 2^k) else dup k (lit k i)
def rep : ℕ → ℕ → ℕ
| 0, v => v
| k+1, v => dup k (rep k v)
def zeta (k a : ℕ) : ℕ → ℕ
| 0 => a
| i+1 => let b := zeta k a i; b + ((b >>> (18*2^i)) &&& (full k ^^^ lit k i))
def any (f : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| i+1 => any f i ||| f i
def digit (a j : ℕ) := (a >>> (18*j)) % 2^18
theorem digit_lt (a j : ℕ) : digit a j < 2^18 := Nat.mod_lt _ (by decide)
theorem dbit (a j t : ℕ) : (digit a j).testBit t =
    (decide (t < 18) && a.testBit (18*j+t)) := by
  simp only [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
@[simp] theorem dzero (j : ℕ) : digit 0 j = 0 := by
  simp [digit, Nat.shiftRight_eq_div_pow]
theorem dand (a b j : ℕ) : digit (a &&& b) j = digit a j &&& digit b j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [dbit, Nat.testBit_and]
  by_cases h : t < 18 <;> simp [h]
theorem dor (a b j : ℕ) : digit (a ||| b) j = digit a j ||| digit b j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [dbit, Nat.testBit_or]
  by_cases h : t < 18 <;> simp [h]
theorem dxor (a b j : ℕ) : digit (a ^^^ b) j = digit a j ^^^ digit b j := by
  apply Nat.eq_of_testBit_eq; intro t
  simp only [dbit, Nat.testBit_xor]
  by_cases h : t < 18 <;> simp [h]
theorem dshr (a j i : ℕ) : digit (a >>> (18*i)) j = digit a (i+j) := by
  apply Nat.eq_of_testBit_eq; intro t
  simp [dbit, Nat.testBit_shiftRight, Nat.mul_add, Nat.add_assoc]
theorem dshl (a j i : ℕ) :
    digit (a <<< (18*i)) j = if i ≤ j then digit a (j-i) else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases h : i ≤ j
  · have p : 18*j+t ≥ 18*i := by omega
    have q : 18*j+t-18*i = 18*(j-i)+t := by omega
    simp [dbit, Nat.testBit_shiftLeft, h, p, q]
  · rw [if_neg h, dbit]
    by_cases e : t < 18
    · have p : ¬18*j+t ≥ 18*i := by omega
      simp [Nat.testBit_shiftLeft, p]
    · simp [e]
theorem dfull (j k : ℕ) : digit (full k) j = if j < 2^k then 2^18 - 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro t
  by_cases h : j < 2^k
  · by_cases e : t < 18
    · have p : 18*j+t < 18*2^k := by omega
      simp only [dbit, full, Nat.shiftLeft_eq, one_mul, if_pos h, Nat.testBit_two_pow_sub_one, p, e]; decide
    · simp only [dbit, if_pos h, Nat.testBit_two_pow_sub_one, e]; rfl
  · have p : ¬18*j+t < 18*2^k := by omega
    simp [dbit, full, Nat.shiftLeft_eq, p, h]
theorem drep {v : ℕ} (h : v < 2^18) (k j : ℕ) :
    digit (rep k v) j = if j < 2^k then v else 0 := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp [rep, digit]; exact h
    | succ j =>
      have hv : v < 2^(18*(j+1)) := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      simp [digit, rep, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hv]
  | succ k ih =>
    rw [rep, dup, dor, dshl, ih, Nat.pow_succ]
    by_cases p : 2^k ≤ j
    · rw [if_pos p, ih, if_neg (by omega : ¬ j < 2^k)]
      by_cases q : j < 2^k*2
      · simp [q, show j-2^k < 2^k by omega]
      · simp [q, show ¬j-2^k < 2^k by omega]
    · simp [p, show j < 2^k by omega, show j < 2^k * 2 by omega]
theorem dlit (k i j : ℕ) : digit (lit k i) j =
    if j < 2^k ∧ i < k ∧ j.testBit i = true then 2^18 - 1 else 0 := by
  induction k generalizing j with
  | zero => simp [lit]
  | succ k ih =>
    rw [lit]
    by_cases e : i = k
    · subst i
      rw [if_pos rfl, dshl]
      by_cases p : 2^k ≤ j
      · rw [if_pos p, dfull]
        by_cases q : j < 2^(k+1)
        · have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt p q
          rw [Nat.pow_succ] at q
          simp [Nat.pow_succ, b, q, show j - 2^k < 2^k by omega]
        · rw [Nat.pow_succ] at q
          simp [Nat.pow_succ, q, show ¬j - 2^k < 2^k by omega]
      · simp [p, Nat.testBit_lt_two_pow (by omega : j < 2^k)]
    · rw [if_neg e, dup, dor, dshl, ih, Nat.pow_succ 2 k]
      have hi : i < k + 1 ↔ i < k := by omega
      by_cases p : 2^k ≤ j
      · rw [if_pos p, ih, if_neg (by omega : ¬ (j < 2^k ∧ i < k ∧ j.testBit i = true))]
        by_cases q : i < k
        · have same : (j - 2^k).testBit i = j.testBit i := by
            have h := Nat.testBit_two_pow_add_gt q (j-2^k)
            rwa [Nat.add_sub_of_le p, eq_comm] at h
          simp [hi, q, same, show j-2^k < 2^k ↔ j < 2^k*2 by omega]
        · simp [q, hi]
      · simp [p, hi, show j < 2^k by omega, show j < 2^k*2 by omega]

def idx (A : Finset ℕ) : ℕ := ∑ i ∈ A, 2^i
theorem idx_bit (A : Finset ℕ) (i : ℕ) : (idx A).testBit i = true ↔ i ∈ A := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, idx, toFinset_bitIndices_sum_two_pow]
theorem idx_lt {k : ℕ} {A : Finset ℕ} (h : A ⊆ range k) : idx A < 2^k := by
  by_contra! q
  obtain ⟨i,hi,hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow q
  exact Nat.not_lt.mpr hi (mem_range.mp (h ((idx_bit A i).mp hb)))
theorem idx_inv {k j : ℕ} (h : j < 2^k) :
    ∃ A ⊆ range k, idx A = j := by
  refine ⟨j.bitIndices.toFinset, ?_, sum_toFinset_bitIndices_two_pow _⟩
  intro i hi
  rw [List.mem_toFinset] at hi
  rw [mem_range]
  by_contra! q
  exact h.not_ge ((Nat.pow_le_pow_right (by decide) q).trans (Nat.two_pow_le_of_mem_bitIndices hi))
theorem lit_idx {A : Finset ℕ} {k : ℕ} (h : A ⊆ range k) (i : ℕ) :
    digit (lit k i) (idx A) = if i ∈ A then 2^18-1 else 0 := by
  by_cases p : i ∈ A
  · simp [dlit, idx_lt h, idx_bit, p, mem_range.mp (h p)]
  · simp [dlit, idx_bit, p]
theorem no_carry {m a b : ℕ} (h : ∀ i < m, digit a i + digit b i < 2^18) :
    (a + b) >>> (18*m) = (a >>> (18*m)) + (b >>> (18*m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have aux (x : ℕ) : x >>> (18 * (m+1)) = (x >>> (18*m)) / 2^18 := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.mul_one,
        Nat.pow_add]
    unfold digit at h
    rw [aux, aux, aux, ih (fun i hi => h i (by omega)), Nat.add_div (by decide : 0 < 2^18),
      if_neg (Nat.not_le.mpr (h m (by omega))), Nat.add_zero]
theorem dadd {m a b : ℕ} (h : ∀ i ≤ m, digit a i + digit b i < 2^18) :
    digit (a+b) m = digit a m + digit b m := by
  unfold digit
  rw [no_carry (fun i hi => h i (by omega)), ← Nat.mod_add_mod, ← Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt (h m (by omega))
theorem and_full {v : ℕ} (hv : v < 2^18) : (2^18-1) &&& v = v := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hv]
theorem xor_comp {v : ℕ} (hv : v < 2^17) : (2^17-1) ^^^ v = 2^17 - (v+1) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hv]
  by_cases h : t < 17
  · simp [h]
  · have e : v.testBit t = false :=
      Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h,e]
theorem dstep {k i b : ℕ} {A : Finset ℕ} (h : A ⊆ range k) :
    digit ((b >>> (18*2^i)) &&& (full k ^^^ lit k i)) (idx A) =
    if i ∈ A then 0 else digit b (idx (insert i A)) := by
  rw [dand, dshr, dxor, dfull, if_pos (idx_lt h), lit_idx h]
  by_cases p : i ∈ A
  · simp [p]
  · have eq : idx (insert i A) = 2^i + idx A := sum_insert p
    rw [if_neg p, if_neg p, Nat.xor_zero, Nat.and_comm, and_full (digit_lt _ _), eq]
def box (k i : ℕ) (A : Finset ℕ) :=
  (range k).powerset.filter fun B => A ⊆ B ∧ ∀ j ∈ B, j < i ∨ j ∈ A

theorem box_step {A : Finset ℕ} (k i : ℕ) (f : Finset ℕ → ℕ) :
    ∑ B ∈ box k (i+1) A, f B = (∑ B ∈ box k i A, f B) +
      (if i ∈ A then 0 else ∑ B ∈ box k i (insert i A), f B) := by
  by_cases p : i ∈ A
  · have e : box k (i+1) A = box k i A := by
      ext B
      simp only [box, mem_filter, mem_powerset]
      constructor
      · rintro ⟨h,a,b⟩
        refine ⟨h,a,fun j hj => ?_⟩
        rcases b j hj with hj|hj
        · by_cases e : j = i
          · exact .inr (e ▸ p)
          · exact .inl (by omega)
        · exact .inr hj
      · rintro ⟨h,a,b⟩
        exact ⟨h,a,fun j hj => (b j hj).imp_left (by omega)⟩
    rw [e, if_pos p, Nat.add_zero]
  · have e : box k (i+1) A = box k i A ∪ box k i (insert i A) := by
      ext B
      simp only [box, mem_union, mem_filter, mem_powerset, insert_subset_iff, mem_insert]
      constructor
      · rintro ⟨h,a,b⟩
        by_cases q : i ∈ B
        · right
          refine ⟨h,⟨q,a⟩,fun j hj => ?_⟩
          rcases b j hj with x|x
          · by_cases je : j = i
            · exact .inr (.inl je)
            · exact .inl (by omega)
          · exact .inr (.inr x)
        · left
          refine ⟨h,a,fun j hj => ?_⟩
          have ne : j ≠ i := by rintro rfl; contradiction
          exact (b j hj).imp_left (by omega)
      · rintro (⟨h,a,b⟩|⟨h,⟨_,a⟩,b⟩)
        · exact ⟨h,a,fun j hj => (b j hj).imp_left (by omega)⟩
        · refine ⟨h,a,fun j hj => ?_⟩
          rcases b j hj with x|x|x
          · exact .inl (by omega)
          · exact .inl (by omega)
          · exact .inr x
    have dis : Disjoint (box k i A) (box k i (insert i A)) := by
      apply disjoint_left.mpr
      intro B h g
      exact p (((mem_filter.mp h).2.2 i ((mem_filter.mp g).2.1 (mem_insert_self _ _))).resolve_left
        (lt_irrefl _))
    rw [if_neg p, e, sum_union dis]

theorem zeta_info {a k : ℕ} (hk : k ≤ 14)
    (ha : ∀ A ⊆ range k, digit a (idx A) ≤ 6)
    (i : ℕ) (hi : i ≤ k) (A : Finset ℕ) (h : A ⊆ range k) :
    digit (zeta k a i) (idx A) ≤ 6 * 2^i ∧
    digit (zeta k a i) (idx A) = ∑ B ∈ box k i A, digit a (idx B) := by
  induction i generalizing A with
  | zero =>
    have e : box k 0 A = {A} := by
      ext B
      simp only [box, mem_filter, mem_powerset, mem_singleton]
      constructor
      · rintro ⟨_,u,v⟩
        exact Subset.antisymm (fun j hj => (v j hj).resolve_left (Nat.not_lt_zero _)) u
      · rintro rfl
        exact ⟨h,Subset.rfl,fun j hj => .inr hj⟩
    rw [zeta, e, sum_singleton]
    exact ⟨by simpa using ha A h, rfl⟩
  | succ i ih =>
    have bound : 6 * 2^i + 6 * 2^i < 2^18 := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ 13 by omega)
      omega
    have ins {B : Finset ℕ} (hB : B ⊆ range k) : insert i B ⊆ range k :=
      insert_subset_iff.mpr ⟨mem_range.mpr hi,hB⟩
    have ih' := ih (by omega)
    rw [zeta]
    rw [dadd, dstep h, box_step, Nat.pow_succ 2 i]
    · have iu := ih' A h
      have iv := ih' _ (ins h)
      split <;> constructor <;> omega
    · intro j hj
      obtain ⟨B,hB,rfl⟩ := idx_inv (hj.trans_lt (idx_lt h))
      rw [dstep hB]
      have iu := ih' B hB
      have iv := ih' _ (ins hB)
      split <;> omega
open scoped Classical
def Means (j m : ℕ) (P : Prop) : Prop := digit m j = if P then 2^18 - 1 else 0
theorem Means.congr {j m : ℕ} {P Q : Prop} (x : Means j m P) (e : P ↔ Q) :
    Means j m Q := (propext e) ▸ x
theorem Means.and {j a b : ℕ} {P Q : Prop} (p : Means j a P) (q : Means j b Q) :
    Means j (a &&& b) (P ∧ Q) := by
  unfold Means at *
  rw [dand, p, q]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
theorem Means.or {j a b : ℕ} {P Q : Prop} (p : Means j a P) (q : Means j b Q) :
    Means j (a ||| b) (P ∨ Q) := by
  unfold Means at *
  rw [dor, p, q]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
theorem Means.neg {j k a : ℕ} {P : Prop} (p : Means j a P) (h : j < 2^k) :
    Means j (full k ^^^ a) (¬P) := by
  unfold Means at *
  rw [dxor, dfull, if_pos h, p]
  by_cases hp : P <;> simp [hp]
theorem means_full {j k : ℕ} (h : j < 2^k) : Means j (full k) True := by
  simp [Means, dfull, h]
theorem means_zero (j : ℕ) : Means j 0 False := by simp [Means]
theorem means_any {j : ℕ} {f : ℕ → ℕ} {P : ℕ → Prop} {n : ℕ}
    (hf : ∀ i < n, Means j (f i) (P i)) :
    Means j (any f n) (∃ i < n, P i) := by
  induction n with
  | zero => simp [Means, any]
  | succ n ih =>
    rw [any]
    apply ((ih (fun i hi => hf i (by omega))).or (hf n (by omega))).congr
    constructor
    · rintro (⟨i,h,p⟩|p)
      · exact ⟨i,by omega,p⟩
      · exact ⟨n,by omega,p⟩
    · rintro ⟨i,h,p⟩
      by_cases e : i = n
      · exact .inr (e ▸ p)
      · exact .inl ⟨i,by omega,p⟩
def pick (k cond x y : ℕ) := (cond &&& x) ||| ((full k ^^^ cond) &&& y)
theorem Means.pick_digit {j k a : ℕ} {P : Prop} (p : Means j a P) (h : j < 2^k) (x y : ℕ) :
    digit (pick k a x y) j = if P then digit x j else digit y j := by
  unfold Means at p
  rw [pick, dor, dand, dand, dxor, dfull, if_pos h, p]
  by_cases hp : P
  · rw [if_pos hp, if_pos hp, and_full (digit_lt _ _), Nat.xor_self, Nat.zero_and, Nat.or_zero]
  · rw [if_neg hp, if_neg hp, Nat.zero_and, Nat.xor_zero, and_full (digit_lt _ _), Nat.zero_or]

def guard (k low : ℕ) :=
  rep k (2^17) &&& (full k ^^^ any (lit k) low)
def packedOK (k low a : ℕ) : Bool :=
  let s := zeta k a k
  let const := zeta k (rep k 4) k
  let g := guard k low
  ((s + (rep k (2^17-1) ^^^ const)) &&& g) == g

theorem means_lit {k : ℕ} {A : Finset ℕ} (h : A ⊆ range k) (i : ℕ) :
    Means (idx A) (lit k i) (i ∈ A) := by
  unfold Means
  rw [lit_idx h]
  split <;> simp_all
theorem guard_idx {k low : ℕ} {A : Finset ℕ} (h : A ⊆ range k)
    (hlo : ∀ i ∈ A, low ≤ i) :
    digit (guard k low) (idx A) = 2^17 := by
  have m : Means (idx A) (any (lit k) low) (∃ i < low, i ∈ A) :=
    means_any (P:=fun i => i ∈ A) fun i _ => means_lit h i
  have p : ¬∃ i < low, i ∈ A := by
    rintro ⟨i,hi,ih⟩
    exact hi.not_ge (hlo i ih)
  unfold Means at m
  rw [guard, dand, drep (by decide : 2^17 < 2^18), if_pos (idx_lt h), dxor, dfull,
      if_pos (idx_lt h), m, if_neg p, Nat.xor_zero]
  decide
theorem packed_sound {k low a : ℕ} (hk : k ≤ 14)
    (ha : ∀ A ⊆ range k, digit a (idx A) ≤ 6) (ok : packedOK k low a = true)
    (A : Finset ℕ) (h : A ⊆ range k) (hlo : ∀ i ∈ A, low ≤ i) :
    (∑ B ∈ (range k).powerset with A ⊆ B, ((4 : ℤ) - (digit a (idx B) : ℤ))) ≤ -1 := by
  let x := zeta k a k
  let y := zeta k (rep k 4) k
  let v := rep k (2^17-1) ^^^ y
  have hb : ∀ B ⊆ range k, digit (rep k 4) (idx B) ≤ 6 := by
    intro B hB
    rw [drep (by decide : 4 < 2^18), if_pos (idx_lt hB)]
    decide
  have xa := zeta_info hk ha k le_rfl
  have yb := zeta_info hk hb k le_rfl
  have bound : 6 * 2^k < 2^17 := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hk
    omega
  have dv {B : Finset ℕ} (hB : B ⊆ range k) :
      digit v (idx B) = 2^17 - (digit y (idx B)+1) := by
    unfold v
    rw [dxor, drep (by decide : 2^17-1 < 2^18), if_pos (idx_lt hB)]
    exact xor_comp ((yb B hB).1.trans_lt bound)
  have eq : (x + v) &&& guard k low = guard k low := by
    exact beq_iff_eq.mp ok
  have ed := congrArg (fun t => digit t (idx A)) eq
  change digit ((x + v) &&& guard k low) (idx A) = digit (guard k low) (idx A) at ed
  rw [dand, guard_idx h hlo, dadd, dv h] at ed
  · have hi : digit x (idx A) + (2^17 - (digit y (idx A) + 1)) ≥ 2^17 := by
      apply Nat.ge_two_pow_of_testBit
      have t := congrArg (fun z : ℕ => z.testBit 17) ed
      simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at t
      exact t
    have E : box k k A = (range k).powerset.filter (A ⊆ ·) := by
      ext B
      simp only [box, mem_filter, mem_powerset]
      exact ⟨fun u => ⟨u.1,u.2.1⟩, fun u => ⟨u.1,u.2,fun j hj => .inl (mem_range.mp (u.1 hj))⟩⟩
    have ey : digit y (idx A) = ∑ _B ∈ box k k A, (4 : ℕ) := by
      rw [show y = zeta k (rep k 4) k from rfl, (yb A h).2]
      apply sum_congr rfl
      intro B hB
      rw [drep (by decide : 4 < 2^18), if_pos (idx_lt (mem_powerset.mp (mem_filter.mp hB).1))]
    have ex : digit x (idx A) = ∑ B ∈ box k k A, digit a (idx B) := (xa A h).2
    have by' : digit y (idx A) < 2^17 := (yb A h).1.trans_lt bound
    rw [← E, sum_sub_distrib, ← Nat.cast_sum, ← ex]
    have ey' : (∑ _B ∈ box k k A, (4 : ℤ)) = (digit y (idx A) : ℤ) := by
      rw [ey, Nat.cast_sum]
      simp
    rw [ey']
    omega
  · intro j hj
    obtain ⟨B,hB,rfl⟩ := idx_inv (hj.trans_lt (idx_lt h))
    rw [dv hB]
    have : digit x (idx B) < 2^17 := (xa B hB).1.trans_lt bound
    omega
end FP343.Win

/- WinCircuit -/
namespace FP343.Win
open Finset

def pair (k t : ℕ) := any (fun i => lit k i &&& lit k (t-i)) (t+1)
def hit (k D t : ℕ) := any (fun d => if D.testBit d then pair k (t-d) else 0) (t+1)
def val (k D l t : ℕ) :=
  let bad := any (fun i => hit k D i &&& (full k ^^^ lit k (l+i))) (t-1)
  let valid := (full k ^^^ bad) &&& (if 8 ≤ l then full k else any (lit k) k)
  let U := hit k D (t-1)
  let V := hit k D t ||| if l = 1 then lit k 0 else 0
  let I := lit k (k-1)
  pick k valid
    (pick k U (pick k V (rep k 5) (rep k 4))
      (pick k V (pick k I (rep k 6) (rep k 5)) (pick k I (rep k 3) (rep k 2))))
    (rep k 4)

def bot (r : ℕ) := max 1 (r-3)
def wid (r : ℕ) := 2*r - bot r
def splitAt (r : ℕ) := r+1 - bot r
def goal (r : ℕ) := 2*r+1 - 2*bot r

def verify (r m : ℕ) : Bool :=
  packedOK (wid r) (splitAt r) (val (wid r) (2*m+1) (bot r) (goal r))
def allD (r : ℕ) : ℕ → Bool
| 0 => true
| n+1 => verify r n && allD r n

def enc (D : Finset ℕ) := idx (D.filter (· < 8))

open scoped Classical

def Good (l t : ℕ) (D B : Finset ℕ) : Prop :=
  (∀ i < t-1, Hit D B i → l+i ∈ B) ∧ (8 ≤ l ∨ B.Nonempty)
def Vflag (l t : ℕ) (D B : Finset ℕ) : Prop := Hit D B t ∨ (l = 1 ∧ 0 ∈ B)
noncomputable def wt (k l t : ℕ) (D B : Finset ℕ) : ℤ :=
  if Hit D B (t-1) then
    if Vflag l t D B then -1 else 0
  else 2 - (if k-1 ∈ B then 1 else 0) - (if Vflag l t D B then 3 else 0)
noncomputable def windows (r : ℕ) (D F : Finset ℕ) :=
  ((range (wid r)).powerset.filter (F ⊆ ·)).filter (Good (bot r) (goal r) D)
theorem means_pair {k : ℕ} {B : Finset ℕ} (h : B ⊆ range k) (t : ℕ) :
    Means (idx B) (pair k t) (∃ i ∈ B, ∃ j ∈ B, i+j=t) := by
  unfold pair
  have m := means_any (n:=t+1) (f:=fun i => lit k i &&& lit k (t-i))
    (P:=fun i => i ∈ B ∧ t-i ∈ B)
    (fun i _ => (means_lit h i).and (means_lit h (t-i)))
  apply m.congr
  constructor
  · rintro ⟨i,hi,p,q⟩
    exact ⟨i,p,t-i,q,by omega⟩
  · rintro ⟨i,p,j,q,e⟩
    exact ⟨i,by omega,p,by rwa [show t-i=j by omega]⟩

theorem means_hit {k : ℕ} {B : Finset ℕ} (h : B ⊆ range k) (D : Finset ℕ)
    {t : ℕ} (ht : t ≤ 7) : Means (idx B) (hit k (enc D) t) (Hit D B t) := by
  unfold hit
  have m : Means (idx B)
      (any (fun d => if (enc D).testBit d then pair k (t-d) else 0) (t+1))
      (∃ d < t+1, d ∈ D ∧ ∃ i ∈ B, ∃ j ∈ B, i+j=t-d) := by
    apply means_any (P:=fun d => d ∈ D ∧ ∃ i ∈ B, ∃ j ∈ B, i+j=t-d)
    intro d hd
    have e : (enc D).testBit d = true ↔ d ∈ D := by
      rw [enc,idx_bit,mem_filter]
      simp [show d < 8 by omega]
    split
    · rename_i p
      exact (means_pair h _).congr (by simp [e.mp p])
    · rename_i p
      exact (means_zero _).congr (by simp [mt e.mpr p])
  apply m.congr
  constructor
  · rintro ⟨d,hd,p,i,hi,j,hj,q⟩
    exact ⟨i,hi,j,hj,d,p,by omega⟩
  · rintro ⟨i,hi,j,hj,d,p,q⟩
    exact ⟨d,by omega,p,i,hi,j,hj,by omega⟩

theorem means_good {k : ℕ} {B : Finset ℕ} (h : B ⊆ range k) (l : ℕ) (D : Finset ℕ)
    {t : ℕ} (ht : t ≤ 7) : Means (idx B)
    ((full k ^^^ any (fun i => hit k (enc D) i &&& (full k ^^^ lit k (l+i))) (t-1)) &&&
      if 8 ≤ l then full k else any (lit k) k)
    (Good l t D B) := by
  have hm : Means (idx B) (any (fun i => hit k (enc D) i &&& (full k ^^^ lit k (l+i))) (t-1))
      (∃ i < t-1, Hit D B i ∧ l+i ∉ B) :=
    means_any (P:=fun i => Hit D B i ∧ l+i ∉ B)
      fun i hi => (means_hit h D (by omega : i ≤ 7)).and ((means_lit h _).neg (idx_lt h))
  have hn : Means (idx B) (if 8 ≤ l then full k else any (lit k) k)
      (8 ≤ l ∨ B.Nonempty) := by
    split
    · rename_i p; exact (means_full (idx_lt h)).congr (by simp [p])
    · rename_i p
      have m := means_any (n:=k) (f:=lit k) (P:=fun i => i ∈ B) (fun i _ => means_lit h i)
      apply m.congr
      rw [or_iff_right p]
      exact ⟨fun ⟨i,_,a⟩ => ⟨i,a⟩,fun ⟨i,a⟩ => ⟨i,mem_range.mp (h a),a⟩⟩
  apply ((hm.neg (idx_lt h)).and hn).congr
  simp [Good]

theorem means_vflag {k : ℕ} {B : Finset ℕ} (h : B ⊆ range k) (l : ℕ) (D : Finset ℕ)
    {t : ℕ} (ht : t ≤ 7) : Means (idx B)
    (hit k (enc D) t ||| if l = 1 then lit k 0 else 0) (Vflag l t D B) := by
  apply (means_hit h D ht).or
  split
  · rename_i p; exact (means_lit h _).congr (by simp [p])
  · rename_i p; exact (means_zero _).congr (by simp [p])
theorem val_spec {k : ℕ} {B : Finset ℕ} (h : B ⊆ range k) (l : ℕ) (D : Finset ℕ)
    {t : ℕ} (ht : t ≤ 7) :
    let d := digit (val k (enc D) l t) (idx B)
    d ≤ 6 ∧ (4 : ℤ) - d = if Good l t D B then wt k l t D B else 0 := by
  have hm := means_good h l D ht
  have hu := means_hit h D (show t-1 ≤ 7 by omega)
  have hv := means_vflag h l D ht
  have hi := means_lit h (k-1)
  have b := idx_lt h
  dsimp only [val]
  rw [hm.pick_digit b, hu.pick_digit b, hv.pick_digit b, hv.pick_digit b,
    hi.pick_digit b, hi.pick_digit b]
  simp only [drep (by decide : 2 < 2^18), drep (by decide : 3 < 2^18),
    drep (by decide : 4 < 2^18), drep (by decide : 5 < 2^18), drep (by decide : 6 < 2^18),
    if_pos b, wt]
  split_ifs <;> decide

theorem allD_elim {r n : ℕ} (h : allD r n = true) (m : ℕ) (hm : m < n) :
    verify r m = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allD, Bool.and_eq_true] at h
    by_cases e : m = n
    · rw [e]; exact h.1
    · exact ih h.2 (by omega)

theorem cert_sound {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 11)
    (cert : allD r 128 = true) (D F : Finset ℕ)
    (hD : 0 ∈ D) (hF : F ⊆ range (wid r)) (hlo : ∀ i ∈ F, splitAt r ≤ i) :
    (∑ B ∈ windows r D F, wt (wid r) (bot r) (goal r) D B) ≤ -1 := by
  have de : enc D < 2^8 :=
    idx_lt (k:=8) (by intro x hx; exact mem_range.mpr (mem_filter.mp hx).2)
  have e : enc D % 2 = 1 := by
    rw [Nat.mod_two_eq_one_iff_testBit_zero,enc,idx_bit]
    exact mem_filter.mpr ⟨hD,by decide⟩
  have ok := allD_elim cert (enc D / 2) (by omega)
  rw [verify, show 2*(enc D / 2)+1 = enc D by omega] at ok
  have hw : wid r ≤ 14 := by unfold wid bot; omega
  have ht : goal r ≤ 7 := by unfold goal bot; omega
  have a := packed_sound hw (fun _ h => (val_spec h (bot r) D ht).1) ok F hF hlo
  rw [windows, sum_filter]
  apply le_trans _ a
  apply le_of_eq
  apply sum_congr rfl
  intro B hB
  exact (val_spec (mem_powerset.mp (mem_filter.mp hB).1) (bot r) D ht).2.symm

/- Each block checks all 128 choices of D, and all allowed F in parallel. -/
private theorem block1 : allD 1 128 = true := by decide +kernel
private theorem block2 : allD 2 128 = true := by decide +kernel
private theorem block3 : allD 3 128 = true := by decide +kernel
private theorem block4 : allD 4 128 = true := by decide +kernel
private theorem block5 : allD 5 128 = true := by decide +kernel
private theorem block6 : allD 6 128 = true := by decide +kernel
private theorem block7 : allD 7 128 = true := by decide +kernel
private theorem block8 : allD 8 128 = true := by decide +kernel
private theorem block9 : allD 9 128 = true := by decide +kernel
private theorem block10 : allD 10 128 = true := by decide +kernel
private theorem block11 : allD 11 128 = true := by decide +kernel

theorem windows_neg {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ 11) (D F : Finset ℕ)
    (hD : 0 ∈ D) (hF : F ⊆ range (wid r)) (hlo : ∀ i ∈ F, splitAt r ≤ i) :
    (∑ B ∈ windows r D F, wt (wid r) (bot r) (goal r) D B) ≤ -1 := by
  apply cert_sound hr hr' _ D F hD hF hlo
  have h : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
end FP343.Win

/- Window -/
namespace FP343.Win
open Finset
open scoped Classical

/- For r ≥ 11 the bottom eight positions, which may occur as summands,
   and the top six, which may be forced, are the only positions needed.
   For all smaller r the same map just reindexes the entire interval. -/
def cap (r : ℕ) := min r 11
def region (r : ℕ) := Icc (bot r) (2*r-1)
def loc (r i : ℕ) := bot r + i + if i ≤ goal (cap r) then 0 else r - cap r
def spots (r : ℕ) := (range (wid (cap r))).image (loc r)
def gap (r : ℕ) := region r \ spots r
def project (r : ℕ) (T : Finset ℕ) := (range (wid (cap r))).filter (fun i => loc r i ∈ T)
def glue (r : ℕ) (H B : Finset ℕ) := H ∪ (B.image (loc r))
def middle (r : ℕ) (F : Finset ℕ) :=
  (gap r).powerset.filter fun H => F ∩ gap r ⊆ H

def ClosedAt (r : ℕ) (D T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ c ∈ D, x+y+c ≤ 2*r-1 → x+y+c ∈ T
noncomputable def aug (r : ℕ) (D F : Finset ℕ) :=
  (region r).powerset.filter fun T => (11 ≤ r ∨ T.Nonempty) ∧ F ⊆ T ∧ ClosedAt r D T
theorem loc_inj (r : ℕ) : Function.Injective (loc r) := by
  intro i j h
  unfold loc at h
  split_ifs at h <;> omega

theorem loc_mem {r i : ℕ} (hi : i < wid (cap r)) : loc r i ∈ region r := by
  rw [region,mem_Icc]
  unfold loc wid goal cap bot at *
  split <;> omega
theorem proj_sub (r : ℕ) (T : Finset ℕ) : project r T ⊆ range (wid (cap r)) :=
  filter_subset _ _
theorem proj_mem {r i : ℕ} {T : Finset ℕ} (hi : i < wid (cap r)) :
    i ∈ project r T ↔ loc r i ∈ T := by
  simp [project,hi]
theorem loc_gap {r i : ℕ} (hi : i ∈ range (wid (cap r))) : loc r i ∉ gap r :=
  fun p => (mem_sdiff.mp p).2 (mem_image_of_mem _ hi)
theorem loc_low {r i : ℕ} (h : r+1 ≤ loc r i) :
    splitAt (cap r) ≤ i := by
  unfold loc goal splitAt cap bot at *
  split at h <;> omega
theorem short_proj {r : ℕ} (hr : 1 ≤ r) (hs : r ≤ 11) {T : Finset ℕ}
    (hT : T ⊆ region r) (h : T.Nonempty) : (project r T).Nonempty := by
  obtain ⟨x,hx⟩ := h
  have hm := mem_Icc.mp (hT hx)
  have e : cap r = r := by unfold cap; omega
  have hi : x - bot r < wid (cap r) := by rw [e, wid]; omega
  refine ⟨x-bot r, (proj_mem hi).mpr ?_⟩
  have he : loc r (x-bot r) = x := by unfold loc; rw [e]; split <;> omega
  rwa [he]

theorem delta {r : ℕ} (hr : 1 ≤ r) :
    2*bot r + goal (cap r) = 2*r+1 ∧ 1 ≤ goal (cap r) ∧ 1 ≤ wid (cap r) := by
  unfold goal wid cap bot
  omega
theorem output_loc {r i : ℕ} (hr : 1 ≤ r) (hi : i < goal (cap r)-1) :
    bot (cap r)+i < wid (cap r) ∧ loc r (bot (cap r)+i) = 2*bot r+i := by
  unfold loc goal wid cap bot at *
  split <;> omega
theorem last_loc {r : ℕ} (hr : 1 ≤ r) :
    loc r (wid (cap r)-1) = 2*r-1 := by
  unfold loc wid goal cap bot
  split <;> omega
theorem small_loc {r i : ℕ} (hi : i ≤ goal (cap r)) :
    loc r i = bot r + i := by simp [loc,hi]
theorem small_inv {r x : ℕ} {T : Finset ℕ} (hT : T ⊆ region r) (hx : x ∈ T)
    (hs : x ≤ bot r + goal (cap r)) :
    x - bot r ∈ project r T := by
  have hm := mem_Icc.mp (hT hx)
  have hi : x - bot r < wid (cap r) := by
    unfold goal wid cap bot at *
    omega
  rw [proj_mem hi, small_loc (by omega), Nat.add_sub_of_le hm.1]
  exact hx

theorem hit_project {r i : ℕ} {T : Finset ℕ} (hT : T ⊆ region r)
    (hi : i ≤ goal (cap r)) (D : Finset ℕ) :
    Hit D T (2*bot r+i) ↔ Hit D (project r T) i := by
  constructor
  · rintro ⟨x,hx,y,hy,c,hc,e⟩
    have mx := mem_Icc.mp (hT hx)
    have my := mem_Icc.mp (hT hy)
    exact ⟨x-bot r,small_inv hT hx (by omega),y-bot r,small_inv hT hy (by omega),
           c,hc,by omega⟩
  · rintro ⟨x,hx,y,hy,c,hc,e⟩
    refine ⟨loc r x,(mem_filter.mp hx).2,loc r y,(mem_filter.mp hy).2,c,hc,?_⟩
    rw [small_loc (show x ≤ goal (cap r) by omega), small_loc (show y ≤ goal (cap r) by omega)]
    omega

theorem closed_project {r : ℕ} (hr : 1 ≤ r) {T : Finset ℕ} (hT : T ⊆ region r)
    (D : Finset ℕ) :
    ClosedAt r D T ↔ ∀ i < goal (cap r)-1, Hit D (project r T) i → bot (cap r)+i ∈ project r T := by
  have hd := delta hr
  constructor
  · intro h i hi u
    have q := output_loc hr hi
    rw [proj_mem q.1, q.2]
    obtain ⟨x,hx,y,hy,c,hc,e⟩ := (hit_project hT (by omega : i ≤ goal (cap r)) D).mpr u
    rw [←e]
    exact h x hx y hy c hc (by omega)
  · intro h x hx y hy c hc bound
    have mx := mem_Icc.mp (hT hx)
    have my := mem_Icc.mp (hT hy)
    let i := x+y+c-2*bot r
    have e : x+y+c = 2*bot r+i := by unfold i; omega
    have hi : i < goal (cap r)-1 := by omega
    have raw : Hit D T (2*bot r+i) := ⟨x,hx,y,hy,c,hc,e⟩
    have v := h i hi ((hit_project hT (by omega : i ≤ goal (cap r)) D).mp raw)
    have q := output_loc hr hi
    rwa [proj_mem q.1, q.2, ←e] at v

theorem good_project {r : ℕ} (hr : 1 ≤ r) {T : Finset ℕ} (hT : T ⊆ region r)
    (D : Finset ℕ) :
    Good (bot (cap r)) (goal (cap r)) D (project r T) ↔
    (11 ≤ r ∨ T.Nonempty) ∧ ClosedAt r D T := by
  rw [Good, ←closed_project hr hT D, and_comm]
  have e : 8 ≤ bot (cap r) ↔ 11 ≤ r := by unfold bot cap; omega
  rw [e]
  apply and_congr_left'
  by_cases h : 11 ≤ r
  · simp [h]
  simp only [h,false_or]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨loc r i,(mem_filter.mp hi).2⟩
  · exact short_proj hr (by omega) hT

theorem weight_project {r : ℕ} (hr : 1 ≤ r) {T : Finset ℕ} (hT : T ⊆ region r)
    (D : Finset ℕ) :
    weight (2*r+1) D T =
      wt (wid (cap r)) (bot (cap r)) (goal (cap r)) D (project r T) := by
  have hd := delta hr
  have h1 : 1 ∈ T ↔ (bot (cap r) = 1 ∧ 0 ∈ project r T) := by
    rw [proj_mem (by omega : 0 < wid (cap r)), small_loc (by omega : 0 ≤ goal (cap r)), Nat.add_zero]
    constructor
    · intro h
      have m := mem_Icc.mp (hT h)
      have e : bot r = 1 ∧ bot (cap r) = 1 := by unfold bot cap at *; omega
      exact ⟨e.2,by rwa [e.1]⟩
    · rintro ⟨p,q⟩
      have e : bot r = 1 := by unfold bot cap at *; omega
      rwa [e] at q
  have u := hit_project hT (show goal (cap r)-1 ≤ goal (cap r) by omega) D
  rw [show 2*bot r+(goal (cap r)-1) = 2*r+1-1 by omega] at u
  have v := hit_project hT (le_refl (goal (cap r))) D
  rw [hd.1] at v
  have z : wid (cap r)-1 ∈ project r T ↔ 2*r+1-2 ∈ T := by
    rw [proj_mem (by omega : wid (cap r)-1 < wid (cap r)), last_loc hr]
    rfl
  by_cases p : Hit D (project r T) (goal (cap r)) ∨ (bot (cap r) = 1 ∧ 0 ∈ project r T) <;>
    simp only [weight,wt,Vflag,u,v,h1,z,p,if_true,if_false]

theorem glue_sub {r : ℕ} {H B : Finset ℕ}
    (hh : H ⊆ gap r) (hb : B ⊆ range (wid (cap r))) : glue r H B ⊆ region r := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact (mem_sdiff.mp (hh h)).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact loc_mem (mem_range.mp (hb hi))

theorem project_glue {r : ℕ} {H B : Finset ℕ}
    (hh : H ⊆ gap r) (hb : B ⊆ range (wid (cap r))) : project r (glue r H B) = B := by
  ext i
  rw [project,mem_filter,glue,mem_union,mem_image]
  constructor
  · rintro ⟨p,h|⟨j,q,e⟩⟩
    · exact (loc_gap p (hh h)).elim
    · exact (loc_inj r e) ▸ q
  · intro p
    exact ⟨hb p,.inr ⟨i,p,rfl⟩⟩

theorem middle_glue {r : ℕ} {H B : Finset ℕ}
    (hh : H ⊆ gap r) (hb : B ⊆ range (wid (cap r))) : glue r H B ∩ gap r = H := by
  ext x
  rw [glue, mem_inter, mem_union,mem_image]
  constructor
  · rintro ⟨h|⟨j,q,rfl⟩,g⟩
    · exact h
    · exact (loc_gap (hb q) g).elim
  · intro h; exact ⟨.inl h,hh h⟩

theorem glue_project {r : ℕ} {T : Finset ℕ} (hT : T ⊆ region r) :
    glue r (T ∩ gap r) (project r T) = T := by
  ext x
  rw [glue,mem_union,mem_inter,mem_image]
  constructor
  · rintro (⟨h,_⟩|⟨i,hi,rfl⟩)
    · exact h
    · exact (mem_filter.mp hi).2
  · intro h
    by_cases p : x ∈ spots r
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp p
      exact .inr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
    · exact .inl ⟨h,mem_sdiff.mpr ⟨hT h,p⟩⟩

theorem project_mono {F T : Finset ℕ} (r : ℕ) (h : F ⊆ T) :
    project r F ⊆ project r T := by
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,h (mem_filter.mp hi).2⟩

theorem aug_product {r : ℕ} (hr : 1 ≤ r) (D F : Finset ℕ)
    (hF : F ⊆ region r) :
    ∑ T ∈ aug r D F, weight (2*r+1) D T =
    ∑ p ∈ (middle r F) ×ˢ (windows (cap r) D (project r F)),
      wt (wid (cap r)) (bot (cap r)) (goal (cap r)) D p.2 := by
  refine sum_bij' (fun T _ => (T ∩ gap r, project r T)) (fun p _ => glue r p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro T h
    obtain ⟨hT,ne,ft,ct⟩ := mem_filter.mp h
    apply mem_product.mpr
    constructor
    · exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
        fun x hx => mem_inter.mpr ⟨ft (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (proj_sub r T),project_mono r ft⟩,
        (good_project hr (mem_powerset.mp hT) D).mpr ⟨ne,ct⟩⟩
  · rintro ⟨H,B⟩ h
    obtain ⟨hh,hb⟩ := mem_product.mp h
    obtain ⟨hg,fh⟩ := mem_filter.mp hh
    obtain ⟨hb',good⟩ := mem_filter.mp hb
    obtain ⟨br,fb⟩ := mem_filter.mp hb'
    have g := mem_powerset.mp hg
    have b := mem_powerset.mp br
    have s := glue_sub g b
    have ne := (good_project hr s D).mp (by rwa [project_glue g b])
    refine mem_filter.mpr ⟨mem_powerset.mpr s,ne.1,?_,ne.2⟩
    change F ⊆ glue r H B
    rw [← glue_project hF]
    exact union_subset_union fh (image_mono _ fb)
  · intro T ht
    exact glue_project (mem_powerset.mp (mem_filter.mp ht).1)
  · rintro ⟨H,B⟩ h
    obtain ⟨hh,hb⟩ := mem_product.mp h
    have g := mem_powerset.mp (mem_filter.mp hh).1
    have b := mem_powerset.mp (mem_filter.mp (mem_filter.mp hb).1).1
    exact Prod.ext (middle_glue g b) (project_glue g b)
  · intro T ht
    exact weight_project hr (mem_powerset.mp (mem_filter.mp ht).1) D

theorem aug_neg (r : ℕ) (D F : Finset ℕ) (hr : 1 ≤ r) (hD : 0 ∈ D)
    (hF : ∀ x ∈ F, r+1 ≤ x ∧ x ≤ 2*r-1) :
    (∑ T ∈ aug r D F, weight (2*r+1) D T) ≤ -1 := by
  have hreg : F ⊆ region r := by
    intro x hx
    have q := hF x hx
    rw [region,mem_Icc,bot]
    omega
  have hlo : ∀ i ∈ project r F, splitAt (cap r) ≤ i :=
    fun i hi => loc_low (hF _ (mem_filter.mp hi).2).1
  have h := windows_neg (r:=cap r) (by unfold cap; omega) (by unfold cap; omega)
    D (project r F) hD (proj_sub r F) hlo
  have cnt : 0 < (middle r F).card := by
    apply card_pos.mpr
    exact ⟨gap r,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,inter_subset_right⟩⟩
  rw [aug_product hr D F hreg, sum_product]
  apply le_trans (b:=∑ _H ∈ middle r F, (-1:ℤ))
  · exact sum_le_sum fun _ _ => h
  · simp only [sum_const, nsmul_eq_mul]
    omega

theorem augment (r : ℕ) (D F : Finset ℕ) :
    (∑ T ∈ (tails (2*r+1) D F).filter (fun T => ∀ x ∈ T, r-3 ≤ x), weight (2*r+1) D T) ≤
    ∑ T ∈ aug r D F, weight (2*r+1) D T := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro T h
    obtain ⟨t,g⟩ := mem_filter.mp h
    obtain ⟨b,n,f,c⟩ := mem_filter.mp t
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,.inr n,f,c⟩
    intro x hx
    have p := mem_Icc.mp ((mem_powerset.mp b) hx)
    have q := g x hx
    rw [region,mem_Icc,bot]
    omega
  · intro T h hn
    obtain ⟨b,_,f,c⟩ := mem_filter.mp h
    have aux : ∀ x ∈ T, 1 ≤ x ∧ x ≤ 2*r+1-2 ∧ r-3 ≤ x := by
      intro x hx
      have e := mem_Icc.mp ((mem_powerset.mp b) hx)
      unfold bot at e
      omega
    have e : T = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      intro n
      refine hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,n,f,c⟩,?_⟩)
      · intro x hx
        exact mem_Icc.mpr ⟨(aux x hx).1,(aux x hx).2.1⟩
      · exact fun x hx => (aux x hx).2.2
    simp [e,weight,Hit]

end FP343.Win

namespace FP343
open Finset
theorem odd_window (r : ℕ) (D F : Finset ℕ) (hr : 1 ≤ r) (hD : 0 ∈ D)
    (hF : ∀ x ∈ F, r+1 ≤ x ∧ x ≤ 2*r-1) :
    (∑ T ∈ (tails (2*r+1) D F).filter (fun T => ∀ x ∈ T, r-3 ≤ x), weight (2*r+1) D T) ≤ -1 :=
  (Win.augment r D F).trans (Win.aug_neg r D F hr hD hF)
end FP343

theorem oma_root_main_oeis_a343419 : type_of% @OMA.S_oeis_a343419.main :=
  FP343.bridge FP343.realize (FP343.count_all (FP343.tails_bound FP343.odd_window))

-- ===== Step tail =====
-- The reduction reductions/oeis-a343419.R1.lean proves `necessity_of_hyps : main → H1 ∧ H2`; its private
-- helper lemmas are not reachable from an importing module, so they are copied verbatim below inside a
-- fresh namespace, and the H2 branch of necessity_of_hyps is replayed against the root proof above.
namespace OMA_tail_a343419_R1_H2

private lemma mem_diffSet_iff (n : ℕ) (σ : Equiv.Perm (Fin n)) (z : ℤ) :
    z ∈ OMA.S_oeis_a343419.diffSet n σ ↔
      ∃ i j : Fin n, i ≤ j ∧ ((σ i : ℕ) : ℤ) - ((σ j : ℕ) : ℤ) = z := by
  unfold OMA.S_oeis_a343419.diffSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

private lemma diffSet_revPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    OMA.S_oeis_a343419.diffSet n (Fin.revPerm.trans σ) =
      (OMA.S_oeis_a343419.diffSet n σ).image (fun z : ℤ => -z) := by
  ext z
  simp only [Finset.mem_image, mem_diffSet_iff, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    refine ⟨-(z), ⟨j.rev, i.rev, Fin.rev_le_rev.mpr hij, ?_⟩, neg_neg z⟩
    linarith
  · rintro ⟨w, ⟨i, j, hij, hw⟩, rfl⟩
    refine ⟨j.rev, i.rev, Fin.rev_le_rev.mpr hij, ?_⟩
    rw [Fin.rev_rev, Fin.rev_rev]
    linarith

private lemma neg_image_involutive (D : Finset ℤ) :
    (D.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) = D := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hz
    exact ⟨-z, ⟨z, hz, rfl⟩, neg_neg z⟩

private lemma diameter_sign_dichotomy {n : ℕ} (hn2 : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (- ((n - 1 : ℕ) : ℤ) ∈ OMA.S_oeis_a343419.diffSet n σ) ↔
      ¬ (((n - 1 : ℕ) : ℤ) ∈ OMA.S_oeis_a343419.diffSet n σ) := by
  let u₀ : Fin n := ⟨0, by omega⟩
  let u₁ : Fin n := ⟨n - 1, by omega⟩
  have hu_ne : u₀ ≠ u₁ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [u₀, u₁] at hv
    omega
  have hpos_ne : σ.symm u₀ ≠ σ.symm u₁ := fun h => hu_ne (σ.symm.injective h)
  rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
  · constructor
    · intro _ hpos
      rw [mem_diffSet_iff] at hpos
      rcases hpos with ⟨i, j, hij, heq⟩
      have hi_lt : (σ i : ℕ) < n := (σ i).isLt
      have hj_lt : (σ j : ℕ) < n := (σ j).isLt
      have hi_eq : σ i = u₁ := by
        ext
        dsimp [u₁]
        omega
      have hj_eq : σ j = u₀ := by
        ext
        dsimp [u₀]
        omega
      have hi_symm : i = σ.symm u₁ := by rw [← hi_eq, Equiv.symm_apply_apply]
      have hj_symm : j = σ.symm u₀ := by rw [← hj_eq, Equiv.symm_apply_apply]
      rw [hi_symm, hj_symm] at hij
      exact not_le_of_gt hlt hij
    · intro _
      rw [mem_diffSet_iff]
      refine ⟨σ.symm u₀, σ.symm u₁, le_of_lt hlt, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp [u₀, u₁]
      omega
  · constructor
    · intro hneg
      exfalso
      rw [mem_diffSet_iff] at hneg
      rcases hneg with ⟨i, j, hij, heq⟩
      have hi_lt : (σ i : ℕ) < n := (σ i).isLt
      have hj_lt : (σ j : ℕ) < n := (σ j).isLt
      have hi_eq : σ i = u₀ := by
        ext
        dsimp [u₀]
        omega
      have hj_eq : σ j = u₁ := by
        ext
        dsimp [u₁]
        omega
      have hi_symm : i = σ.symm u₀ := by rw [← hi_eq, Equiv.symm_apply_apply]
      have hj_symm : j = σ.symm u₁ := by rw [← hj_eq, Equiv.symm_apply_apply]
      rw [hi_symm, hj_symm] at hij
      exact not_le_of_gt hgt hij
    · intro hnot_pos
      exfalso
      apply hnot_pos
      rw [mem_diffSet_iff]
      refine ⟨σ.symm u₁, σ.symm u₀, le_of_lt hgt, ?_⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp [u₀, u₁]
      omega

private noncomputable def negHalf (n : ℕ) : Finset (Finset ℤ) :=
  (((Finset.univ : Finset (Equiv.Perm (Fin n))).image
    (OMA.S_oeis_a343419.diffSet n)).filter
      fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)

private lemma a343419_eq_two_mul_negHalf {n : ℕ} (hn2 : 2 ≤ n) :
    OMA.S_oeis_a343419.a343419 n = 2 * (negHalf n).card := by
  unfold OMA.S_oeis_a343419.a343419 negHalf
  set allD := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (OMA.S_oeis_a343419.diffSet n)
  let negD := allD.filter (fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)
  let posD := allD.filter (fun D => ¬ (- ((n - 1 : ℕ) : ℤ) ∈ D))
  have hsplit : allD.card = negD.card + posD.card :=
    (Finset.card_filter_add_card_filter_not (fun D => - ((n - 1 : ℕ) : ℤ) ∈ D)).symm
  have himg_eq : negD.image (fun D : Finset ℤ => D.image (fun z : ℤ => -z)) = posD := by
    ext E
    simp only [Finset.mem_image, negD, posD, Finset.mem_filter, allD, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨D, ⟨⟨σ, rfl⟩, hneg_mem⟩, rfl⟩
      refine ⟨⟨Fin.revPerm.trans σ, diffSet_revPerm n σ⟩, ?_⟩
      rw [← diffSet_revPerm n σ, diameter_sign_dichotomy hn2 (Fin.revPerm.trans σ), not_not,
        diffSet_revPerm n σ, Finset.mem_image]
      exact ⟨- ((n - 1 : ℕ) : ℤ), hneg_mem, neg_neg _⟩
    · rintro ⟨⟨σ, rfl⟩, hnot_neg⟩
      refine ⟨OMA.S_oeis_a343419.diffSet n (Fin.revPerm.trans σ),
        ⟨⟨Fin.revPerm.trans σ, rfl⟩, ?_⟩, ?_⟩
      · rw [diameter_sign_dichotomy hn2 σ, not_not] at hnot_neg
        rw [diffSet_revPerm n σ, Finset.mem_image]
        exact ⟨((n - 1 : ℕ) : ℤ), hnot_neg, rfl⟩
      · rw [diffSet_revPerm n σ, neg_image_involutive]
  have hinj : Set.InjOn (fun D : Finset ℤ => D.image (fun z : ℤ => -z)) (negD : Set (Finset ℤ)) := by
    intro D₁ _ D₂ _ heq
    have h1 : (D₁.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) =
        (D₂.image (fun z : ℤ => -z)).image (fun z : ℤ => -z) :=
      congrArg (fun S : Finset ℤ => S.image (fun z : ℤ => -z)) heq
    rwa [neg_image_involutive, neg_image_involutive] at h1
  have hcard_eq : negD.card = posD.card := by
    rw [← himg_eq, Finset.card_image_of_injOn hinj]
  change allD.card = 2 * negD.card
  omega

theorem h2_holds : OMA.R_oeis_a343419_R1.H2 := by
  have hmain : type_of% @OMA.S_oeis_a343419.main := oma_root_main_oeis_a343419
  intro n hn4 _
  have h := hmain n (by omega)
  rw [a343419_eq_two_mul_negHalf (by omega)] at h
  unfold negHalf at h
  omega

end OMA_tail_a343419_R1_H2

theorem OMA.solution : OMA.R_oeis_a343419_R1.H2 :=
  OMA_tail_a343419_R1_H2.h2_holds
