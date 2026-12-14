import OMAStatements.S_mo_285738
import Mathlib

open OMA.S_mo_285738

namespace OMA.P_mo_285738

instance extDec {m : Nat} (X Y : StarQuiverRep m) : Decidable (ExtZero X Y) :=
  decidable_of_iff
    (∀ target : (k : Fin m) → Fin (X.dk k) → Fin Y.d0 → Bool,
      ∃ f : Fin X.d0 → Fin Y.d0 → Bool,
      ∃ g : (k : Fin m) → Fin (X.dk k) → Fin (Y.dk k) → Bool,
      ∀ k a b, starDiff X Y ⟨f,g⟩ k a b = target k a b) (by
        unfold ExtZero
        constructor
        · intro h t; obtain ⟨f,g,hfg⟩ := h t; exact ⟨⟨f,g⟩,hfg⟩
        · intro h t; obtain ⟨⟨f,g⟩,hfg⟩ := h t; exact ⟨f,g,hfg⟩)

def e4 (i j : Fin 12) : Bool := match i.val with
  | 0 => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 1 => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 2 => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 3 => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 4 => ([1, 4, 5, 6, 7, 8, 10] : List Nat).contains j.val
  | 5 => ([2, 4, 5, 6, 7, 9, 10] : List Nat).contains j.val
  | 6 => ([3, 4, 5, 6, 8, 9, 10] : List Nat).contains j.val
  | 7 => ([1, 2, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 8 => ([1, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 9 => ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val
  | 10 => ([4, 5, 6, 7, 8, 9, 10] : List Nat).contains j.val
  | _ => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).contains j.val

def e2 (i j : Fin 3) : Bool := !(i == 2 && j == 0)

set_option maxHeartbeats 0 in
theorem e4_ok (i j : Fin 12) : ExtZero (d4Indecs i) (d4Indecs j) ↔ e4 i j = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem e2_ok (i j : Fin 3) : ExtZero (a2Indecs i) (a2Indecs j) ↔ e2 i j = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

def valid {m N : Nat} (E : Fin N → Fin N → Bool) (s : Fin (m+1) → Fin N) :=
  (∀ i j, i < j → s i < s j) ∧ (∀ i j, E (s i) (s j) = true)

instance {m N : Nat} (E : Fin N → Fin N → Bool) (s : Fin (m+1) → Fin N) :
    Decidable (valid E s) := by unfold valid; infer_instance

def s4 : Fin 20 → Fin 4 → Fin 12
  | ⟨0, _⟩ => ![0, 1, 2, 3]
  | ⟨1, _⟩ => ![1, 2, 3, 11]
  | ⟨2, _⟩ => ![1, 2, 7, 11]
  | ⟨3, _⟩ => ![1, 3, 8, 11]
  | ⟨4, _⟩ => ![1, 4, 7, 8]
  | ⟨5, _⟩ => ![1, 7, 8, 11]
  | ⟨6, _⟩ => ![2, 3, 9, 11]
  | ⟨7, _⟩ => ![2, 5, 7, 9]
  | ⟨8, _⟩ => ![2, 7, 9, 11]
  | ⟨9, _⟩ => ![3, 6, 8, 9]
  | ⟨10, _⟩ => ![3, 8, 9, 11]
  | ⟨11, _⟩ => ![4, 5, 6, 10]
  | ⟨12, _⟩ => ![4, 5, 7, 10]
  | ⟨13, _⟩ => ![4, 6, 8, 10]
  | ⟨14, _⟩ => ![4, 7, 8, 10]
  | ⟨15, _⟩ => ![5, 6, 9, 10]
  | ⟨16, _⟩ => ![5, 7, 9, 10]
  | ⟨17, _⟩ => ![6, 8, 9, 10]
  | ⟨18, _⟩ => ![7, 8, 9, 10]
  | _ => ![7, 8, 9, 11]

def s2 : Fin 2 → Fin 2 → Fin 3
  | ⟨0,_⟩ => ![0,1]
  | ⟨1,_⟩ => ![1,2]

set_option maxHeartbeats 0 in
theorem all4 (s : Fin 4 → Fin 12) (h : valid e4 s) : ∃ i, s = s4 i := by
  have H : ∀ a b c d : Fin 12, valid e4 ![a,b,c,d] → ∃ i, ![a,b,c,d] = s4 i := by
    intro a
    fin_cases a <;> decide +kernel
  have eq : s = ![s 0,s 1,s 2,s 3] := by ext i; fin_cases i <;> rfl
  rw [eq] at h ⊢
  exact H _ _ _ _ h

theorem all2 (s : Fin 2 → Fin 3) (h : valid e2 s) : ∃ i, s = s2 i := by
  have H : ∀ a b : Fin 3, valid e2 ![a,b] → ∃ i, ![a,b] = s2 i := by decide
  have eq : s = ![s 0,s 1] := by ext i; fin_cases i <;> rfl
  rw [eq] at h ⊢
  exact H _ _ h

def tup {m N : Nat} {D : Fin N → StarQuiverRep m} {E : Fin N → Fin N → Bool}
    (ok : ∀ i j, ExtZero (D i) (D j) ↔ E i j = true)
    (s : Fin (m+1) → Fin N) (h : valid E s) : TiltingTuple D :=
  ⟨s,h.1,fun i j => (ok _ _).mpr (h.2 i j)⟩

theorem tupEq {m N : Nat} {D : Fin N → StarQuiverRep m} (x y : TiltingTuple D)
    (h : x.summand = y.summand) : x = y := by cases x; cases y; cases h; rfl

theorem bij {m N n : Nat} {D : Fin N → StarQuiverRep m} {E : Fin N → Fin N → Bool}
    (ok : ∀ i j, ExtZero (D i) (D j) ↔ E i j = true)
    (s : Fin n → Fin (m+1) → Fin N) (v : ∀ i, valid E (s i))
    (inj : Function.Injective s)
    (all : ∀ t, valid E t → ∃ i, t = s i) :
    Function.Bijective (fun i => tup ok (s i) (v i)) := by
  constructor
  · intro i j h; exact inj (congrArg TiltingTuple.summand h)
  · intro x
    obtain ⟨i,hi⟩ := all x.summand ⟨x.strictMono,fun i j => (ok _ _).mp (x.noSelfExt i j)⟩
    exact ⟨i,tupEq _ _ hi.symm⟩

def rel {m N n : Nat} (E : Fin N → Fin N → Bool) (s : Fin n → Fin (m+1) → Fin N)
    (x y : Fin n) := ∀ i j, E (s y i) (s x j) = true

instance {m N n : Nat} (E : Fin N → Fin N → Bool) (s : Fin n → Fin (m+1) → Fin N)
    (x y : Fin n) : Decidable (rel E s x y) := by unfold rel; infer_instance

def pos {n : Nat} (r : Fin n → Fin n → Prop)
    (t b : Fin n) (re : ∀ x, r x x) (tr : ∀ x y z, r x y → r y z → r x z)
    (an : ∀ x y, r x y → r y x → x = y) (ht : ∀ x, r x t) (hb : ∀ x, r b x) :
    BoundedPoset (Fin n) := ⟨⟨r,re,tr,an⟩,t,b,ht,hb⟩

def P4 := pos (rel e4 s4) 0 11 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
def P2 := pos (rel e2 s2) 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

def transport {α β : Type} (e : α ≃ β) (P : BoundedPoset α) : BoundedPoset β :=
  ⟨⟨fun x y => P.le (e.symm x) (e.symm y), fun x => P.le_refl _,
    fun _ _ _ => P.le_trans _ _ _, fun _ _ h g => e.symm.injective (P.le_antisym _ _ h g)⟩,
    e P.top, e P.bot, fun x => by simpa using P.top_isTop (e.symm x),
    fun x => by simpa using P.bot_isBot (e.symm x)⟩

theorem cover_trans {α β : Type} (e : α ≃ β) (P : BoundedPoset α) (x y : α) :
    IsCover (transport e P).toPosetData (e x) (e y) ↔ IsCover P.toPosetData x y := by
  unfold IsCover transport
  simp only [Equiv.symm_apply_apply,ne_eq,Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨h,g,k⟩; refine ⟨h,g,fun z hz hz' => ?_⟩
    simpa using k (e z) (by simpa using hz) (by simpa using hz')
  · rintro ⟨h,g,k⟩; refine ⟨h,g,fun z hz hz' => ?_⟩
    simpa using (k (e.symm z) hz hz').imp (congrArg e) (congrArg e)

theorem antiCover {α : Type} (P : BoundedPoset α) (f : α → α) (hf : IsAntiAut P.toPosetData f) :
    f P.top = P.bot ∧ f P.bot = P.top := by
  constructor
  · apply P.le_antisym _ _ _ (P.bot_isBot _)
    obtain ⟨x,hx⟩ := hf.bijective.2 P.bot
    simpa only [hx] using (hf.anti x P.top).mp (P.top_isTop x)
  · apply P.le_antisym _ _ (P.top_isTop _) _
    obtain ⟨x,hx⟩ := hf.bijective.2 P.top
    simpa only [hx] using (hf.anti P.bot x).mp (P.bot_isBot x)

theorem counts {α : Type} (P : BoundedPoset α) (l u : List α)
    (hl : l.Nodup) (hu : u.Nodup)
    (hL : ∀ x, x ∈ l ↔ IsCover P.toPosetData x P.top)
    (hU : ∀ x, x ∈ u ↔ IsCover P.toPosetData P.bot x)
    (f : α → α) (hf : IsAntiAut P.toPosetData f) : l.length = u.length := by
  have ht := (antiCover P f hf).1
  have H (x : α) : IsCover P.toPosetData x P.top ↔ IsCover P.toPosetData P.bot (f x) := by
    rw [← ht]
    unfold IsCover
    constructor
    · rintro ⟨h,g,k⟩; refine ⟨(hf.anti _ _).mp h,fun q => g (hf.bijective.1 q.symm),?_⟩
      intro z hz hz'; obtain ⟨w,rfl⟩ := hf.bijective.2 z
      exact (k w ((hf.anti _ _).mpr hz') ((hf.anti _ _).mpr hz)).symm.imp (congrArg f) (congrArg f)
    · rintro ⟨h,g,k⟩; refine ⟨(hf.anti _ _).mpr h,fun q => g (congrArg f q.symm),?_⟩
      intro z hz hz'; exact (k (f z) ((hf.anti _ _).mp hz') ((hf.anti _ _).mp hz)).symm.imp (fun h => hf.bijective.1 h) (fun h => hf.bijective.1 h)
  have perm : List.Perm (l.map f) u := (List.perm_ext_iff_of_nodup (hl.map hf.bijective.1) hu).mpr (by
    intro z; obtain ⟨x,rfl⟩ := hf.bijective.2 z
    simp only [List.mem_map, hU, ← H, ← hL]
    exact ⟨fun ⟨y,hy,he⟩ => hf.bijective.1 he ▸ hy,fun h => ⟨x,h,rfl⟩⟩)
  simpa using perm.length_eq

end OMA.P_mo_285738

open OMA.P_mo_285738

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_285738.main := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro α P l u hl hu hL hU
    exact ⟨antiCover P,fun hn ⟨f,hf⟩ => hn (counts P l u hl hu hL hU f hf)⟩
  · let e := Equiv.ofBijective _ (bij e4_ok s4 (by decide) (by decide) all4)
    let P := transport e P4
    have hr : ∀ x y, P.le x y ↔ TiltingLe d4Indecs x y := by
      intro x y; obtain ⟨i,rfl⟩ := e.surjective x; obtain ⟨j,rfl⟩ := e.surjective y
      change rel e4 s4 (e.symm (e i)) (e.symm (e j)) ↔ ∀ a b, ExtZero (d4Indecs (s4 j a)) (d4Indecs (s4 i b))
      simp [rel,e4_ok]
    let l := ([1] : List (Fin 20)).map e
    let u := ([12,13,15] : List (Fin 20)).map e
    have hl : l.Nodup := List.Nodup.map e.injective (by decide)
    have hu : u.Nodup := List.Nodup.map e.injective (by decide)
    have hL : ∀ x, x ∈ l ↔ IsCover P.toPosetData x P.top := by
      intro x; obtain ⟨i,rfl⟩ := e.surjective x
      change e i ∈ l ↔ IsCover (transport e P4).toPosetData (e i) (e P4.top)
      rw [cover_trans]
      simp only [l,List.mem_map,Equiv.apply_eq_iff_eq,exists_eq_right]
      have H : ∀ i : Fin 20, i ∈ ([1] : List (Fin 20)) ↔ IsCover P4.toPosetData i P4.top := by
        unfold IsCover P4 pos; decide +kernel
      exact H i
    have hU : ∀ x, x ∈ u ↔ IsCover P.toPosetData P.bot x := by
      intro x; obtain ⟨i,rfl⟩ := e.surjective x
      change e i ∈ u ↔ IsCover (transport e P4).toPosetData (e P4.bot) (e i)
      rw [cover_trans]
      simp only [u,List.mem_map,Equiv.apply_eq_iff_eq,exists_eq_right]
      have H : ∀ i : Fin 20, i ∈ ([12,13,15] : List (Fin 20)) ↔ IsCover P4.toPosetData P4.bot i := by
        unfold IsCover P4 pos; decide +kernel
      exact H i
    refine ⟨P,hr,?_,?_,⟨l,u,hl,hu,hL,hU,rfl,rfl⟩,?_⟩
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
    · rintro ⟨f,hf⟩; have h := counts P l u hl hu hL hU f hf; change 1 = 3 at h; omega
  · let e := Equiv.ofBijective _ (bij e2_ok s2 (by decide) (by decide) all2)
    let P := transport e P2
    have hr : ∀ x y, P.le x y ↔ TiltingLe a2Indecs x y := by
      intro x y; obtain ⟨i,rfl⟩ := e.surjective x; obtain ⟨j,rfl⟩ := e.surjective y
      change rel e2 s2 (e.symm (e i)) (e.symm (e j)) ↔ ∀ a b, ExtZero (a2Indecs (s2 j a)) (a2Indecs (s2 i b))
      simp [rel,e2_ok]
    let f : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let g := e.symm.trans (f.trans e)
    have anti : IsAntiAut P.toPosetData g := by
      refine ⟨g.bijective,?_⟩
      intro x y; obtain ⟨i,rfl⟩ := e.surjective x; obtain ⟨j,rfl⟩ := e.surjective y
      change rel e2 s2 (e.symm (e i)) (e.symm (e j)) ↔ rel e2 s2 (e.symm (e (f (e.symm (e j))))) (e.symm (e (f (e.symm (e i)))))
      simp only [Equiv.symm_apply_apply]
      fin_cases i <;> fin_cases j <;> decide
    refine ⟨P,hr,?_,?_,?_, g,anti,antiCover P g anti⟩
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
    · exact fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
