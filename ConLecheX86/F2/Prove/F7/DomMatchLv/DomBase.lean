import ConLecheX86.F2.Prove.F7.DomMatchLv.LvlBin
import ConLecheX86.Prove.Env.InstallCv

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel Fits)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

section Model

variable {st : Store} {ks us : List Handle} {args : Array Handle} {n k h d t : Nat}

theorem dl_noLP (hp : st.hasLP h = false) : domMatchLv st ks us args n k h d t = domMatchGo st args n k h d t := by rw [domMatchLv]; simp [hp]

theorem dl_sort (hp : st.hasLP h = true) {u v : Handle} (hv : st.viewE? h = some (.sort u)) (hvt : st.viewE? t = some (.sort v)) :
    domMatchLv st ks us args n k h d t = lvlMatch st ks us u v := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv, hvt]

theorem dl_const (hp : st.hasLP h = true) {c l c' l' : Handle} (hv : st.viewE? h = some (.const c l)) (hvt : st.viewE? t = some (.const c' l')) {A B : List Handle}
    (ha : st.viewLs? l = some A) (hb : st.viewLs? l' = some B) : domMatchLv st ks us args n k h d t = (c == c' && lvlsMatch st ks us A B) := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv, hvt, ha, hb]

theorem dl_app (hp : st.hasLP h = true) {f a f' a' : Handle} (hv : st.viewE? h = some (.app f a)) (hvt : st.viewE? t = some (.app f' a')) (hf : f < h) (ha : a < h) :
    domMatchLv st ks us args n k h d t = (domMatchLv st ks us args n k a d a' && domMatchLv st ks us args n k f d f') := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv, hvt, hf, ha, ite_true]

theorem dl_lam (hp : st.hasLP h = true) {ty b ty' b' : Handle} (hv : st.viewE? h = some (.lam ty b)) (hvt : st.viewE? t = some (.lam ty' b')) (h1 : ty < h) (h2 : b < h) :
    domMatchLv st ks us args n k h d t = (domMatchLv st ks us args n k ty d ty' && decide (d + 1 < satLbr) && domMatchLv st ks us args n k b (d + 1) b') := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv, hvt, h1, h2, ite_true]

theorem dl_pi (hp : st.hasLP h = true) {ty b ty' b' : Handle} (hv : st.viewE? h = some (.forallE ty b)) (hvt : st.viewE? t = some (.forallE ty' b')) (h1 : ty < h) (h2 : b < h) :
    domMatchLv st ks us args n k h d t = (domMatchLv st ks us args n k ty d ty' && decide (d + 1 < satLbr) && domMatchLv st ks us args n k b (d + 1) b') := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv, hvt, h1, h2, ite_true]

/-- Two tags. -/
theorem dl_ntag (hp : st.hasLP h = true) {v vt : NodeE} (hv : st.viewE? h = some v) (hvt : st.viewE? t = some vt) (hne : tagOf (.e v) ≠ tagOf (.e vt)) :
    domMatchLv st ks us args n k h d t = false := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv]
  cases v <;> cases vt <;> simp_all [tagOf]

/-- A tag without an arm. -/
theorem dl_other (hp : st.hasLP h = true) {v : NodeE} (hv : st.viewE? h = some v) (h3 : tagOf (.e v) ≠ 3) (h4 : tagOf (.e v) ≠ 4) (h5 : tagOf (.e v) ≠ 5)
    (h6 : tagOf (.e v) ≠ 6) (h7 : tagOf (.e v) ≠ 7) : domMatchLv st ks us args n k h d t = false := by
  rw [domMatchLv]; simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false, hv]
  cases v <;> simp_all [tagOf]

theorem lvlsMatch_len : ∀ (A B : List Handle), lvlsMatch st ks us A B = true → A.length = B.length
  | [], [], _ => rfl
  | _ :: A, _ :: B, h => by
    simp only [lvlsMatch, Bool.and_eq_true] at h
    simp only [List.length_cons, lvlsMatch_len A B h.2]
  | [], _ :: _, h => by simp [lvlsMatch] at h
  | _ :: _, [], h => by simp [lvlsMatch] at h

theorem dec_each : ∀ {A : List Handle}, (st.decodeLList A).isSome → ∀ a ∈ A, (st.decodeL a).isSome
  | [], _, _, h => by cases h
  | b :: A, hd, a, h => by
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
    simp only [Store.decodeLList] at hE
    obtain ⟨U, V, h1, h2, -⟩ := opt2_eq_some.1 hE
    rcases List.mem_cons.mp h with rfl | h
    · rw [h1]; rfl
    · exact dec_each (by rw [h2]; rfl) a h

/-- The units from `la` on are the list's handles, and each is a level. -/
def LvList (st : Store) (img : StoreImg2) (A : List Handle) (la : Nat) : Prop :=
  la + A.length ≤ img.us.length ∧ (∀ i, i < A.length → (img.us.getD (la + i) 0#32).toNat = A.getD i 0) ∧ ∀ a ∈ A, (st.decodeL a).isSome

theorem LvList.head {img : StoreImg2} {a : Handle} {A : List Handle} {la : Nat} (h : LvList st img (a :: A) la) :
    la < img.us.length ∧ (img.us.getD la 0#32).toNat = a ∧ (st.decodeL a).isSome := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [List.length_cons] at h1; omega, ?_, h3 a (List.mem_cons_self ..)⟩
  have := h2 0 (by simp)
  simpa using this

theorem LvList.tail {img : StoreImg2} {a : Handle} {A : List Handle} {la : Nat} (h : LvList st img (a :: A) la) : LvList st img A (la + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [List.length_cons] at h1; omega, fun i hi => ?_, fun a h => h3 a (List.mem_cons_of_mem _ h)⟩
  have := h2 (i + 1) (by simp only [List.length_cons]; omega)
  rw [show la + (i + 1) = la + 1 + i by omega] at this
  simpa using this

/-- A constant's list of levels in the arena. -/
theorem const_list {img : StoreImg2} (hok : StoreImgOK2 st img) {c l : Handle} (hd : (st.decodeE h).isSome) (hv : st.viewE? h = some (.const c l)) :
    ∃ A, st.viewLs? l = some A ∧ (st.hasLP h = true → A ≠ []) ∧ LvList st img A (l + 4) ∧ u64At img.us (l + 2) = BitVec.ofNat 64 A.length ∧ A.length < 2 ^ 33 ∧
      l + 4 ≤ img.us.length ∧ c < 2 ^ 32 ∧ l < 2 ^ 32 := by
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨N, U, rfl⟩ : ∃ N U, E = .const N U := by
    rw [decodeE_of_view hok.wf hv] at hE
    obtain ⟨N, U, -, -, rfl⟩ := opt2_eq_some.1 hE; exact ⟨N, U, rfl⟩
  obtain ⟨nh, ush, hv', hc, hl, -, hU⟩ := decodeE_const_inv hE
  rw [hv] at hv'; cases hv'
  obtain ⟨A, hA, -, hA'⟩ := decodeLs_inv hU
  have hnd : st.node? l = some (.ls A) := node?_of_viewLs hA
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hnd
  obtain ⟨-, hF⟩ := hok.arena.node l ent hent
  have h1 := hok.wf2.span l ent hent
  have h3 := hok.wf2.top_le
  have h4 := hok.wf2.cap_le
  have h5 := hok.arena.len
  have h32 := (ConLecheX86.Prove.Store.live_facts2 hok hv).2.2.2.2
  rw [hev] at hF h1
  simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at h1
  simp only [Handle] at h1 hc hl ⊢
  obtain ⟨hF1, hF2⟩ : _ ∧ _ := hF
  refine ⟨A, hA, fun hp he => ?_, ⟨by omega, fun i hi => ?_, dec_each (by rw [hA']; rfl)⟩, hF1, by omega, by omega, by omega, by omega⟩
  · subst he
    rw [hasLP_spec hok.wf hE] at hp
    simp only [Store.decodeLList, Option.some.injEq] at hA'
    subst hA'
    simp [Expr.hasLevelParam] at hp
  · exact (hF2 i hi).trans (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some])

end Model

variable [XHost]

/-- The contract for visited handles below `n`. -/
def dmBelow (n : Nat) : Contract LvA := { dmLvC with args := fun x t => dmLvC.args x t ∧ t.regs.rdi.toBitVec.toNat < n }

/-- The model's answer at a term, a cursor and a node. -/
def dmM (x : LvA) (h d t : Nat) : Bool := domMatchLv x.st x.L.ksL x.L.vsL x.args x.cs.length x.cs.length h d t

/-- The model's answer on the argument registers. -/
def dmModel (x : LvA) (t : MachineData) : Bool := dmM x t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat t.regs.rsi.toBitVec.toNat

/-- The frame at every cut of the activation entered at `t`, behind the stack guard or before it. -/
def DFr (x : LvA) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ StoreImgOK2 x.st x.img ∧
    x.lo.toNat + 64 ≤ x.lim.toNat ∧ (∃ m, ListsOK x s m) ∧ dmLvC.acc x s ∧ StackAt 0 s.regs.rsp.toBitVec ∧ s.regs.r10 = t.regs.r10 ∧ s.regs.r11 = t.regs.r11

/-- The arguments at a cut where `rdi` and `rsi` are the handles. -/
def DAt (n : Nat) (x : LvA) (t s : MachineData) : Prop :=
  DFr x t s ∧ goNeed x.toGoA s ∧ s.regs.rdi.toBitVec.toNat < n ∧ dmModel x t = dmModel x s ∧
    Fits x.toGoA s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat

/-- Behind the guard, at a node with level names. -/
def DPast (x : LvA) (s : MachineData) : Prop := x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ x.st.hasLP s.regs.rdi.toBitVec.toNat = true

/-- The loop over a constant's levels: `rdi` and `rsi` at the levels `la`, `lb` of the arena, `r9` levels left. -/
def LoopAt (x : LvA) (t s : MachineData) (A B : List Handle) : Prop :=
  DFr x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ A.length = B.length ∧ A.length < 2 ^ 33 ∧ s.regs.r9.toBitVec.toNat = A.length ∧
    ∃ la lb, s.regs.rdi.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * la) ∧ s.regs.rsi.toBitVec = s.regs.r15.toBitVec + BitVec.ofNat 64 (4 * lb) ∧
      LvList x.st x.img A la ∧ LvList x.st x.img B lb

/-- The cuts of `dom_match_lv`. -/
inductive DCut
  | go | top | sort (u v : Nat) | const (c l c' l' : Nat) | app (f a f' a' : Nat) | cut (f a f' a' : Nat) | f (f a f' a' : Nat) | call (f a f' a' : Nat)
  | bin (ty b ty' b' : Nat) | lvl (u v : Nat) (A B : List Handle) | look (u v nm i : Nat) (A B : List Handle) | next (u v : Nat) (A B : List Handle)
  | deep (u v : Nat) (A B : List Handle)

/-- The memory at every cut. -/
def DMem (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dmBelow n).pre x t.noMem ∗ R)

/-- The two nodes of a cut. -/
def Views (x : LvA) (s : MachineData) (v v' : NodeE) : Prop := x.st.viewE? s.regs.rdi.toBitVec.toNat = some v ∧ x.st.viewE? s.regs.rsi.toBitVec.toNat = some v'

/-- The cut table of `dom_match_lv`. -/
def dcuts (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts DCut where
  lab
    | .go => "dom_match_lv" | .top => "dom_match_lv__top" | .sort .. => "dom_match_lv__sort" | .const .. => "dom_match_lv__const" | .app .. => "dom_match_lv__app"
    | .cut .. => "dom_match_lv__cut" | .f .. => "dom_match_lv__f" | .call .. => "dom_match_lv__call" | .bin .. => "dom_match_lv__bin" | .lvl .. => "dom_match_lv__lvl"
    | .look .. => "dom_match_lv__look" | .next .. => "dom_match_lv__next" | .deep .. => "dom_match_lv__deep"
  pre
    | .go => fun s => DAt n x t s
    | .top => fun s => DAt n x t s ∧ x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat
    | .sort u v => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.sort u) (.sort v)
    | .const c l c' l' => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.const c l) (.const c' l')
    | .app f a f' a' => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.app f a) (.app f' a')
    | .cut f a f' a' => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.app f a) (.app f' a') ∧ s.regs.rcx.toBitVec.toNat < 2 ^ 32 ∧ s.regs.r8.toBitVec.toNat = a' ∧
        dmModel x s = (s.regs.rcx.toBitVec.toNat == a' && dmM x f s.regs.rdx.toBitVec.toNat f')
    | .f f a f' a' => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.app f a) (.app f' a') ∧ dmModel x s = dmM x f s.regs.rdx.toBitVec.toNat f'
    | .call f a f' a' => fun s => DAt n x t s ∧ DPast x s ∧ Views x s (.app f a) (.app f' a') ∧ s.regs.rcx.toBitVec.toNat = a ∧ s.regs.r8.toBitVec.toNat = a'
    | .bin ty b ty' b' => fun s => DAt n x t s ∧ DPast x s ∧
        (Views x s (.lam ty b) (.lam ty' b') ∨ Views x s (.forallE ty b) (.forallE ty' b'))
    | .lvl u v A B => fun s => LoopAt x t s (u :: A) (v :: B) ∧ dmModel x t = lvlsMatch x.st x.L.ksL x.L.vsL (u :: A) (v :: B)
    | .look u v nm i A B => fun s => LoopAt x t s (u :: A) (v :: B) ∧ dmModel x t = lvlsMatch x.st x.L.ksL x.L.vsL (u :: A) (v :: B) ∧ x.st.hasLP u = true ∧
        x.st.viewL? u = some (.param nm) ∧ nm < 2 ^ 32 ∧ s.regs.rcx.toBitVec.toNat = v ∧ s.regs.rax.toBitVec.toNat = nm ∧ s.regs.r8.toBitVec.toNat = i ∧
        i < x.L.ksL.length ∧ ∀ j, j < i → x.L.ksL.getD j 0 ≠ nm
    | .next u v A B => fun s => LoopAt x t s (u :: A) (v :: B) ∧ dmModel x t = lvlsMatch x.st x.L.ksL x.L.vsL A B
    | .deep u v A B => fun s => LoopAt x t s (u :: A) (v :: B) ∧ dmModel x t = lvlsMatch x.st x.L.ksL x.L.vsL (u :: A) (v :: B) ∧
        s.regs.rax.toBitVec.toNat = u ∧ s.regs.rcx.toBitVec.toNat = v
  mem | _ => fun s => SepProp.Satisfies (DMem n x R ra t s)
  meas
    | .go => fun s => (s.regs.rdi.toBitVec.toNat + 3) * 2 ^ 80
    | .top => fun s => (s.regs.rdi.toBitVec.toNat + 2) * 2 ^ 80
    | .sort .. | .const .. | .app .. | .bin .. => fun s => (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 9
    | .call .. | .cut .. => fun s => (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 8
    | .f .. => fun s => (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 7
    | .lvl _ _ A _ => fun _ => (A.length + 1) * 2 ^ 40
    | .look _ _ _ i A _ => fun _ => (A.length + 1) * 2 ^ 40 - 1 - i
    | .deep _ _ A _ => fun _ => (A.length + 1) * 2 ^ 40 - 1
    | .next _ _ A _ => fun _ => A.length * 2 ^ 40 + 1

/-- **A return of `dom_match_lv`** at the entry's frame. -/
theorem dm_ret {n : Nat} {x : LvA} {R : SepProp} {ra : Int64} {t st : MachineData} (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (h10 : st.regs.r10 = t.regs.r10) (h11 : st.regs.r11 = t.regs.r11)
    (hres : st.regs.rax.toBitVec.toNat = (dmModel x t).toNat)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((GoCells x.toGoA t ∗ x.L.cells) ∗ R)) : (dmBelow n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres, h10, h11⟩
  simp only [dmBelow, dmLvC, MachineData.noMem]
  rw [memRegion_zero, emp_sepConj]
  exact SepProp.Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _)) hm

theorem dm_exh {n : Nat} {x : LvA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdf : s.df = false) (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) : (dmBelow n).Outcome 0 x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩

/-- The frame at a state with the same pins. -/
theorem DFr.same {x : LvA} {t s s' : MachineData} (h : DFr x t s) (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11) : DFr x t s' := by
  obtain ⟨hsp, ⟨s_bx, s_bp, s12, s13, s14, s15⟩, hdf0, -, hal, hok, hlim, ⟨m, hm1, hkl, hul, hL, hks, hvs, hbx0, hr12⟩, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, e3, e4⟩ := h
  exact ⟨by rw [hrsp]; exact hsp, ⟨hbx.trans s_bx, hbp.trans s_bp, h12.trans s12, h13.trans s13, h14.trans s14, h15.trans s15⟩, by rw [hdf]; exact hdf0, Kept.intro,
    by rw [hrsp]; exact hal, hok, hlim, ⟨m, hm1, hkl, hul, hL, hks, hvs, by rw [hbx, h15]; exact hbx0, by rw [h12, h15]; exact hr12⟩,
    ⟨⟨by rw [h15]; exact hrB, by rw [h14]; exact hrS, hrA, by rw [hrsp]; exact hsa⟩, hLa⟩, by rw [hrsp]; exact hstk, h10.trans e3, h11.trans e4⟩

/-- The arguments at a state with other handles in the same frame. -/
theorem DAt.tail {n : Nat} {x : LvA} {t s s' : MachineData} (h : DAt n x t s) (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (hde : (x.st.decodeE s'.regs.rdi.toBitVec.toNat).isSome) (hdt : (x.st.decodeE s'.regs.rsi.toBitVec.toNat).isSome)
    (hd : s'.regs.rdx.toBitVec.toNat < satLbr) (hn : s'.regs.rdi.toBitVec.toNat < n) (hm : dmModel x s = dmModel x s')
    (hft : Fits x.toGoA s'.regs.rdi.toBitVec.toNat s'.regs.rdx.toBitVec.toNat) : DAt n x t s' := by
  obtain ⟨h1, ⟨p10, p11, htop, -, -, -, hcs⟩, -, h4, -⟩ := h
  exact ⟨h1.same hrsp hbx hbp h12 h13 h14 h15 hdf h10 h11, ⟨by rw [h10]; exact p10, by rw [h11]; exact p11, htop, hde, hdt, hd, hcs⟩, hn, h4.trans hm, hft⟩

/-- **A tail jump to a callee at the entry's frame**: its outcome is the call's. -/
theorem dm_tail {α : Type} {c : Contract α} {y : α} {n : Nat} {x : LvA} {R R' : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (h : c.Outcome 0 y R' ra s st) (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hends : ∀ a s', c.ends y s.noMem a s' → GiveUpAt s a s')
    (hmem : ∀ m, m ⊨ (c.post y s.noMem st.data.noMem ∗ R') → m ⊨ (((GoCells x.toGoA t.noMem ∗ x.L.cells) ∗ R)))
    (hany : ∀ m, m ⊨ (anyHeap ∗ R') → m ⊨ (anyHeap ∗ R))
    (hres : c.res y s.noMem st.data.noMem → st.data.regs.rax.toBitVec.toNat = (dmModel x t).toNat ∧ st.data.regs.r10 = t.regs.r10 ∧ st.data.regs.r11 = t.regs.r11) :
    (dmBelow n).Outcome 0 x R ra t st := by
  have h14 := hsaved.2.2.2.2.1
  have h15 := hsaved.2.2.2.2.2
  rcases h with ⟨hpc, ⟨hr1, hr2, hr3, hr4⟩, hk, hres'⟩ | ⟨he, hm⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsaved
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr3
    refine Or.inl ⟨hpc, ⟨by rw [hr1, hsp], hr2, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩, ?_⟩,
      ConLecheX86.Prove.Exit.kept_trans hkept hk, hres hres'⟩
    rw [← hsp]
    exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h) (fun m h => hmem m h) h) hr4
  · exact Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans (hends _ _ he) h14 h15 hkept, hany _ hm⟩

/-- The arguments at a state with the same pins and handles. -/
theorem DAt.same {n : Nat} {x : LvA} {t s s' : MachineData} (h : DAt n x t s) (hrsp : s'.regs.rsp = s.regs.rsp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hbp : s'.regs.rbp = s.regs.rbp) (h12 : s'.regs.r12 = s.regs.r12) (h13 : s'.regs.r13 = s.regs.r13) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (h10 : s'.regs.r10 = s.regs.r10) (h11 : s'.regs.r11 = s.regs.r11)
    (hdi : s'.regs.rdi = s.regs.rdi) (hsi : s'.regs.rsi = s.regs.rsi) (hdx : s'.regs.rdx = s.regs.rdx) : DAt n x t s' := by
  have hneed := h.2.1
  exact DAt.tail h hrsp hbx hbp h12 h13 h14 h15 hdf h10 h11 (by rw [hdi]; exact hneed.2.2.2.1) (by rw [hsi]; exact hneed.2.2.2.2.1) (by rw [hdx]; exact hneed.2.2.2.2.2.1)
    (by rw [hdi]; exact h.2.2.1) (by simp only [dmModel]; rw [hdi, hsi, hdx]) (by rw [hdi, hdx]; exact h.2.2.2.2)

/-- The cells of a call, as a region holds them between two cuts. -/
def DCells (x : LvA) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (((X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.img.us) ∗ ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.cs.length)) x.cs ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ x.L.cells) ∗ R

/-- The memory at a cut. -/
theorem dm_mem {n : Nat} {x : LvA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hm : m ⊨ DCells x R ra t s) : m ⊨ DMem n x R ra t s := by
  simp only [DCells] at hm
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [memRegion_zero, ← h14, ← h15]
  xsep hm

/-- The memory at a return. -/
theorem dm_mem_ret {x : LvA} {R : SepProp} {ra : Int64} {t s : MachineData} {m : DataMem} (hsp : s.regs.rsp = t.regs.rsp) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hm : m ⊨ DCells x R ra t s) : m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((GoCells x.toGoA t ∗ x.L.cells) ∗ R) := by
  simp only [DCells] at hm
  simp only [GoCells]
  rw [hsp, h14, h15] at hm
  xsep hm

end ConLecheX86.F2.Prove.F7.DomMatchLv
