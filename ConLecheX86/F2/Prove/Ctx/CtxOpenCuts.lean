import ConLecheX86.F2.Prove.Ctx.CtxOpenC
import ConLecheX86.F2.Prove.Ctx.PlaceOpen
import ConLecheX86.F2.Prove.Ctx.CtxSteps
import ConLecheX86.F2.Prove.Ctx.OpenModel
import ConLecheX86.F2.Prove.Ctx.PlaceWrite
import ConLecheX86.F2.Prove.Walk.CtxCode
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.WordsAt2
import X86WP.Mech.Conseq
import X86WP.Mech.CallRoom
import ConLecheX86.F2.Prove.Walk.JmpTail
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Ctx
open ConLecheX86.F2.Prove.Walk.CtxCode

/-! ## The table's addresses -/

/-- `c(S, X << 4)` is the word `k` of the entry `X`. The base is a variable here: a proof on the literal would count to it. -/
theorem entry_at (S X : BitVec 64) (B k : Nat) {p : Nat} (hX : X.toNat = p) (hp : p < 65536) :
    S + X <<< 4 + BitVec.ofNat 64 (B + 4 * k) = S + BitVec.ofNat 64 B + BitVec.ofNat 64 (4 * (4 * p + k)) := by
  have e : X <<< 4 = BitVec.ofNat 64 (16 * p) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hX, Nat.mul_comm]
  rw [e, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  congr 2
  lia

/-- The word before the entry `X`: the last one of the entry before. -/
theorem before_at (S X : BitVec 64) (B : Nat) {p : Nat} (hX : X.toNat = p) (h1 : 1 ≤ p) (hp : p ≤ 65536) :
    S + X <<< 4 + BitVec.ofNat 64 B = S + BitVec.ofNat 64 (B + 4) + BitVec.ofNat 64 (4 * (4 * (p - 1) + 3)) := by
  have e : X <<< 4 = BitVec.ofNat 64 (16 * p) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hX, Nat.mul_comm]
  rw [e, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  congr 2
  lia

/-- **`e` is the address of the table's unit `j`.** -/
structure AtC (S e : BitVec 64) (j : Nat) : Prop where
  eq : e = S + 277872640#64 + BitVec.ofNat 64 (4 * j)
  lt : j < 262144

theorem AtC.word {S X : BitVec 64} {p k c : Nat} (hX : X.toNat = p) (hp : p < 65536) (hk : k < 4) (hc : 277872640 + 4 * k = c) :
    AtC S (S + X <<< 4 + BitVec.ofNat 64 c) (4 * p + k) := by
  subst hc
  exact ⟨entry_at S X 277872640 k hX hp, by lia⟩

section
variable {P F : SepProp} {S ea e : BitVec 64} {ws : List (BitVec 32)} {j : Nat}

theorem rdC (hk : ea = e) (ha : AtC S e j) (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 277872640#64) ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemRd (Satisfies P) ea .W32 (ws.getD j 0#32) := by
  rw [hk, ha.eq]
  rw [WordList.words32_cell _ ws j hb, sepConj_assoc] at h
  exact MemRd.of_pts32 h

theorem wrC {v : BitVec 32} (hk : ea = e) (ha : AtC S e j) (h : P ⊢ (X86WP.Heap.pointsToWords32 (S + 277872640#64) ws) ∗ F) (hb : j < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W32 v (Satisfies ((X86WP.Heap.pointsToWords32 (S + 277872640#64) (ws.set j v)) ∗ F)) := by
  rw [hk, ha.eq]
  rw [WordList.words32_cell _ ws j hb, sepConj_assoc] at h
  refine X86WP.Heap.MemWr.weaken (MemWr.of_pts32 (v := v) h) ?_
  intro m hm
  rw [← sepConj_assoc, WordList.words32_cell_set _ ws j hb v] at hm
  exact hm

variable [XHost]

theorem AtC.within (h : AtC S e j) : (e - (S + 277872640#64)).toNat + 4 ≤ 4 * 262144 := by
  have h1 := h.lt
  rw [h.eq, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le (4 * j) (2 ^ 64)
  lia

theorem AtC.wr (h : AtC S e j) (hw : WrOK (S + 277872640#64) (4 * 262144)) : WrOK e 4 := hw.within h.within
theorem AtC.rd (h : AtC S e j) (hw : WrOK (S + 277872640#64) (4 * 262144)) : RdOK e 4 := RdOK.of_wr (h.wr hw)

end

/-! ## The places' numbers -/

/-- **`e` is the address of the number of place `p`.** -/
structure AtP (S e : BitVec 64) (p : Nat) : Prop where
  eq : e = S + 54525952#64 + BitVec.ofNat 64 (8 * p)
  lt : p < 65536

theorem AtP.word {S X : BitVec 64} {p : Nat} (hX : X.toNat = p) (hp : p < 65536) : AtP S (S + X * 8#64 + 54525952#64) p := by
  refine ⟨?_, hp⟩
  have e : X * 8#64 = BitVec.ofNat 64 (8 * p) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hX]
    show p * 8 % _ = _
    rw [Nat.mul_comm, BitVec.toNat_ofNat]
  rw [e, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * p)), ← BitVec.add_assoc]

theorem wrP {P F : SepProp} {S ea e : BitVec 64} {ws : List (BitVec 64)} {p : Nat} {v : BitVec 64} (hk : ea = e) (ha : AtP S e p)
    (h : P ⊢ ((S + 54525952#64) ↦₆₄* ws) ∗ F) (hb : p < ws.length) :
    X86WP.MemWr (Satisfies P) ea .W64 v (Satisfies (((S + 54525952#64) ↦₆₄* ws.set p v) ∗ F)) := by
  rw [hk, ha.eq]
  exact MemWr.of_words64_word64 h hb

theorem AtP.wr [XHost] {S e : BitVec 64} {p : Nat} (h : AtP S e p) (hw : WrOK (S + 54525952#64) (8 * 65536)) : WrOK e 8 := by
  refine hw.within ?_
  have h1 := h.lt
  rw [h.eq, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le (8 * p) (2 ^ 64)
  lia

/-- The numbers over the first `p` places: as they stood below the old end, 0 from there on; none is larger than the last one given. -/
structure SersAt {V : Tables2} (x : OpenArgs V) (p : Nat) (sers : List (BitVec 64)) : Prop where
  len : sers.length = 65536
  old : ∀ q, q < x.opened.length → q < p → sers.getD q 0#64 = x.sers.getD q 0#64
  zero : ∀ q, x.opened.length ≤ q → q < p → sers.getD q 0#64 = 0#64
  le : ∀ q, q < 65536 → (sers.getD q 0#64).toNat ≤ x.ser.toNat

theorem getD_set64 {l : List (BitVec 64)} {i j : Nat} {v : BitVec 64} (hi : i < l.length) : (l.set i v).getD j 0#64 = if j = i then v else l.getD j 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

section
variable {V : Tables2} {x : OpenArgs V} {p : Nat} {sers : List (BitVec 64)}

/-- Before a place is filled. -/
theorem SersAt.start {st : Store} (h : PlaceTab st x.opened x.ser x.sers x.tab) (hp : p ≤ x.opened.length) : SersAt x p x.sers :=
  ⟨h.lenS, fun _ _ _ => rfl, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr (Nat.le_trans hp h1)), h.serLe⟩

/-- One more empty place: its number is written 0. -/
theorem SersAt.fill (h : SersAt x p sers) (hl : x.opened.length ≤ p) (hp : p < 65536) : SersAt x (p + 1) (sers.set p 0#64) := by
  have hb : p < sers.length := by rw [h.len]; exact hp
  refine ⟨by rw [List.length_set]; exact h.len, fun q h1 h2 => ?_, fun q h1 h2 => ?_, fun q h1 => ?_⟩ <;> rw [getD_set64 hb]
  · have : q ≠ p := by lia
    rw [ite_eq_right this]; exact h.old q h1 (by lia)
  · split
    · rfl
    · exact h.zero q h1 (by lia)
  · split
    · exact Nat.zero_le _
    · exact h.le q h1

/-- **The end**: the opened place's number is written 0. -/
theorem SersAt.opened {st st' : Store} (h : SersAt x p sers) (hwf : st.WF) (hx : Ext st st') (hT : PlaceTab st x.opened x.ser x.sers x.tab) (hp : p < 65536) (v : Handle) :
    PlaceTab st' (openedAt x.opened p v) x.ser (sers.set p 0#64) x.tab := by
  have hb : p < sers.length := by rw [h.len]; exact hp
  refine hT.opened hwf hx hp (by rw [List.length_set]; exact h.len) (fun q h1 h2 => ?_) ?_ (fun q h1 h2 => ?_) (fun q h1 => ?_) <;> rw [getD_set64 hb]
  · rw [ite_eq_right (Nat.ne_of_lt h2)]; exact h.zero q h1 h2
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (Nat.ne_of_lt h2)]; exact h.old q h1 h2
  · split
    · exact Nat.zero_le _
    · exact h.le q h1

end

/-- A place's first is no later. -/
theorem CtxTab.own_le {st : Store} {l : List Handle} {lows : List Nat} {top : BitVec 64} {ws : List (BitVec 32)} (h : CtxTab st l lows top ws) {p : Nat} (hp : p < l.length) :
    cwd ws p 1 ≤ p := by
  have hv := List.getElem?_eq_getElem hp
  by_cases h0 : l[p] = 0
  · rw [h0] at hv; exact Nat.le_of_eq (h.hole p hv)
  · obtain ⟨T, hT, -⟩ := h.ty hv h0
    exact (h.first p T hT).1

variable [XHost]

/-- A load that the proof states itself: the stepper finds it among the hypotheses. -/
theorem rd_in {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {a : BitVec 64} {w : Width} {v : w.type}
    (hr : X86WP.MemRd (Satisfies P) a w v) (k : X86WP.MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-- A store that the proof states itself. -/
theorem wr_in {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P : SepProp} {M : DataMem → Prop} {a : BitVec 64} {w : Width}
    {v : w.type} (hr : X86WP.MemWr (Satisfies P) a w v M) (k : X86WP.MemWr (Satisfies P) a w v M → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := k hr

/-! ## The cut table -/

inductive OpenCut (V : Tables2)
  | entry
  | off (p : Nat) (ws : List (BitVec 32))
  | fill (p : Nat) (ws : List (BitVec 32)) (sers : List (BitVec 64))
  | top (ws : List (BitVec 32)) (sers : List (BitVec 64))
  /-- behind the first maker, the type is new -/
  | first (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ : Nat) (sers : List (BitVec 64))
  /-- behind the first maker, `c` the type's least place -/
  | again (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v₀ c : Nat) (sers : List (BitVec 64))
  /-- before the second maker: `c` the type's least place in the table `ws` of before, `wf` the table with the new links, `q` the word at `S + 3744` -/
  | named (st : Store) (img : StoreImg2) (vi : V.Img) (ws wf : List (BitVec 32)) (v₀ c : Nat) (q : BitVec 32) (sers : List (BitVec 64))
  /-- the variable is made, its place and the nest's least handle are not written yet -/
  | put (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v : Nat) (sers : List (BitVec 64))

/-- The registers that every cut before the makers keeps. -/
def OpenRegs (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx

/-- The facts of the entry `t`. -/
def OpenEntry (V : Tables2) (mk : Nat) (x : OpenArgs V) (t : MachineData) : Prop :=
  (ctxOpenC V).args x t ∧ (ctxOpenC V).acc x t ∧ StackOK (mk + 32) t ∧ mk + 32 < 2 ^ 64 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at a cut: the return cell, the whole reservation, the store's cells, the table and the places' words, the caller's frame. -/
def OpenMem (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (top : BitVec 64) (ws : List (BitVec 32)) (sers : List (BitVec 64)) (q : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (mk + 32)) (mk + 32) ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗ CtxCells t.regs.r14.toBitVec top x.low ws ∗
      PlaceCells t.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ q)) ∗ R)

/-- The table over the first `p` places. -/
def TabAt {V : Tables2} (x : OpenArgs V) (p : Nat) (ws : List (BitVec 32)) : Prop := ∃ tp, CtxTab x.st (padTo x.opened p) (padTo x.lows p) tp ws

/-- The registers behind the first maker: the type and the count of the nest are still pushed. -/
structure MidRegs (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 16#64
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  rdi : s.regs.rdi = t.regs.rdi

/-- What stands behind the first maker: `v₀` is the variable number 0 of the type. -/
structure One {V : Tables2} (x : OpenArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) (v₀ : Nat) : Prop where
  made : Made x.st x.img st img
  vok : V.ok st img vi
  vacc : V.acc t.regs.r14.toBitVec vi
  run : x.st.internE2 (.fvar nameBase t.regs.rsi.toBitVec.toNat) = some (v₀, st)
  view : st.viewE? v₀ = some (.fvar nameBase t.regs.rsi.toBitVec.toNat)

structure PutOK {V : Tables2} (x : OpenArgs V) (t : MachineData) (st : Store) (img : StoreImg2) (vi : V.Img) (ws : List (BitVec 32)) (v : Nat) : Prop where
  made : Made x.st x.img st img
  vok : V.ok st img vi
  vacc : V.acc t.regs.r14.toBitVec vi
  run : openS x.st x.opened t.regs.rdi.toBitVec.toNat t.regs.rsi.toBitVec.toNat = some (v, st)
  view : ∃ i T, st.viewE? v = some (.fvar i T)
  fresh : ∀ w ∈ padTo x.opened t.regs.rdi.toBitVec.toNat, w ≠ v
  len : ws.length = 262144
  tab : ∀ (ws' : List (BitVec 32)) (m : Nat) (tp : BitVec 64), ws'.length = 262144 → tp.toNat = t.regs.rdi.toBitVec.toNat + 1 → cwd ws' t.regs.rdi.toBitVec.toNat 0 = v →
    cwd ws' t.regs.rdi.toBitVec.toNat 3 = m → m ≤ v → (∀ q j, j < 4 → ¬ (q = t.regs.rdi.toBitVec.toNat ∧ (j = 0 ∨ j = 3)) → cwd ws' q j = cwd ws q j) →
    CtxTab st (padTo x.opened t.regs.rdi.toBitVec.toNat ++ [v]) (padTo x.lows t.regs.rdi.toBitVec.toNat ++ [m]) tp ws'
  prev : t.regs.rdx.toBitVec ≠ 0#64 → 0 < t.regs.rdi.toBitVec.toNat ∧ x.lows[t.regs.rdi.toBitVec.toNat - 1]?.getD 0 = cwd ws (t.regs.rdi.toBitVec.toNat - 1) 3

/-- The memory behind the first maker: the type and the nest's count stand below the return cell. -/
def OpenMem2 (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (top : BitVec 64) (ws : List (BitVec 32)) (sers : List (BitVec 64)) (q : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 mk) mk ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗ CtxCells t.regs.r14.toBitVec top x.low ws ∗
      PlaceCells t.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ q)) ∗ R)

/-- The memory before the second maker: the depth stands below the two. -/
def OpenMem3 (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (img : StoreImg2) (vi : V.Img) (top : BitVec 64) (ws : List (BitVec 32)) (sers : List (BitVec 64)) (q : BitVec 32) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗ memRegion (t.regs.rsp.toBitVec - 32#64 - BitVec.ofNat 64 mk) mk ∗
    ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img ∗ V.cells t.regs.r14.toBitVec vi ∗ CtxCells t.regs.r14.toBitVec top x.low ws ∗
      PlaceCells t.regs.r14.toBitVec x.first x.left x.ser sers x.tab ∗ ((t.regs.r14.toBitVec + 3744#64) ↦₃₂ q)) ∗ R)

/-- The registers before the second maker. -/
structure NamedRegs (t s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64
  rbx : s.regs.rbx = t.regs.rbx
  rbp : s.regs.rbp = t.regs.rbp
  r12 : s.regs.r12 = t.regs.r12
  r13 : s.regs.r13 = t.regs.r13
  r14 : s.regs.r14 = t.regs.r14
  r15 : s.regs.r15 = t.regs.r15
  df : s.df = false
  kept : Kept t s
  rsi : s.regs.rsi = t.regs.rsi

/-- The word at `S + 3744` behind the opening of a variable of the number `n` at the depth `d`. -/
def mqNum (st : Store) (opened : List Handle) (mq : BitVec 32) (d n : Nat) : BitVec 32 :=
  if mqName ≤ n ∧ ¬ (mq.toNat < d ∧ st.mqStandsAt opened mq.toNat = true) then BitVec.ofNat 32 d else mq

/-- The variable number 0 of a type changes nothing. -/
theorem mqPlaceAt_first {st : Store} {v T : Handle} (hv : st.viewE? v = some (.fvar nameBase T)) (o : List Handle) (mq : BitVec 32) (d : Nat) : st.mqPlaceAt o mq d v = mq := by
  unfold Store.mqPlaceAt Store.mqHigh
  rw [hv]
  exact ite_eq_right fun h => absurd (of_decide_eq_true h.1) (by unfold mqName; lia)

/-- What a store says of the names given is said of them in every store that has grown. -/
theorem mqStandsAt_ext {st st' : Store} (hx : Ext st st') {o : List Handle} {p : Nat} (h : ∀ v, o[p]? = some v → v ≠ 0 → ∃ n, st.viewE? v = some n) (h0 : st'.viewE? 0 = none) (h0' : st.viewE? 0 = none) :
    st'.mqStandsAt o p = st.mqStandsAt o p := by
  unfold Store.mqStandsAt
  cases ho : o[p]? with
  | none => rfl
  | some v =>
    dsimp only
    unfold Store.mqHigh
    by_cases hv : v = 0
    · rw [hv, h0, h0']
    · obtain ⟨n, hn⟩ := h v ho hv
      rw [hn, hx.viewE? hn]

/-- **What stands before the second maker**: the links are written, the last variable of the type is found, its number is `i`, and `n = i + 1` is asked for. -/
structure NamedOK {V : Tables2} (x : OpenArgs V) (t : MachineData) (st : Store) (ws wf : List (BitVec 32)) (c : Nat) (q : BitVec 32) (n : Nat) : Prop where
  ty : tyAt st (padTo x.opened t.regs.rdi.toBitVec.toNat) c = some t.regs.rsi.toBitVec.toNat
  own : cwd ws c 1 = c
  len : wf.length = 262144
  words : ∀ q j, j < 4 → cwd wf q j = if q = t.regs.rdi.toBitVec.toNat ∧ j = 2 then cwd ws c 2 else if q = t.regs.rdi.toBitVec.toNat ∧ j = 1 then c else
      if q = c ∧ j = 2 then t.regs.rdi.toBitVec.toNat else cwd ws q j
  num : ∃ i, st.viewE? (cwd ws (cwd ws c 2) 0) = some (.fvar i t.regs.rsi.toBitVec.toNat) ∧ n = i + 1
  mq : q = mqNum st x.opened x.mq t.regs.rdi.toBitVec.toNat n

/-- The reservation, word by word: three pushes, a return cell, the maker's. -/
theorem open_split (r : BitVec 64) {mk : Nat} (hd : mk + 32 < 2 ^ 64) : memRegion (r - BitVec.ofNat 64 (mk + 32)) (mk + 32) =
    memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 32#64 - BitVec.ofNat 64 mk) mk := by
  rw [region_top_split (n := 8) (by lia) hd, show r - BitVec.ofNat 64 8 = r - 8#64 from rfl, show mk + 32 - 8 = mk + 24 by lia,
    region_top_split (r := r - 8#64) (d := mk + 24) (n := 8) (by lia) (by lia), show r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show mk + 24 - 8 = mk + 16 by lia,
    region_top_split (r := r - 16#64) (d := mk + 16) (n := 8) (by lia) (by lia), show r - 16#64 - BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show mk + 16 - 8 = mk + 8 by lia,
    region_top_split (r := r - 24#64) (d := mk + 8) (n := 8) (by lia) (by lia), show r - 24#64 - BitVec.ofNat 64 8 = r - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show mk + 8 - 8 = mk by lia]

def openCuts (V : Tables2) (mk : Nat) (x : OpenArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (OpenCut V) where
  lab
    | .entry => "ctx_open" | .off .. => "ctx_open__off" | .fill .. => "ctx_open__fill" | .top .. => "ctx_open__top"
    | .first .. => "ctx_open__first" | .again .. => "ctx_open__again" | .put .. => "ctx_open__put" | .named .. => "ctx_open__named"
  pre
    | .entry => fun s => OpenRegs t s ∧ OpenEntry V mk x t
    | .off p ws => fun s => OpenRegs t s ∧ OpenEntry V mk x t ∧ s.regs.rax.toBitVec.toNat = p ∧ t.regs.rdi.toBitVec.toNat < p ∧ p ≤ x.opened.length ∧ TabAt x p ws
    | .fill p ws sers => fun s => OpenRegs t s ∧ OpenEntry V mk x t ∧ s.regs.rax.toBitVec.toNat = p ∧ p < t.regs.rdi.toBitVec.toNat ∧ x.opened.length ≤ p ∧
        t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x p ws ∧ SersAt x p sers
    | .top ws sers => fun s => OpenRegs t s ∧ OpenEntry V mk x t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x t.regs.rdi.toBitVec.toNat ws ∧ SersAt x t.regs.rdi.toBitVec.toNat sers
    | .first st img vi ws v₀ sers => fun s => MidRegs t s ∧ OpenEntry V mk x t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x t.regs.rdi.toBitVec.toNat ws ∧ One x t st img vi v₀ ∧
        s.regs.rax.toBitVec.toNat = v₀ ∧ (∀ q, tyAt st (padTo x.opened t.regs.rdi.toBitVec.toNat) q ≠ some t.regs.rsi.toBitVec.toNat) ∧ SersAt x t.regs.rdi.toBitVec.toNat sers
    | .again st img vi ws v₀ c sers => fun s => MidRegs t s ∧ OpenEntry V mk x t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x t.regs.rdi.toBitVec.toNat ws ∧ One x t st img vi v₀ ∧
        s.regs.rcx.toBitVec.toNat = c ∧ s.regs.r8.toBitVec = s.regs.rcx.toBitVec <<< 4 ∧
        tyAt st (padTo x.opened t.regs.rdi.toBitVec.toNat) c = some t.regs.rsi.toBitVec.toNat ∧ cwd ws c 1 = c ∧
        SersAt x t.regs.rdi.toBitVec.toNat sers
    | .named st img vi ws wf v₀ c q sers => fun s => NamedRegs t s ∧ OpenEntry V mk x t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ TabAt x t.regs.rdi.toBitVec.toNat ws ∧ One x t st img vi v₀ ∧
        NamedOK x t st ws wf c q s.regs.rdi.toBitVec.toNat ∧ SersAt x t.regs.rdi.toBitVec.toNat sers
    | .put st img vi ws v sers => fun s => OpenRegs t s ∧ OpenEntry V mk x t ∧ t.regs.rdi.toBitVec.toNat < 65536 ∧ s.regs.rax.toBitVec.toNat = v ∧
        s.regs.r8.toBitVec = s.regs.rdi.toBitVec <<< 4 ∧ PutOK x t st img vi ws v ∧ SersAt x t.regs.rdi.toBitVec.toNat sers
  mem
    | .entry => fun _ => SepProp.Satisfies (OpenMem V mk x R ra t x.img x.vi x.top x.ws x.sers x.mq)
    | .off _ ws => fun _ => SepProp.Satisfies (OpenMem V mk x R ra t x.img x.vi x.top ws x.sers x.mq)
    | .fill _ ws sers | .top ws sers => fun _ => SepProp.Satisfies (OpenMem V mk x R ra t x.img x.vi x.top ws sers x.mq)
    | .first _ img vi ws _ sers | .again _ img vi ws _ _ sers => fun _ => SepProp.Satisfies (OpenMem2 V mk x R ra t img vi (t.regs.rdi.toBitVec + 1#64) ws sers x.mq)
    | .named _ img vi _ wf _ _ q sers => fun _ => SepProp.Satisfies (OpenMem3 V mk x R ra t img vi (t.regs.rdi.toBitVec + 1#64) wf sers q)
    | .put st img vi ws v sers => fun _ => SepProp.Satisfies (OpenMem V mk x R ra t img vi (t.regs.rdi.toBitVec + 1#64) ws sers (st.mqPlaceAt x.opened x.mq t.regs.rdi.toBitVec.toNat v))
  meas
    | .entry => fun _ => 2 ^ 70 | .off p _ => fun _ => 2 ^ 20 + p | .fill p _ _ => fun _ => 2 ^ 20 + (t.regs.rdi.toBitVec.toNat - p) | .top _ _ => fun _ => 100
    | .again .. => fun _ => 60 | .named .. => fun _ => 55 | .first .. => fun _ => 50 | .put .. => fun _ => 20

end ConLecheX86.F2.Prove.Ctx
