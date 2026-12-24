import ConLecheX86.F2.Prove.Walk.WnOld
import ConLecheX86.F2.Prove.Walk.WnPut
import ConLecheX86.F2.Prove.Walk.GoMOut
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Walk.GoN
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NInvQ WkInv Place IsPlace Says put_says Bnd FitsQ Shut0 OldOK NumCells keyN slotN nPut wnWords wnSlots oWn)
open ConLecheX86.Hand.Kept.WkTab (WkAcc)

/-- **The memo of a visit.** -/
structure MemN where
  gen : BitVec 32
  ws : List (BitVec 64)
  c48 : BitVec 64
  nst : NumSt

def MemN.length (m : MemN) : Nat := m.ws.length

structure GoMArgs (V : Tables2) where
  st : Store
  img : StoreImg2
  vi : V.Img
  As : Array Expr
  vs : List (BitVec 32)
  top : BitVec 64
  k : Nat
  E : Expr
  ws : MemN
  wbase : BitVec 64
  gen : BitVec 32
  lim : BitVec 64
  mi : Bool
  q : Nat
  b : Nat
  r : Rest := Rest.none
  pl : Place := .own 0
  mark : BitVec 64 := 0#64

/-- The argument handles. -/
def GoMArgs.args {V : Tables2} (x : GoMArgs V) : Array Handle := (x.vs.map (fun v => v.toNat)).toArray

/-- The count of values in sight: the key does not hold it (`Wn.Fits`); the older table's key names it (`Walk.KOK`). -/
def KOK (n k : Nat) : Prop := 0 < k ∧ k ≤ n ∧ (k < 2 ^ 16 ∨ k = n)

/-- **What a stage keeps of the memo**, `gen` the walk's number. -/
def MemoInv (r : Rest) (B : Nat) (args : Array Handle) (n : Nat) (st : Store) (gen : BitVec 32) (m : MemN) : Prop :=
  NumOK m.nst ∧ m.nst.num = gen.toNat ∧ 1 ≤ gen.toNat ∧ NInvQ r args n B st gen.toNat m.nst.wn ∧ OldOK args n st m.nst m.gen m.ws ∧
    WkInv r args n B st gen.toNat m.nst.wk

def StampsLe (_ : BitVec 32) (m : MemN) : Prop := ConLecheX86.Prove.Walk.StampsLe m.gen m.ws

theorem memoInv_ext {r : Rest} {q : Nat} {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st st' : Store}
    {gen : BitVec 32} {ws : MemN} (hm : MemoInv r q args n st gen ws) (hwf : st.WF2)
    (ha : ArgsDec st args As) (hwf' : st'.WF2) (hx : Ext st st') : MemoInv r q args n st' gen ws :=
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1.ext hn hwf ha hwf' hx, hm.2.2.2.2.1.ext hn hwf ha hwf' hx, WkInv.ext hn hm.2.2.2.2.2 hwf ha hwf' hx⟩

def MemN.put (m : MemN) (p : Place) (e d : Nat) (res : BitVec 32) : MemN := { m with nst := m.nst.put p e d res }

/-- **The put of a finished visit keeps the memo's clause** at the final store. -/
theorem memoInv_put {rq : Rest} {q : Nat} {As : Array Expr} {args : Array Handle} {n : Nat} (hn : n ≤ args.size) {st0 st' : Store}
    {gen : BitVec 32} {ws : MemN} (hm : MemoInv rq q args n st' gen ws)
    {p : Place} (hp : IsPlace p) {e d : Nat} (he : e < 2 ^ 32) (hdl : d < satLbr)
    (hcut : lbrCut st0 e d = false) (hwf0 : st0.WF) (ha0 : ArgsDec st0 args As) {E : Expr}
    (hdE : st0.decodeE e = some E) (hb : Bnd rq (d + q) E) {r : Nat} {res : BitVec 32} (hres : res.toNat = r)
    (hrun : instRevGoF2 memoNever args n n e d { st := st0 } = some (r, { st := st' })) (hwf' : st'.WF)
    (hx : Ext st0 st') : MemoInv rq q args n st' gen (ws.put p e d res) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
  rw [← h2] at h3 h4 h6
  obtain ⟨k1, k2, k3⟩ := put_says h1 h3 h4 h6 hp he hdl (Says.of_run hn (Nat.le_of_lt hdl) hcut hwf0 ha0 hdE hb hres hrun hwf' hx)
  have e1 : (ws.nst.put p e d res).num = ws.nst.num := NumSt.put_num _ _ _ _ _
  refine ⟨k1, e1.trans h2, by rw [← h2]; exact h3, ?_, fun h => h5 (by rw [← NumSt.put_old ws.nst p e d res, ← e1]; exact h), ?_⟩
  · rw [← h2]; exact k2
  · rw [← h2]; exact k3

/-- **A visit that fits is the visit over every value in sight.** -/
theorem run_whole {r : Rest} {As : Array Expr} {args : Array Handle} {n k b B e d : Nat} (hn : n ≤ args.size) (hk : k ≤ n) {st : Store} (hwf : st.WF) (ha : ArgsDec st args As)
    {E : Expr} (hd : st.decodeE e = some E) (hf : FitsQ r n k b B d E) :
    instRevGoF2 memoNever args n k e d { st := st } = instRevGoF2 memoNever args n n e d { st := st } := hf.whole hn hk hwf ha hd

/-- The stack's limit, the values' end and their count. -/
def StateCells (s14 lim top : BitVec 64) (k : Nat) : SepProp :=
  ((s14 + 56#64) ↦₆₄ lim) ∗ ((s14 + 448#64) ↦₆₄ top) ∗ ((s14 + 456#64) ↦₆₄ BitVec.ofNat 64 k)

/-- **The memo's cells**: the older table's and the counter's. -/
def OldPart (s14 wbase : BitVec 64) (m : MemN) : SepProp :=
  (((s14 + 532#64) ↦₃₂ m.gen) ∗ ((s14 + 928#64) ↦₆₄ wbase) ∗ (wbase ↦₆₄* m.ws) ∗ ((s14 + 3840#64) ↦₆₄ m.c48)) ∗ NumCells s14 m.nst

def MarkLaw (mark lim : BitVec 64) (m : MemN) : SepProp := ⌜m.nst.wk.mark = mark ∧ lim.toNat ≤ mark.toNat⌝

theorem markLaw_put (mark lim : BitVec 64) (m : MemN) (p : Place) (e d : Nat) (res : BitVec 32) : MarkLaw mark lim (m.put p e d res) = MarkLaw mark lim m := by
  unfold MarkLaw MemN.put NumSt.put; cases p <;> rfl

theorem markLaw_wk {mark lim : BitVec 64} {m : MemN} {v : ConLecheX86.Hand.Kept.WkTab.WkSt} (h : v.mark = m.nst.wk.mark) :
    MarkLaw mark lim { m with nst := { m.nst with wk := v } } = MarkLaw mark lim m := by unfold MarkLaw; rw [h]

def WalkCells {V : Tables2} (s14 : BitVec 64) (x : GoMArgs V) (_ : BitVec 32) (ws : MemN) : SepProp :=
  StateCells s14 x.lim x.top x.k ∗ OldPart s14 x.wbase ws ∗
    ConLecheX86.Prove.Store.pointsToWords32 (x.top - BitVec.ofNat 64 (4 * x.vs.length)) x.vs ∗ MarkLaw x.mark x.lim ws

def WalkCellsM {V : Tables2} (s14 : BitVec 64) (x : GoMArgs V) (gen : BitVec 32) (ws : MemN) : SepProp := WalkCells s14 x gen ws

variable [XHost]

/-- **The contract of `inst_rev_go_n`** (`Wn.goNC`) in these shapes. -/
def goMC (V : Tables2) (dm : Nat) (memo : Bool) (dd : Nat) : Contract (GoMArgs V) where
  pre x t := StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ V.cells t.regs.r14.toBitVec x.vi ∗
    WalkCellsM t.regs.r14.toBitVec x x.gen x.ws
  args x t := StoreImgOK2 x.st x.img ∧ V.ok x.st x.img x.vi ∧ ArgsDec x.st x.args x.As ∧
    x.k ≤ x.vs.length ∧ (memo = true → KOK x.vs.length x.k) ∧ (memo = true → True) ∧
    4 * x.vs.length ≤ x.top.toNat ∧
    t.regs.rdi.toBitVec.toNat < 2 ^ 32 ∧ x.st.decodeE t.regs.rdi.toBitVec.toNat = some x.E ∧
    t.regs.rbp.toBitVec.toNat < satLbr ∧ lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat = false ∧
    x.ws.length = aWords ∧ x.wbase.toNat + 8 * aWords ≤ 2 ^ 64 ∧
    (memo = true → x.mi = true) ∧ (x.mi = true → MemoInv x.r x.q x.args x.vs.length x.st x.gen x.ws) ∧
    StampsLe x.gen x.ws ∧ 48 + dm ≤ x.lim.toNat ∧
    (x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat → t.regs.rsp.toBitVec.toNat + 48 + dm ≤ dd + x.lim.toNat) ∧
    (memo = true → t.regs.r13.toBitVec = keyN 0 t.regs.rbp.toBitVec.toNat x.gen.toNat) ∧
    FitsQ x.r x.vs.length x.k x.b x.q t.regs.rbp.toBitVec.toNat x.E ∧ Shut0 x.st x.args x.vs.length x.b
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg2, ∃∗ vi' : V.Img, ∃∗ ws' : MemN,
    ⌜instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (s.regs.rax.toBitVec.toNat, { st := st' }) ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ MemoInv x.r x.q x.args x.vs.length st' x.gen ws' ∧ StampsLe x.gen ws'⌝ ∗
    (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
      WalkCellsM t.regs.r14.toBitVec x x.gen ws')
  res _ _ _ := True
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∧ V.acc t.regs.r14.toBitVec x.vi ∧
    WrOK x.wbase (8 * aWords) ∧ RdOK (x.top - BitVec.ofNat 64 (4 * x.vs.length)) (4 * x.vs.length) ∧ WrOK (t.regs.r14.toBitVec + oWn) (8 * wnWords) ∧
    WkAcc t.regs.r14.toBitVec

/-- **The contract of `inst_rev_go_n` with its room**: `dm` bytes are there before the guard is asked. A node of height class below 15 goes over to `inst_rev_go_b`, which asks no
guard and needs its room at once (`ClassRoom`); below a guard that has been asked `goMC`'s own clause gives them back for the children. -/
def goRC (V : Tables2) (dm dd : Nat) : Contract (GoMArgs V) :=
  { goMC V dm true dd with args := fun x t => (goMC V dm true dd).args x t ∧ dm ≤ dd ∧ dm ≤ t.regs.rsp.toBitVec.toNat }

/-- The key of the visit of the entry `t`. -/
abbrev keyOf {V : Tables2} (x : GoMArgs V) (t : MachineData) : BitVec 64 :=
  keyN t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat x.gen.toNat

abbrev slotAddr {V : Tables2} (x : GoMArgs V) (_ : MachineData) : BitVec 64 := x.pl.off

theorem runs_below {ι : Type} (C : X86WP.Loop.Cuts ι) {post : MachineState → Prop} {N : Nat}
    (h : ∀ i s, C.pre i s → C.meas i s < N → ∀ m, C.mem i s m → Runs (C.addr i) { s with dmem := m } (C.Tgt post (C.meas i s)))
    {i : ι} {l : String} (hl : C.lab i = l) {s : MachineData} (hpre : C.pre i s) (hlt : C.meas i s < N) (hmem : C.mem i s s.dmem) : Runs (Kraken.Labels.label! l) s post := by
  refine X86WP.Loop.Cuts.runs_label (C := { C with pre := fun i s => C.pre i s ∧ C.meas i s < N }) (post := post) (fun j s hp m hm => ?_) i hl ⟨hpre, hlt⟩ hmem
  refine Runs.mono (h j s hp.1 hp.2 m hm) fun st hst => ?_
  obtain hst | ⟨k, h1, h2, h3⟩ := hst
  · exact Or.inl hst
  · exact Or.inr ⟨k, h1, ⟨⟨h2.1, Nat.lt_trans h3 hp.2⟩, h2.2⟩, h3⟩

end ConLecheX86.F2.Prove.Walk.GoN
