import ConLecheX86.F2.Prove.Walk.LrTopWays
import ConLecheX86.F2.Prove.Walk.LrTopKey
import ConLecheX86.F2.Prove.Walk.LrStays
import ConLecheX86.F2.Prove.Walk.LrSide

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.F5c (LvOK)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK)
open ConLecheX86.Hand.Lx (LxOK LxCells LxAcc lxWordsN poolBase poolWs PoolGot PoolOK keyW)
open ConLecheX86.Hand.Kept.LrTab (IsKey Means valsOf)

namespace ConLecheX86.F2.Prove.Walk.LrTop
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Lr (TopArgs TopPre TopMem topC topF topFl revTop twoTop idle PinP PinOK PinFix SideOK lvSide lpGo go topF_stays Stays)
open ConLecheX86.F2.Prove.Walk.LrTopWays
open ConLecheX86.F2.Prove.Walk.LrTopKey (keyOf slotWords)
open ConLecheX86.F2.Prove.Walk.GoN (MemN)
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc NInvQ)

/-- The second memo table's cells: its mask, its base, its words. -/
def tabCells (S mask base : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((S + 3600#64) ↦₆₄ mask) ∗ ((S + 3608#64) ↦₆₄ base) ∗ (base ↦₆₄* ws)

/-- **The kept answers as a part of the view `V`.** -/
structure KeepSide [XHost] (V : Tables2) (fe : EnvV) where
  mask : BitVec 64
  base : BitVec 64
  len : Nat
  ws : V.Img → List (BitVec 64)
  other : BitVec 64 → V.Img → SepProp
  put : V.Img → List (BitVec 64) → V.Img
  mask64 : mask.toNat % 64 = 0
  room : mask.toNat + 64 ≤ 8 * len
  wrap : base.toNat + 8 * len ≤ 2 ^ 64
  length : ∀ {st img i}, V.ok st img i → (ws i).length = len
  cells : ∀ {st img i} S, V.ok st img i → V.cells S i = tabCells S mask base (ws i) ∗ other S i
  cells_put : ∀ {st img i} S ws', V.ok st img i → V.cells S (put i ws') = tabCells S mask base ws' ∗ other S i
  acc : ∀ {st img i S}, V.ok st img i → V.acc S i → WrOK base (8 * len)
  acc_put : ∀ {st img i S ws'}, V.ok st img i → V.acc S i → ws'.length = len → V.acc S (put i ws')
  read : ∀ {st img i q key}, V.ok st img i → slotWords (ws i) q = key →
    ConLecheX86.F2.Prove.Kept.MemoTable.lrBit ((ws i).getD (8 * q) 0) = true → Means fe st key ((ws i).getD (8 * q + 4) 0)
  write : ∀ {st img i ws' q key r}, V.ok st img i → ws'.length = len → slotWords ws' q = key →
    ConLecheX86.F2.Prove.Kept.MemoTable.lrBit (ws'.getD (8 * q) 0) = true → ws'.getD (8 * q + 4) 0 = r → Means fe st key r →
    (∀ n, (n < 8 * q ∨ 8 * q + 8 ≤ n) → ws'.getD n 0 = (ws i).getD n 0) → V.ok st img (put i ws')

/-- **The numbered walk's table and its counter as a part of the view `V`**; `V0` is the rest. -/
structure NumSide [XHost] (V V0 : Tables2) where
  num : V.Img → NumSt
  down : V.Img → V0.Img
  up : V0.Img → (c : NumSt) → NumOK c → V.Img
  numOK : ∀ i, NumOK (num i)
  cells : ∀ S i, V.cells S i = V0.cells S (down i) ∗ NumCells S (num i)
  cells_up : ∀ S i c h, V.cells S (up i c h) = V0.cells S i ∗ NumCells S c
  ok : ∀ {st img i}, V.ok st img i → V0.ok st img (down i)
  ok_up : ∀ {st img i} c h, V0.ok st img i → V.ok st img (up i c h)
  acc : ∀ {S i}, V.acc S i → V0.acc S (down i) ∧ NumAcc S
  acc_up : ∀ {S i} c h, V0.acc S i → NumAcc S → V.acc S (up i c h)

variable [XHost] {V V0 : Tables2} {fe : EnvV}

/-- **The frame's part for the kept answer.** -/
inductive Kp
  | none
  | some (q : Nat) (kw : BitVec 64) (W : List (BitVec 64))

/-- What holds of it, for the term `e`, the values `vs` and the constant node `L`. -/
def Kp.OK (K : KeepSide V fe) (e : Handle) (vs : List (BitVec 32)) (L : Handle) : Kp → Prop
  | .none => True
  | .some q kw W => vs.length ≤ 11 ∧ 8 * q + 8 ≤ K.len ∧ W.length = 6 ∧ IsKey e vs L (keyOf kw W)

/-- Its cells in the frame at `sp`: the place's word, the key word, the key's six words, a free word. -/
def Kp.mem (K : KeepSide V fe) (sp : BitVec 64) : Kp → SepProp
  | .none => ((sp + 64#64) ↦₆₄ 0#64) ∗ memRegion (sp + 72#64) 64
  | .some q kw W => ((sp + 64#64) ↦₆₄ (K.base + BitVec.ofNat 64 (64 * q))) ∗ (((sp + 72#64) ↦₆₄ kw) ∗ (((sp + 80#64) ↦₆₄* W) ∗ memRegion (sp + 128#64) 8))

/-- The frame's address. -/
def fp (t : MachineData) : BitVec 64 := t.regs.rsp.toBitVec - 168#64

/-- The four argument registers in the frame at `sp`. -/
def args4 (t : MachineData) (sp : BitVec 64) : SepProp :=
  ((sp + 32#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ (((sp + 40#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ (((sp + 48#64) ↦₆₄ t.regs.rdx.toBitVec) ∗
    ((sp + 56#64) ↦₆₄ t.regs.rcx.toBitVec)))

/-- What the pins fix. -/
def pinP (x : TopArgs V) (t : MachineData) (pooled : Bool) (pa : Nat) : PinP :=
  ⟨fp t, x.L, x.cn, x.usn, x.e, x.o, x.c, x.lxb, x.us, pooled, pa, x.nmOf⟩

/-- The address of the levels. -/
def lvAt (x : TopArgs V) (t : MachineData) : BitVec 64 := t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.usn + 4))

structure WalkCase (fe : EnvV) (x : TopArgs V) (t : MachineData) : Prop where
  lp : x.st.hasLP t.regs.rdi.toBitVec.toNat = true
  opn : lbrCut x.st t.regs.rdi.toBitVec.toNat 0 = false
  ovl : x.e.n = 0
  k16 : x.vs.length ≤ 65534
  rng : lbrCut x.st t.regs.rdi.toBitVec.toNat x.vs.length = true
  kpos : 0 < x.vs.length
  names : x.ks ≠ []
  names32 : x.ks.length < 2 ^ 32
  nid : idle x.ks x.us x.st = false
  find : fe.base.findH x.st x.cn = some x.c

omit [XHost] in
theorem size_args (x : TopArgs V) : x.args.size = x.vs.length := Range.Args.size_args x.toArgs

omit [XHost] in
/-- In this case the answer is the walk's. -/
theorem WalkCase.topF {x : TopArgs V} {t : MachineData} (h : WalkCase fe x t) :
    topF x.ph x.ks x.us x.args t.regs.rdi.toBitVec.toNat x.st =
      go x.ks x.us x.args x.vs.length x.vs.length t.regs.rdi.toBitVec.toNat 0 x.st := by
  unfold Lr.topF
  have hs := size_args x
  have h16 := h.k16
  rw [ite_eq_right (by rw [h.lp]; decide), ite_eq_right (by rw [h.opn]; decide), ite_eq_right, ite_eq_right (by rw [h.nid]; decide), hs]
  rintro (hp | hp | hp | hp)
  · simp [TopArgs.ph, h.ovl] at hp
  · lia
  · rw [hs, h.rng] at hp; cases hp
  · exact h.names hp

omit [XHost] in
/-- The two readings of 'the names stand for themselves'. -/
theorem lpIdPairs_idle {st : Store} : ∀ (ks us : List Handle), lpIdPairs st ks us = idle ks us st
  | [], us => by cases us <;> simp [lpIdPairs, idle]
  | k :: ks, [] => by simp [lpIdPairs, idle]
  | k :: ks, u :: us => by
    have ih := lpIdPairs_idle (st := st) ks us
    unfold lpIdPairs
    unfold idle at ih ⊢
    simp only [List.zip_cons_cons, List.all_cons]
    cases hv : st.viewL? u with
    | none => simp
    | some l =>
      cases l with
      | param n => by_cases h : n = k <;> simp [ih, h]
      | _ => simp

/-! ## The memory -/

/-- The memory at `inst_lr__pin`. -/
def pinMem (K : KeepSide V fe) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (kp : Kp) : SepProp :=
  savedMem ra t ∗ (kp.mem K (fp t) ∗ (args4 t (fp t) ∗ ((memRegion (fp t) 8 ∗ (((fp t + 8#64) ↦₆₄ lvAt x t) ∗ (memRegion (fp t + 16#64) 8 ∗ memRegion (fp t + 24#64) 8))) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMem x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img x.vi x.top0 x.k0 x.gen x.ws x.c0 x.lxws ∗ R)))))

/-- The memory of a call with the numbered walk's cells apart: `m` is the older table and the counter's state. -/
def TopMemN (V0 : Tables2) (x : TopArgs V) (B S top : BitVec 64) (img : StoreImg2) (vi : V0.Img) (tp kk : BitVec 64) (m : MemN) (lxws : List (BitVec 64)) : SepProp :=
  (StoreCells2 B S img ∗ (V0.cells S vi ∗ NumCells S m.nst) ∗ Range.Cells S top x.toArgs tp kk m.gen m.ws m.c48) ∗ (LxCells S x.lxb lxws ∗ EnvCells S x.e)

theorem topMem_dn (N : NumSide V V0) (x : TopArgs V) (B S top : BitVec 64) (img : StoreImg2) (vi : V.Img) (tp kk : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c48 : BitVec 64) (lxws : List (BitVec 64)) :
    TopMem x B S top img vi tp kk gen ws c48 lxws = TopMemN V0 x B S top img (N.down vi) tp kk ⟨gen, ws, c48, N.num vi⟩ lxws := by
  unfold TopMem TopMemN
  rw [N.cells]

theorem topMem_up (N : NumSide V V0) (x : TopArgs V) (B S top : BitVec 64) (img : StoreImg2) (vi : V0.Img) (tp kk : BitVec 64) (m : MemN) (h : NumOK m.nst)
    (lxws : List (BitVec 64)) :
    TopMem x B S top img (N.up vi m.nst h) tp kk m.gen m.ws m.c48 lxws = TopMemN V0 x B S top img vi tp kk m lxws := by
  unfold TopMem TopMemN
  rw [N.cells_up]

/-- The memory at `inst_lr__num`: the pins and the walk's words are there, `c` is the counter's state. -/
def genMem (K : KeepSide V fe) (N : NumSide V V0) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (kp : Kp) (pooled : Bool) (pa : Nat)
    (c : NumSt) : SepProp :=
  savedMem ra t ∗ (kp.mem K (fp t) ∗ (args4 t (fp t) ∗ ((fp t ↦₆₄* (pinP x t pooled pa).words t.regs.r15.toBitVec) ∗
    (memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd - 168) ∗
      (TopMemN V0 x t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsi.toBitVec x.img (N.down x.vi) t.regs.rsi.toBitVec (BitVec.ofNat 64 x.vs.length)
        ⟨x.gen, x.ws, x.c0, c⟩ x.lxws ∗ R)))))

/-- The cuts: the pins, the number. -/
inductive PCut
  | pin (kp : Kp) (pooled : Bool) (pa : Nat)
  | gen (kp : Kp) (pooled : Bool) (pa : Nat) (c : NumSt)

/-- The ends: an outcome of the contract, or the way out with the answer. -/
def pinPost (dm dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  (topC V topFl dm dd).Outcome dd x R ra t st ∨
    (st.pc = Kraken.Labels.label! "inst_lr__out" ∧ InF t st.data ∧ ∃ (st' : Store) (img' : StoreImg2) (vi' : V.Img) (tp kk : BitVec 64) (g : BitVec 32)
      (ws : List (BitVec 64)) (c : BitVec 64) (lxws : List (BitVec 64)), Done x t st.data.regs.rax.toBitVec.toNat st' img' vi' g ws lxws ∧
        Satisfies (outMem dd x R ra t img' vi' tp kk g ws c lxws) st.data.dmem)

def pcuts (K : KeepSide V fe) (N : NumSide V V0) (dd : Nat) (x : TopArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts PCut where
  lab | .pin .. => "inst_lr__pin" | .gen .. => "inst_lr__num"
  pre
    | .pin kp pooled pa => fun s => InF t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.r10.toBitVec.toNat = x.ks.length ∧
        s.regs.r11.toBitVec = lvAt x t ∧ s.regs.rbx.toBitVec = (pinP x t pooled pa).w0 ∧ PinOK (pinP x t pooled pa) x.lxws ∧
        kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L
    | .gen kp pooled pa c => fun s => InF t s ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rbp.toBitVec = 0#64 ∧ s.regs.r12.toBitVec = fp t ∧ s.regs.rbx.toBitVec = (pinP x t pooled pa).w0 ∧
        PinOK (pinP x t pooled pa) x.lxws ∧ kp.OK K t.regs.rdi.toBitVec.toNat x.vs x.L ∧ NumOK c ∧ 1 ≤ c.num ∧
        c.old < c.num ∧ ∀ (r : Rest) (B : Nat), NInvQ r x.args x.vs.length B x.st c.num c.wn ∧
          ConLecheX86.F2.Prove.Walk.Wn.WkInv r x.args x.vs.length B x.st c.num c.wk
  mem
    | .pin kp _ _ => fun _ => Satisfies (pinMem K dd x R ra t kp)
    | .gen kp pooled pa c => fun _ => Satisfies (genMem K N dd x R ra t kp pooled pa c)
  meas | .pin .. => fun _ => 1 | .gen .. => fun _ => 0

end ConLecheX86.F2.Prove.Walk.LrTop
