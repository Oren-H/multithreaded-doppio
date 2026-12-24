import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Hand.Memo.Inst1Code
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.Inst1M
import ConLecheX86.F2.Prove.Walk.WnMemo

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.Inst1MF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.Wn (WkInv NumSt NumK NumOK NumCells NInv NFresh numW numW_toNat keyN keyN_again Fits oWn wnWords goWC clearC NArgs)
open ConLecheX86.F2.Prove.Walk.Inst1M (Args inst1C inst1C_pre Facts Live Regs)

/-! ## The key, the slot -/

/-- The key's first word of the call `(e, v, d)`: `(1 + 8 d) · 2^32 + e`. -/
def key0 (t : MachineData) : BitVec 64 :=
  BitVec.ofNat 64 ((1 + 8 * t.regs.rdx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat)

/-- The key register `((d · 8 + 1) << 32) | e` is the key's first word. -/
theorem key0_eq {rd re : BitVec 64} (hd : rd.toNat < 65535) (he : re.toNat < 2 ^ 32) :
    (rd * 8#64 + 1#64) <<< 32 ||| re = BitVec.ofNat 64 ((1 + 8 * rd.toNat) * 2 ^ 32 + re.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : (rd.toNat * (8 % 2 ^ 64) % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = 1 + 8 * rd.toNat := by lia
  rw [h1, Nat.mod_eq_of_lt (by lia : (1 + 8 * rd.toNat) * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by lia : (1 + 8 * rd.toNat) * 2 ^ 32 + re.toNat < 2 ^ 64),
    Nat.mul_comm (1 + 8 * rd.toNat) (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt he]

theorem key0_toNat {t : MachineData} (hd : t.regs.rdx.toBitVec.toNat < 65535)
    (he : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (key0 t).toNat = (1 + 8 * t.regs.rdx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat := by
  unfold key0
  rw [BitVec.toNat_ofNat]
  lia

/-- The zero-extended low half of a register below `2^32` is the register. -/
theorem zext32_eq {r : BitVec 64} (h : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  lia

/-- The table with a miss's three key words written into the slot at byte offset `o`. -/
def keyed (ws : List (BitVec 64)) (o : Nat) (k0 k1 : BitVec 64) : List (BitVec 64) :=
  ((ws.set (o / 8) k0).set (o / 8 + 1) k1).set (o / 8 + 2) 0#64

/-- A word of a slot inside a writable table. -/
theorem slot_wr [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e]; exact h.sub _ _ (by lia)

/-- The first word of a slot inside a writable table. -/
theorem slot_wr0 [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (hc : Y.toNat + 8 ≤ n) :
    WrOK (b + Y) 8 := by
  have e : b + Y = b + BitVec.ofNat 64 Y.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]; exact h.sub _ _ (by lia)

theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  lia

/-- The table image with the slot word `s`, the first table's words `ws` and the counter's state `c`. -/
def tblPut (m : TblImg) (s : BitVec 64) (ws : List (BitVec 64)) (c : NumK) : TblImg := { m with slot := s, ws := ws, num := c }

/-! ## The number of a new walk -/

/-- **A walk may begin at `c`**: no slot of its table carries `c`'s number, so whatever it is asked to hold for that number holds; the older table's
generation was taken for an earlier walk. -/
def Opens (c : NumK) : Prop :=
  1 ≤ c.1.num ∧ c.1.old < c.1.num ∧ ∀ (args : Array Handle) (n B : Nat) (st : Store), NInv args n B st c.1.num c.1.wn ∧ WkInv Rest.none args n B st c.1.num c.1.wk

/-- The number stepped. -/
def numStep (c : NumK) (h : c.1.num + 1 < 2 ^ 16) : NumK :=
  ⟨{ c.1 with num := c.1.num + 1 }, ⟨h, Nat.le_succ_of_le c.2.old, c.2.len, c.2.fresh.mono (Nat.le_succ _), c.2.wk.mono (Nat.le_succ _)⟩⟩

theorem numStep_opens (c : NumK) (h : c.1.num + 1 < 2 ^ 16) : Opens (numStep c h) :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.lt_succ_of_le c.2.old, fun _ _ _ _ => ⟨c.2.fresh.start h, WkInv.start c.2.wk h⟩⟩

def numOne (c : NumK) (ht : c.1.wk.turn.toNat + 1 < 2 ^ 32) : NumK := ⟨c.1.cleared, NumOK.cleared c.2.wk ht⟩

theorem numOne_opens (c : NumK) (ht : c.1.wk.turn.toNat + 1 < 2 ^ 32) : Opens (numOne c ht) :=
  ⟨Nat.le_refl _, Nat.zero_lt_one, fun _ _ _ _ => ⟨NFresh.start (N := 0) (NFresh.zero 0 wnWords) (by decide), WkInv.start (N := 0) (ConLecheX86.F2.Prove.Walk.Wn.wk_cleared c.2.wk ht 0) (by decide)⟩⟩

/-- The word of the number stepped. -/
theorem numW_succ {N : Nat} (h : N + 1 < 2 ^ 16) : numW N + 65536#32 = numW (N + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, numW_toNat (by lia), numW_toNat h, BitVec.toNat_ofNat]
  lia

/-- The register `r13` of the walk's call: the number and the depth. -/
theorem numKey {N : Nat} (hN1 : 1 ≤ N) (hN : N < 2 ^ 16) {r : BitVec 64} (hr : r.toNat < satLbr) : (BitVec.setWidth 64 (numW N) - r) <<< 32 - r * 40503#64 = keyN 0 r.toNat N := by
  rw [show numW N = BitVec.ofNat 32 (N * 65536) by unfold numW; rfl]
  exact keyN_again hr hN1 hN rfl

/-- The sixteen bytes that `inst_rev_n_clear` may use, as two words. -/
theorem region16 (r : BitVec 64) : memRegion (r - 32#64) 16 = memRegion (r - 32#64) 8 ∗ memRegion (r - 24#64) 8 := by
  have h := memRegion_split (r - 32#64) 8 8 (by decide)
  rw [show r - 32#64 + BitVec.ofNat 64 8 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  exact h

theorem sub16_16 (r : BitVec 64) : r - 16#64 - BitVec.ofNat 64 16 = r - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

/-- Every term's loose variables have a bound. -/
theorem bounded_ex (E : Expr) : ∃ b, ∀ n, b ≤ n → E.looseBVarsBounded n = true := by
  induction E with
  | bvar i => exact ⟨i + 1, fun n h => by simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; lia⟩
  | app f a ih1 ih2 | lam f a ih1 ih2 | forallE f a ih1 ih2 =>
    obtain ⟨b1, h1⟩ := ih1; obtain ⟨b2, h2⟩ := ih2
    exact ⟨b1 + b2, fun n h => by simp only [Expr.looseBVarsBounded, h1 n (by lia), h2 (n + 1) (by lia), h2 n (by lia), Bool.and_self]⟩
  | letE t v b ih1 ih2 ih3 =>
    obtain ⟨b1, h1⟩ := ih1; obtain ⟨b2, h2⟩ := ih2; obtain ⟨b3, h3⟩ := ih3
    exact ⟨b1 + b2 + b3, fun n h => by simp only [Expr.looseBVarsBounded, h1 n (by lia), h2 n (by lia), h3 (n + 1) (by lia), Bool.and_self]⟩
  | proj sn i s ih => obtain ⟨b, h⟩ := ih; exact ⟨b, fun n hn => by simp only [Expr.looseBVarsBounded, h n hn]⟩
  | _ => exact ⟨0, fun n _ => by simp [Expr.looseBVarsBounded]⟩

/-- **The slot after a miss's four writes**: the key words `k0`, `k1`, `0` and the answer `r` in the slot at the
offset `o`, every other slot as it was, as many words. -/
theorem final_words (ws : List (BitVec 64)) {o : Nat} (ho : o % 32 = 0) (hl : o + 32 ≤ 8 * ws.length)
    (k0 k1 r : BitVec 64) :
    slotW ((keyed ws o k0 k1).set (o / 8 + 3) r) (o / 32) 0 = k0.toNat ∧
      slotW ((keyed ws o k0 k1).set (o / 8 + 3) r) (o / 32) 1 = k1.toNat ∧
      slotW ((keyed ws o k0 k1).set (o / 8 + 3) r) (o / 32) 2 = 0 ∧
      slotW ((keyed ws o k0 k1).set (o / 8 + 3) r) (o / 32) 3 = r.toNat ∧
      (∀ j, j ≠ o / 32 → ∀ c, c < 4 →
        slotW ((keyed ws o k0 k1).set (o / 8 + 3) r) j c = slotW ws j c) ∧
      ((keyed ws o k0 k1).set (o / 8 + 3) r).length = ws.length := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | lia
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | lia
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | lia
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | lia
  · intro j hj c hc
    simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | lia
  · simp only [keyed, List.length_set]

/-- A slot's word as the stepper reads it (the default word `0#64`). -/
theorem slotW_eq (ws : List (BitVec 64)) (i c : Nat) : slotW ws i c = (ws.getD (4 * i + c) 0#64).toNat := rfl

variable [XHost]

/-- **The table's clause after a miss**: from the clause at `st`, a run of the memo-free top level of the call
`(e, [v], d)` from `st` to `st'` with the answer `r`, and the slot at the offset `Y` holding the call's key words
and `r`: the clause at `st'`, the same place, the access facts. -/
theorem miss_post {S : BitVec 64} {g m : TblImg} {st st' : Store} {e v d : Nat} {E Ev : Expr} {Y k0 k1 r s : BitVec 64} {c : NumK}
    (ho : Y.toNat % 32 = 0) (hl : Y.toNat + 32 ≤ 8 * m.ws.length) (hok : TblOK st m) (hsame : TblKeep g m)
    (hacc : TblAcc S m) (hwf : st.WF) (hwf' : st'.WF) (he : e < 2 ^ 32) (hv : v < 2 ^ 32) (hd : d < satLbr)
    (hdec : st.decodeE e = some E) (hEv : st.decodeE v = some Ev)
    (hq : instRevRangeWF2 memoNever st e #[v] 0 1 d = some (r.toNat, st'))
    (hk0 : k0.toNat = (1 + 8 * d) * 2 ^ 32 + e) (hk1 : k1.toNat = v) :
    TblOK st' (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) c) ∧
      TblKeep g (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) c) ∧
      TblAcc S (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) c) := by
  obtain ⟨f0, f1, f2, f3, fo, fl⟩ := final_words m.ws ho hl k0 k1 r
  have ha : ArgsDec st ([v] : List Nat).toArray #[Ev] :=
    ⟨rfl, fun j h _ => by
      have hj : j = 0 := by simp at h; lia
      subst hj; simpa using hEv⟩
  have hx : Ext st st' := range_ext hwf hdec ha hq
  have hm0 : IMInv st m.ws := (iminv_iff st m.ws).mpr (hok.inv1 hwf)
  have hkk : imKeyN e d [v] = some (slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 0,
      slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 1,
      slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 2) := by
    rw [f0, f1, f2, hk0, hk1]; rfl
  have hm1 := IMInv.write (i := Y.toNat / 32) hm0 hwf hwf' he hd (by simpa using hv) hdec ha hq hkk f3 fo
  have hs : TblSame m (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) c) :=
    ⟨rfl, rfl, rfl, rfl, rfl, fl, rfl⟩
  refine ⟨⟨fun _ => (iminv_iff st' _).mp hm1, hok.inv2.ext hwf hx, hok.geom.of_same hs,
    hok.long.ext hwf hx⟩, hsame.trans (TblKeep.of_ws2 hs rfl),
    TblAcc.same hs hacc⟩

/-- The cells of the call's image at the view `imT V g`. -/
theorem cells_vi {V : Tables2} {g : TblImg} (S : BitVec 64) (x : Args (imT V g)) :
    (imT V g).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells S x.vi.2) := rfl

/-- A slot's byte offset `Y` inside the table of the call's image. -/
def SlotIn {V : Tables2} {g : TblImg} (x : Args (imT V g)) (Y : BitVec 64) : Prop :=
  Y.toNat % 32 = 0 ∧ Y.toNat + 32 ≤ 8 * x.vi.2.ws.length

/-- The table image at the walk call: the slot word holds the slot, the slot holds the key, the counter the walk's number. -/
def tblRun {V : Tables2} {g : TblImg} (x : Args (imT V g)) (t : MachineData) (Y : BitVec 64) (c : NumK) : TblImg :=
  tblPut x.vi.2 (x.vi.2.base + Y) (keyed x.vi.2.ws Y.toNat (key0 t) t.regs.rsi.toBitVec) c

/-- The state with `r9`, `r10`, `r11` written as the values they are known to hold. -/
theorem wpS_regs3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {M : DataMem → Prop} {a b c : BitVec 64} (h9 : s.regs.r9.toBitVec = a) (h10 : s.regs.r10.toBitVec = b)
    (h11 : s.regs.r11.toBitVec = c)
    (hw : wpS p Q E { s with regs := { s.regs with r9 := ⟨a⟩, r10 := ⟨b⟩, r11 := ⟨c⟩ } } M) :
    wpS p Q E s M := by
  subst h9 h10 h11
  exact hw

/-- The cells of a pair image at the view `imT V g`. -/
theorem cells_pair {V : Tables2} {g : TblImg} (S : BitVec 64) (a : V.Img) (b : TblImg) :
    (imT V g).cells S ((a, b) : V.Img × TblImg) = (V.cells S a ∗ tblCells S b) := rfl

/-- The image's counter at the walk call. -/
theorem tblRun_num {V : Tables2} {g : TblImg} (x : Args (imT V g)) (t : MachineData) (Y : BitVec 64) (c : NumK) : (tblRun x t Y c).num = c := rfl

/-- The memory at `run` (`s.rsp = t.rsp`): the return cell, the pad word, the callee's return slot and grant, the
cells (the table `m`), the frame. -/
def RunMem {V : Tables2} {g : TblImg} (dd : Nat) (x : Args (imT V g)) (R : SepProp) (ra : Int64) (s : MachineData)
    (m : TblImg) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec m) ∗
      Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 x.gen x.ws x.c0) ∗ R)

def AtGen (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rbp = t.regs.rdx ∧ s.regs.rbx = t.regs.rbx ∧
    s.regs.r12 = t.regs.r12 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

def GenMem {V : Tables2} {g : TblImg} (dd : Nat) (x : Args (imT V g)) (R : SepProp) (ra : Int64) (t s : MachineData) (m : TblImg) : SepProp :=
  ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion s.regs.rsp.toBitVec 8 ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec m) ∗
      Inst1M.Cells s.regs.r14.toBitVec x (s.regs.r14.toBitVec + 468#64) 1#64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) x.gen x.ws x.c0) ∗ R)

/-! ## The cut table -/

inductive Cut | entry | go | obs (Y : BitVec 64) | run (c : NumK) (Y : BitVec 64) | gen (c : NumK) (Y : BitVec 64)

def cuts (V : Tables2) (g : TblImg) (dm dd : Nat) (x : Args (imT V g)) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab
    | .entry => "inst1_m"
    | .go => "inst1_m__go"
    | .obs _ => "inst1_m__imobs"
    | .run _ _ => "inst1_m__mmrun"
    | .gen _ _ => "inst1_m__gen"
  pre
    | .entry => fun s => s = t ∧ Facts (imT V g) dm dd x t
    | .go => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ Live x t
    | .obs Y => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ Live x t ∧
        t.regs.rdx.toBitVec.toNat < 65534 ∧ SlotIn x Y ∧ s.regs.r9.toBitVec = x.vi.2.base + Y ∧
        s.regs.r10.toBitVec = key0 t ∧ s.regs.r11.toBitVec = t.regs.rsi.toBitVec
    | .run c Y => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) ∧
        t.regs.rdx.toBitVec.toNat < 65534 ∧ SlotIn x Y ∧ Opens c
    | .gen _ Y => fun s => AtGen t s ∧ Facts (imT V g) dm dd x t ∧ (Live x t ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat) ∧ t.regs.rdx.toBitVec.toNat < 65534 ∧ SlotIn x Y
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((inst1C (imT V g) dm dd).pre x t.noMem ∗ R))
    | .go => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
          (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec x.vi.2) ∗
          Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 x.gen x.ws x.c0) ∗ R))
    | .obs _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
          (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec x.vi.2) ∗
          Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 x.gen x.ws x.c0) ∗ R))
    | .run c Y => fun s => SepProp.Satisfies (RunMem dd x R ra s (tblRun x t Y c))
    | .gen c Y => fun s => SepProp.Satisfies (GenMem dd x R ra t s (tblRun x t Y c))
  meas
    | .entry => fun _ => 4
    | .go => fun _ => 3
    | .obs _ => fun _ => 2
    | .run _ _ => fun _ => 1
    | .gen _ _ => fun _ => 0

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {g : TblImg} {dm dd : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k)
    (x : Args (imT V g)) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  rw [inst1C_pre, cells_vi]
  simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok (by rw [hdec]; rfl)
  have hfld := Inst1M.lbrCut_fld hok hdec s.regs.rdx.toBitVec.toNat
  rw [← Inst1M.fld_r8] at hfld
  have hrax := Inst1M.zext_rdi hrdi
  have hvd' : (x.st.decodeE s.regs.rdi.toBitVec.toNat).isSome := by rw [hdec]; rfl
  xrun hk
  all_goals first
    |
      (have h2 := Inst1M.ult_eq (by assumption : s.regs.rdx.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
       have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false := by
         rw [hfld]; apply Inst1M.cut_false; right
         simp only [decide_eq_true_eq] at h2; lia
       xcut .go
       · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
       · simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
         xsep hm)
    |
      (have h1 := Inst1M.ult_eq (by assumption :
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = true)
       have h2 := Inst1M.ult_eq (by assumption : s.regs.rdx.toBitVec.ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = false)
       have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = true := by
         rw [hfld]
         simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1 h2
         exact Inst1M.cut_true h1 (Nat.le_of_not_lt h2)
       xend
       refine Inst1M.i1_ret x.st x.img x.vi x.top0 x.k0 x.one0 x.gen x.ws x.c0 hdd rfl hdf
         ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨?_, hok, hvok, hvacc, Grow2.refl _, hlen, hsl⟩ ?_
       · rw [Inst1M.inst1_cut hok.wf hvd' hvd hcut]; exact congrArg (fun v => some (v, x.st)) hrax.symm
       · rw [cells_vi]
         simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
         xsep hm)
    |
      (have h1 := Inst1M.ult_eq (by assumption :
        (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
          (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = false)
       have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rdx.toBitVec.toNat = false := by
         rw [hfld]; apply Inst1M.cut_false; left
         simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1; lia
       xcut .go
       · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
       · simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
         xsep hm)

/-- **To the cut `obs`** from a state `s2` that has `s`'s registers but for `r9`, `r10`, `r11` (and `rax`). -/
theorem to_obs {V : Tables2} {g : TblImg} {dm dd : Nat} {x : Args (imT V g)} {R : SepProp} {ra : Int64}
    {t s s2 : MachineData} {Y : BitVec 64} {M : DataMem → Prop} (hR : Regs t s) (hF : Facts (imT V g) dm dd x t)
    (hL : Live x t) (hcx : t.regs.rdx.toBitVec.toNat < 65534) (hY : SlotIn x Y)
    (e1 : s2.regs.rsp = s.regs.rsp) (e2 : s2.regs.rdi = s.regs.rdi) (e3 : s2.regs.rsi = s.regs.rsi)
    (e4 : s2.regs.rdx = s.regs.rdx) (e5 : s2.regs.rbx = s.regs.rbx) (e6 : s2.regs.rbp = s.regs.rbp)
    (e7 : s2.regs.r12 = s.regs.r12) (e8 : s2.regs.r13 = s.regs.r13) (e9 : s2.regs.r14 = s.regs.r14)
    (e10 : s2.regs.r15 = s.regs.r15) (e11 : s2.df = s.df) (h9 : s2.regs.r9.toBitVec = x.vi.2.base + Y)
    (h10 : s2.regs.r10.toBitVec = key0 t) (h11 : s2.regs.r11.toBitVec = t.regs.rsi.toBitVec)
    (hM : ∀ m, M m → SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
        (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec x.vi.2) ∗
        Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 x.gen x.ws x.c0) ∗ R)) m) :
    ExitS (fun a s' => X86WP.Runs a s' ((cuts V g dm dd x R ra t).Tgt ((inst1C (imT V g) dm dd).Outcome dd x R ra t) 3))
      (Kraken.Labels.label! "inst1_m__imobs") s2 M := by
  obtain ⟨hsp, hdi, hsi, hdx, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept⟩ := hR
  xcut (.obs Y)
  · exact ⟨⟨by rw [e1]; exact hsp, e2.trans hdi, e3.trans hsi, e4.trans hdx, ⟨e5.trans hbx, e6.trans hbp, e7.trans h12,
      e8.trans h13, e9.trans h14, e10.trans h15⟩, e11.trans hdf, hkept⟩, hF, hL, hcx, hY, h9, h10, h11⟩
  · rw [e1, e9, e10]; exact hM m hm

/-- `to_obs` at the state the steps leave: `s` with new `r8`, `r9`, `r10`, `r11`. Its `rax`, its three new values and the rest are
variables HERE, so that the checker tells it from `s` at the first register: at the stepped state itself `rax` is still that of
`s`, and the comparison of the two states would go on to `r9` and unfold the hash. -/
theorem to_obs_step {V : Tables2} {g : TblImg} {dm dd : Nat} {x : Args (imT V g)} {R : SepProp} {ra : Int64}
    {t s : MachineData} {Y : BitVec 64} {M : DataMem → Prop} (hR : Regs t s) (hF : Facts (imT V g) dm dd x t)
    (hL : Live x t) (hcx : t.regs.rdx.toBitVec.toNat < 65534) (hY : SlotIn x Y)
    (hM : ∀ m, M m → SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
        (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec x.vi.2) ∗
        Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 x.gen x.ws x.c0) ∗ R)) m) :
    ∀ a b8 b9 b10 b11 z f d, b9 = x.vi.2.base + Y → b10 = key0 t → b11 = t.regs.rsi.toBitVec →
    ExitS (fun a s' => X86WP.Runs a s' ((cuts V g dm dd x R ra t).Tgt ((inst1C (imT V g) dm dd).Outcome dd x R ra t) 3))
      (Kraken.Labels.label! "inst1_m__imobs")
      ({ regs := { rax := a, rbx := s.regs.rbx, rcx := s.regs.rcx, rdx := s.regs.rdx, rsi := s.regs.rsi,
                   rdi := s.regs.rdi, rsp := s.regs.rsp, rbp := s.regs.rbp, r8 := ⟨b8⟩, r9 := ⟨b9⟩, r10 := ⟨b10⟩,
                   r11 := ⟨b11⟩, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 },
         zmms := z, status := f, df := s.df, dmem := d } : MachineData)
      M := by
  intro a b8 b9 b10 b11 z f d h9 h10 h11
  exact to_obs hR hF hL hcx hY rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h9 h10 h11 hM

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {g : TblImg} {dm dd : Nat} {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, hL⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    xend
    exact Inst1M.i1_exh h14 h15 hdf hkept (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_frame hm)))
  ·
    have h1 := Inst1M.ult_eq (by assumption : s.regs.rdx.toBitVec.ult 65534#64 = true)
    have hcx4 : t.regs.rdx.toBitVec.toNat < 65534 := by
      rw [← hdx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; lia
    have hcx : t.regs.rdx.toBitVec.toNat < satLbr := by unfold satLbr; lia
    have hgeo := htok.geom
    have hgend := geom_end1 hgeo
    obtain ⟨hJ, hY32, hYlen⟩ := TagByte.idx1 hgeo htacc.2.2.2.2.2.1 (((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
      ((s.regs.rdx.toBitVec * 8#64 + 1#64) <<< 32 ||| s.regs.rdi.toBitVec) * 1821285621#64) * 1821285621#64 *
      18446744072069020081#64) >>> 37)
    generalize hJe : ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
      ((s.regs.rdx.toBitVec * 8#64 + 1#64) <<< 32 ||| s.regs.rdi.toBitVec) * 1821285621#64) * 1821285621#64 *
      18446744072069020081#64) >>> 37 &&& (x.vi.snd.mask >>> 5) = J at hJ hY32 hYlen ⊢
    clear hJe
    have heb : s.regs.r14.toBitVec + J + 276828160#64 = s.regs.r14.toBitVec + 276828160#64 + BitVec.ofNat 64 J.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm J, ← BitVec.add_assoc]
    have hwT : WrOK (s.regs.r14.toBitVec + J + 276828160#64) 1 := by
      rw [heb]
      have := htacc.2.2.2.1
      rw [← h14] at this
      exact this.sub _ 1 (by lia)
    have hrT := RdOK.of_wr hwT
    have hY8 : (J <<< 5 + 8#64).toNat = (J <<< 5).toNat + 8 := toNat_add_c (by lia)
    have hY16 : (J <<< 5 + 16#64).toNat = (J <<< 5).toNat + 16 := toNat_add_c (by lia)
    have hY24 : (J <<< 5 + 24#64).toNat = (J <<< 5).toNat + 24 := toNat_add_c (by lia)
    have hw0 : WrOK (x.vi.snd.base + J <<< 5) 8 := slot_wr0 htacc' (by lia)
    have hw8 : WrOK (x.vi.snd.base + J <<< 5 + 8#64) 8 := slot_wr htacc' 8 (by lia)
    have hw16 : WrOK (x.vi.snd.base + J <<< 5 + 16#64) 8 := slot_wr htacc' 16 (by lia)
    have hw24 : WrOK (x.vi.snd.base + J <<< 5 + 24#64) 8 := slot_wr htacc' 24 (by lia)
    have hr0 : RdOK (x.vi.snd.base + J <<< 5) 8 := RdOK.of_wr hw0
    have hr8 : RdOK (x.vi.snd.base + J <<< 5 + 8#64) 8 := RdOK.of_wr hw8
    have hr16 : RdOK (x.vi.snd.base + J <<< 5 + 16#64) 8 := RdOK.of_wr hw16
    have hr24 : RdOK (x.vi.snd.base + J <<< 5 + 24#64) 8 := RdOK.of_wr hw24
    have hk0 : (s.regs.rdx.toBitVec * 8#64 + 1#64) <<< 32 ||| s.regs.rdi.toBitVec = key0 t := by
      rw [hdx, hdi]; exact key0_eq (by unfold satLbr at hcx; exact hcx) hrdi
    have hk1 : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) = t.regs.rsi.toBitVec := by
      rw [hsi]; exact zext32_eq hrsi
    have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
    refine TagByte.wpS_byte (F := ?fb) hJ (by decide) heb ?hb ?_
    case hb => xent
    intro tb
    xrun hk
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx4 ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx4 ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx4 ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    ·
      rename_i hh0 hh1 hh2
      xend
      have hwf := hok.wf
      have hm0 : IMInv x.st x.vi.snd.ws := (iminv_iff x.st x.vi.snd.ws).mpr (htok.inv1 hwf)
      have hd' : t.regs.rdx.toBitVec.toNat < 65535 := by unfold satLbr at hcx; exact hcx
      have s0 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 0 =
          (1 + 8 * t.regs.rdx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 0 = (J <<< 5).toNat / 8 by lia, hh0, hk0, key0_toNat hd' hrdi]
      have s1 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 1 = t.regs.rsi.toBitVec.toNat := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 1 = (J <<< 5 + 8#64).toNat / 8 by lia, hh1, hk1]
      have s2 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 2 = 0 := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 2 = (J <<< 5 + 16#64).toNat / 8 by lia, hh2]
        rfl
      have s3 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 3 = (x.vi.snd.ws.getD ((J <<< 5 + 24#64).toNat / 8) 0#64).toNat := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 3 = (J <<< 5 + 24#64).toNat / 8 by lia]
      have hkk : imKeyN t.regs.rdi.toBitVec.toNat t.regs.rdx.toBitVec.toNat [t.regs.rsi.toBitVec.toNat] =
          some (slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 0, slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 1,
            slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 2) := by
        rw [s0, s1, s2]; rfl
      have hres := IMInv.hit1 hm0 hwf hrdi hrsi hcx hvd (by rw [hdec]; rfl) hkk
      rw [s3] at hres
      refine Inst1M.i1_ret x.st x.img x.vi x.top0 x.k0 x.one0 x.gen x.ws x.c0 hdd ?_ hdf hsaved hkept
        ⟨hres, hok, hvok, hvacc, Grow2.refl _, hlen, hsl⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp]
      · rw [← hsp, ← h14, ← h15, cells_vi]
        have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
        simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
        xsep hm
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx4 ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm

end ConLecheX86.F2.Prove.Kept.Inst1MF3
