import ConLecheX86.Hand.Kept.ImView
import ConLecheX86.Hand.Memo.Inst1Code
import ConLecheX86.Hand.Memo.TagByte
import ConLecheX86.F2.Prove.Walk.Inst1M

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.Inst1MF3
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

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
  have h1 : (rd.toNat * (8 % 2 ^ 64) % 2 ^ 64 + 1 % 2 ^ 64) % 2 ^ 64 = 1 + 8 * rd.toNat := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega : (1 + 8 * rd.toNat) * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (1 + 8 * rd.toNat) * 2 ^ 32 + re.toNat < 2 ^ 64),
    Nat.mul_comm (1 + 8 * rd.toNat) (2 ^ 32), ← Nat.two_pow_add_eq_or_of_lt he]

theorem key0_toNat {t : MachineData} (hd : t.regs.rdx.toBitVec.toNat < 65535)
    (he : t.regs.rdi.toBitVec.toNat < 2 ^ 32) :
    (key0 t).toNat = (1 + 8 * t.regs.rdx.toBitVec.toNat) * 2 ^ 32 + t.regs.rdi.toBitVec.toNat := by
  unfold key0
  rw [BitVec.toNat_ofNat]
  omega

/-- The zero-extended low half of a register below `2^32` is the register. -/
theorem zext32_eq {r : BitVec 64} (h : r.toNat < 2 ^ 32) : BitVec.setWidth 64 (BitVec.setWidth 32 r) = r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

/-- The table with a miss's three key words written into the slot at byte offset `o`. -/
def keyed (ws : List (BitVec 64)) (o : Nat) (k0 k1 : BitVec 64) : List (BitVec 64) :=
  ((ws.set (o / 8) k0).set (o / 8 + 1) k1).set (o / 8 + 2) 0#64

/-- A word of a slot inside a writable table. -/
theorem slot_wr [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (c : Nat) (hc : Y.toNat + c + 8 ≤ n) :
    WrOK (b + Y + BitVec.ofNat 64 c) 8 := by
  have e : b + Y + BitVec.ofNat 64 c = b + BitVec.ofNat 64 (Y.toNat + c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]; exact h.sub _ _ (by omega)

/-- The first word of a slot inside a writable table. -/
theorem slot_wr0 [XHost] {b Y : BitVec 64} {n : Nat} (h : WrOK b n) (hc : Y.toNat + 8 ≤ n) :
    WrOK (b + Y) 8 := by
  have e : b + Y = b + BitVec.ofNat 64 Y.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]; exact h.sub _ _ (by omega)

theorem toNat_add_c {Y : BitVec 64} {c : Nat} (h : Y.toNat + c < 2 ^ 64) :
    (Y + BitVec.ofNat 64 c).toNat = Y.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The first table does not wrap. -/
theorem geom_end1 {m : TblImg} (hg : TblGeom m) : m.base.toNat + 8 * m.ws.length ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, h, -, -⟩ := hg
  omega

/-- The table image with the slot word `s` and the first table's words `ws`. -/
def tblPut (m : TblImg) (s : BitVec 64) (ws : List (BitVec 64)) : TblImg := { m with slot := s, ws := ws }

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
    (repeat' split) <;> first | rfl | omega
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | omega
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | omega
  · simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | omega
  · intro j hj c hc
    simp only [slotW, keyed, InstMemo.getD_set_eq, List.length_set]
    (repeat' split) <;> first | rfl | omega
  · simp only [keyed, List.length_set]

/-- A slot's word as the stepper reads it (the default word `0#64`). -/
theorem slotW_eq (ws : List (BitVec 64)) (i c : Nat) : slotW ws i c = (ws.getD (4 * i + c) 0#64).toNat := rfl

variable [XHost]

/-- **The table's clause after a miss**: from the clause at `st`, a run of the memo-free top level of the call
`(e, [v], d)` from `st` to `st'` with the answer `r`, and the slot at the offset `Y` holding the call's key words
and `r`: the clause at `st'`, the same place, the access facts. -/
theorem miss_post {S : BitVec 64} {g m : TblImg} {st st' : Store} {e v d : Nat} {E Ev : Expr} {Y k0 k1 r s : BitVec 64}
    (ho : Y.toNat % 32 = 0) (hl : Y.toNat + 32 ≤ 8 * m.ws.length) (hok : TblOK st m) (hsame : TblKeep g m)
    (hacc : TblAcc S m) (hwf : st.WF) (hwf' : st'.WF) (he : e < 2 ^ 32) (hv : v < 2 ^ 32) (hd : d < satLbr)
    (hdec : st.decodeE e = some E) (hEv : st.decodeE v = some Ev)
    (hq : instRevRangeWF2 memoNever st e #[v] 0 1 d = some (r.toNat, st'))
    (hk0 : k0.toNat = (1 + 8 * d) * 2 ^ 32 + e) (hk1 : k1.toNat = v) :
    TblOK st' (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r)) ∧
      TblKeep g (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r)) ∧
      TblAcc S (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r)) := by
  obtain ⟨f0, f1, f2, f3, fo, fl⟩ := final_words m.ws ho hl k0 k1 r
  have ha : ArgsDec st ([v] : List Nat).toArray #[Ev] :=
    ⟨rfl, fun j h _ => by
      have hj : j = 0 := by simp at h; omega
      subst hj; simpa using hEv⟩
  have hx : Ext st st' := range_ext hwf hdec ha hq
  have hm0 : IMInv st m.ws := (iminv_iff st m.ws).mpr (hok.inv1 hwf)
  have hkk : imKeyN e d [v] = some (slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 0,
      slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 1,
      slotW ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r) (Y.toNat / 32) 2) := by
    rw [f0, f1, f2, hk0, hk1]; rfl
  have hm1 := IMInv.write (i := Y.toNat / 32) hm0 hwf hwf' he hd (by simpa using hv) hdec ha hq hkk f3 fo
  have hs : TblSame m (tblPut m s ((keyed m.ws Y.toNat k0 k1).set (Y.toNat / 8 + 3) r)) :=
    TblSame.put m s fl rfl
  refine ⟨⟨fun _ => (iminv_iff st' _).mp hm1, hok.inv2.ext hwf hx, hok.geom.of_same hs,
    hok.long.ext hwf hx⟩, hsame.trans (TblKeep.of_ws2 hs rfl),
    TblAcc.same hs hacc⟩

/-- The cells of the call's image at the view `imT V g`. -/
theorem cells_vi {V : Tables2} {g : TblImg} (S : BitVec 64) (x : Args (imT V g)) :
    (imT V g).cells S x.vi = (V.cells S x.vi.1 ∗ tblCells S x.vi.2) := rfl

/-- A slot's byte offset `Y` inside the table of the call's image. -/
def SlotIn {V : Tables2} {g : TblImg} (x : Args (imT V g)) (Y : BitVec 64) : Prop :=
  Y.toNat % 32 = 0 ∧ Y.toNat + 32 ≤ 8 * x.vi.2.ws.length

/-- The table image at the walk call: the slot word holds the slot, the slot holds the key. -/
def tblRun {V : Tables2} {g : TblImg} (x : Args (imT V g)) (t : MachineData) (Y : BitVec 64) : TblImg :=
  tblPut x.vi.2 (x.vi.2.base + Y) (keyed x.vi.2.ws Y.toNat (key0 t) t.regs.rsi.toBitVec)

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

/-- The memory at `run` (`s.rsp = t.rsp`): the return cell, the pad word, the callee's return slot and grant, the
cells (generation `gen`, area `ws`, the table `m`), the frame. -/
def RunMem {V : Tables2} {g : TblImg} (dd : Nat) (x : Args (imT V g)) (R : SepProp) (ra : Int64) (s : MachineData)
    (gen : BitVec 32) (ws : List (BitVec 64)) (m : TblImg) : SepProp :=
  (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗
    memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗
    ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗
      (V.cells s.regs.r14.toBitVec x.vi.1 ∗ tblCells s.regs.r14.toBitVec m) ∗
      Inst1M.Cells s.regs.r14.toBitVec x x.top0 x.k0 x.one0 gen ws x.c0) ∗ R)

/-! ## The cut table -/

inductive Cut | entry | go | obs (Y : BitVec 64) | run (gn : BitVec 32) (ws : List (BitVec 64)) (Y : BitVec 64)

def cuts (V : Tables2) (g : TblImg) (dm dd : Nat) (x : Args (imT V g)) (R : SepProp) (ra : Int64)
    (t : MachineData) : Cuts Cut where
  lab
    | .entry => "inst1_m"
    | .go => "inst1_m__go"
    | .obs _ => "inst1_m__imobs"
    | .run _ _ _ => "inst1_m__mmrun"
  pre
    | .entry => fun s => s = t ∧ Facts (imT V g) dm dd x t
    | .go => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ Live x t
    | .obs Y => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ Live x t ∧
        t.regs.rdx.toBitVec.toNat < satLbr ∧ SlotIn x Y ∧ s.regs.r9.toBitVec = x.vi.2.base + Y ∧
        s.regs.r10.toBitVec = key0 t ∧ s.regs.r11.toBitVec = t.regs.rsi.toBitVec
    | .run gn ws Y => fun s => Regs t s ∧ Facts (imT V g) dm dd x t ∧ Live x t ∧
        t.regs.rdx.toBitVec.toNat < satLbr ∧ SlotIn x Y ∧
        ws.length = aWords ∧ (∀ P, MemoOK P 0 gn ws) ∧ StampsLe gn ws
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
    | .run gn ws Y => fun s => SepProp.Satisfies (RunMem dd x R ra s gn ws (tblRun x t Y))
  meas
    | .entry => fun _ => 4
    | .go => fun _ => 3
    | .obs _ => fun _ => 2
    | .run _ _ _ => fun _ => 1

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
         simp only [decide_eq_true_eq] at h2; omega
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
         simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1; omega
       xcut .go
       · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
       · simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
         xsep hm)

/-- **To the cut `obs`** from a state `s2` that has `s`'s registers but for `r9`, `r10`, `r11` (and `rax`). -/
theorem to_obs {V : Tables2} {g : TblImg} {dm dd : Nat} {x : Args (imT V g)} {R : SepProp} {ra : Int64}
    {t s s2 : MachineData} {Y : BitVec 64} {M : DataMem → Prop} (hR : Regs t s) (hF : Facts (imT V g) dm dd x t)
    (hL : Live x t) (hcx : t.regs.rdx.toBitVec.toNat < satLbr) (hY : SlotIn x Y)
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
    (hL : Live x t) (hcx : t.regs.rdx.toBitVec.toNat < satLbr) (hY : SlotIn x Y)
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
    have h1 := Inst1M.ult_eq (by assumption : s.regs.rdx.toBitVec.ult 65535#64 = true)
    have hcx : t.regs.rdx.toBitVec.toNat < satLbr := by
      rw [← hdx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; unfold satLbr; omega
    have hgeo := htok.geom
    have hgend := geom_end1 hgeo
    obtain ⟨hJ, hY32, hYlen⟩ := TagByte.idx1 hgeo htacc.2.2.2.2.2 (((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
      ((s.regs.rdx.toBitVec * 8#64 + 1#64) <<< 32 ||| s.regs.rdi.toBitVec) * 1821285621#64) * 1821285621#64 *
      18446744072069020081#64) >>> 37)
    generalize hJe : ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) +
      ((s.regs.rdx.toBitVec * 8#64 + 1#64) <<< 32 ||| s.regs.rdi.toBitVec) * 1821285621#64) * 1821285621#64 *
      18446744072069020081#64) >>> 37 &&& (x.vi.snd.mask >>> 5) = J at hJ hY32 hYlen ⊢
    clear hJe
    have heb : s.regs.r14.toBitVec + J + 278921216#64 = s.regs.r14.toBitVec + 278921216#64 + BitVec.ofNat 64 J.toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm J, ← BitVec.add_assoc]
    have hwT : WrOK (s.regs.r14.toBitVec + J + 278921216#64) 1 := by
      rw [heb]
      have := htacc.2.2.2.1
      rw [← h14] at this
      exact this.sub _ 1 (by omega)
    have hrT := RdOK.of_wr hwT
    have hY8 : (J <<< 5 + 8#64).toNat = (J <<< 5).toNat + 8 := toNat_add_c (by omega)
    have hY16 : (J <<< 5 + 16#64).toNat = (J <<< 5).toNat + 16 := toNat_add_c (by omega)
    have hY24 : (J <<< 5 + 24#64).toNat = (J <<< 5).toNat + 24 := toNat_add_c (by omega)
    have hw0 : WrOK (x.vi.snd.base + J <<< 5) 8 := slot_wr0 htacc' (by omega)
    have hw8 : WrOK (x.vi.snd.base + J <<< 5 + 8#64) 8 := slot_wr htacc' 8 (by omega)
    have hw16 : WrOK (x.vi.snd.base + J <<< 5 + 16#64) 8 := slot_wr htacc' 16 (by omega)
    have hw24 : WrOK (x.vi.snd.base + J <<< 5 + 24#64) 8 := slot_wr htacc' 24 (by omega)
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
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    ·
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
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
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 0 = (J <<< 5).toNat / 8 by omega, hh0, hk0, key0_toNat hd' hrdi]
      have s1 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 1 = t.regs.rsi.toBitVec.toNat := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 1 = (J <<< 5 + 8#64).toNat / 8 by omega, hh1, hk1]
      have s2 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 2 = 0 := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 2 = (J <<< 5 + 16#64).toNat / 8 by omega, hh2]
        rfl
      have s3 : slotW x.vi.snd.ws ((J <<< 5).toNat / 32) 3 = (x.vi.snd.ws.getD ((J <<< 5 + 24#64).toNat / 8) 0#64).toNat := by
        rw [slotW_eq, show 4 * ((J <<< 5).toNat / 32) + 3 = (J <<< 5 + 24#64).toNat / 8 by omega]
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
      refine to_obs_step ⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩ hF hL hcx ⟨hY32, hYlen⟩ (fun m hm => ?_) _ _ _ _ _ _ _ _ rfl
        hk0 hk1
      have hm := TagByte.sat_back hm hJ (by decide) heb (by xent)
      simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm

set_option maxHeartbeats 4000000 in
/-- The region `obs`: the key written into the slot, the slot into `S + 3584`, the generation bumped (`walk_wrap` at
the carry), to `run`. -/
theorem r_obs {V : Tables2} {g : TblImg} {dm dd : Nat} (cal : CalleesM V dm) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) (Y : BitVec 64) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) (.obs Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, hL, hcx, ⟨hY32, hYlen⟩, hr9, hr10, hr11⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgend := geom_end1 htok.geom
  have hY8 : (Y + 8#64).toNat = Y.toNat + 8 := toNat_add_c (by omega)
  have hY16 : (Y + 16#64).toNat = Y.toNat + 16 := toNat_add_c (by omega)
  have hi1 : (Y.toNat + 8) / 8 = Y.toNat / 8 + 1 := by omega
  have hi2 : (Y.toNat + 16) / 8 = Y.toNat / 8 + 2 := by omega
  have hw0 : WrOK (x.vi.snd.base + Y) 8 := slot_wr0 htacc' (by omega)
  have hw8 : WrOK (x.vi.snd.base + Y + 8#64) 8 := slot_wr htacc' 8 (by omega)
  have hw16 : WrOK (x.vi.snd.base + Y + 16#64) 8 := slot_wr htacc' 16 (by omega)
  refine wpS_regs3 hr9 hr10 hr11 ?_
  rw [Inst1M.grant3 _ (by omega) hdd]
  simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  ·
    have hnc : x.gen.toNat + 1 < 2 ^ 32 := by
      have h4 : decide (4294967296 ≤ 1 + x.gen.toNat) = false := by assumption
      simp only [decide_eq_false_iff_not] at h4; omega
    have hb := memo_bump hsl hnc
    xcut (.run (x.gen + 1#32) x.ws Y)
    · exact ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, hL, hcx, ⟨hY32, hYlen⟩, hlen,
        fun P => hb.1 P 0 (by decide), hb.2.1⟩
    · simp only [hY8, hY16, hi1, hi2] at hm
      simp only [RunMem, tblRun, tblPut, keyed, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2,
        HotCells]
      xsep hm
  ·
    have hwr := memo_wrap hlen
    xcallHe cal.wrap with (⟨x.ws, x.wbase, x.gen + 1#32⟩ : Wrap.WrapArgs) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 448#64) ↦₆₄ x.top0) ∗ ((s.regs.r14.toBitVec + 456#64) ↦₆₄ x.k0) ∗
        ((s.regs.r14.toBitVec + 464#64) ↦₃₂ x.one0) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi.1 ∗
        tbl1Cells s.regs.r14.toBitVec (tblPut x.vi.2 (x.vi.2.base + Y)
          (((x.vi.2.ws.set (Y.toNat / 8) (key0 t)).set ((Y + 8#64).toNat / 8) t.regs.rsi.toBitVec).set
            ((Y + 16#64).toNat / 8) 0#64)) ∗
        (tbl2Cells s.regs.r14.toBitVec x.vi.2 ∗ tbl3Cells s.regs.r14.toBitVec x.vi.2 ∗ tagCells s.regs.r14.toBitVec x.vi.2) ∗
        ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 3840#64) ↦₆₄ x.c0) ∗ R
    case hd => omega
    case hmem =>
      simp only [Wrap.wrapC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero,
        emp_sepConj, StoreCells2, HotCellsApp2, HotCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut]
      rw [Inst1M.sub8_8']
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; bv_omega
    case hdf => exact hdf
    case hargs => exact ⟨hlen, hwb⟩
    case hacc => exact ⟨hwacc, hwS.sub 532 4 (by omega), RdOK.of_wr (hwS.sub 928 8 (by omega))⟩
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact Inst1M.stk_call hstk (by omega) hdd (Nat.zero_le _)
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s' hres
      obtain ⟨-, hdi', hsi', hdx', -, -, -⟩ := hres
      simp only [Wrap.wrapC, memRegion_zero, emp_sepConj]
      xrun hk
      xcut (.run 1#32 (clearStamps x.ws) Y)
      · exact ⟨⟨hsp, hdi'.trans hdi, hsi'.trans hsi, hdx'.trans hdx, hsaved, rfl, hkept⟩, hF, hL, hcx,
          ⟨hY32, hYlen⟩, (length_clearStamps _).trans hlen, fun P => hwr.1 P 0 (by decide), hwr.2.1⟩
      · simp only [StoreCells2, HotCellsApp2, HotCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut] at hm
        simp only [hY8, hY16, hi1, hi2] at hm
        simp only [RunMem, tblRun, tblPut, keyed, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, Inst1M.Cells, StoreCells2, HotCellsApp2,
          HotCells]
        xsep hm

/-- The walk call's ghost (at the cut state `s`): one value `v` (the low half of `rsi`), its value `Ev`,
`S_IR_TOP = S + 468`, `k = 1`, the generation and area of the cut, `mi = true`; the other tables' image of the call. -/
def gArgs {V : Tables2} {g : TblImg} (x : Args (imT V g)) (s : MachineData) (Ev : Expr) (gen : BitVec 32)
    (ws : List (BitVec 64)) : GoArgs V :=
  ⟨x.st, x.img, x.vi.1, #[Ev], [s.regs.rsi.toBitVec.setWidth 32], s.regs.r14.toBitVec + 468#64, 1, x.E, ws,
    x.wbase, gen, x.lim, true⟩

theorem gArgs_args {V : Tables2} {g : TblImg} (x : Args (imT V g)) (s : MachineData) (Ev : Expr) (gen : BitVec 32)
    (ws : List (BitVec 64)) (h : s.regs.rsi.toBitVec.toNat < 2 ^ 32) :
    (gArgs x s Ev gen ws).args = #[s.regs.rsi.toBitVec.toNat] := by
  show ([s.regs.rsi.toBitVec.setWidth 32].map (fun v => v.toNat)).toArray = _
  rw [List.map_cons, List.map_nil, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

set_option maxHeartbeats 4000000 in
theorem r_run {V : Tables2} {g : TblImg} {dm dd : Nat}
    (hgo : (goMC V dm true (dd - 32)).Meets (dd - 32) (Kraken.Labels.label! "inst_rev_go_m")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k) (x : Args (imT V g)) (R : SepProp)
    (ra : Int64) (t : MachineData) (gn : BitVec 32) (ws : List (BitVec 64)) (Y : BitVec 64) :
    (cuts V g dm dd x R ra t).Region ((inst1C (imT V g) dm dd).Outcome dd x R ra t) (.run gn ws Y) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hsaved, hdf, hkept⟩, hF, hL, hcx, ⟨hY32, hYlen⟩, hwl, hmi, hsg⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hrsi, hvd, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hS, hlimr⟩,
    ⟨hacc, hvacc, hwacc⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hvok1, htok, hsame⟩ := id hvok
  obtain ⟨hvacc1, htacc⟩ := id hvacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have hvacc' : V.acc s.regs.r14.toBitVec x.vi.1 := by rw [h14]; exact hvacc1
  obtain ⟨Ev, hEv⟩ := Option.isSome_iff_exists.mp hvd
  have hrsi' : s.regs.rsi.toBitVec.toNat < 2 ^ 32 := by rw [hsi]; exact hrsi
  have hEv' : x.st.decodeE s.regs.rsi.toBitVec.toNat = some Ev := by rw [hsi]; exact hEv
  have hS' : s.regs.r14.toBitVec.toNat + 468 < 2 ^ 64 := by rw [h14]; exact hS
  have hr' : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; bv_omega
  obtain ⟨hr8, hw8⟩ := Inst1M.stack_top hstk (n := 8) (by omega)
  rw [← hsp] at hr8 hw8
  obtain ⟨hr16, hw16⟩ := Inst1M.stack_top hstk (n := 16) (by omega)
  rw [← hsp] at hr16 hw16
  have htacc' : WrOK x.vi.snd.base (8 * x.vi.snd.ws.length) := htacc.1
  have hgend := geom_end1 htok.geom
  have hY24 : (Y + 24#64).toNat = Y.toNat + 24 := toNat_add_c (by omega)
  have hi3 : (Y.toNat + 24) / 8 = Y.toNat / 8 + 3 := by omega
  have hw24 : WrOK (x.vi.snd.base + Y + 24#64) 8 := slot_wr htacc' 24 (by omega)
  have hkl : (keyed x.vi.snd.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).length = x.vi.snd.ws.length := by
    simp only [keyed, List.length_set]
  simp only [RunMem, Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells]
  xrun hk
  xcallHe hgo with (⟨gArgs x s Ev gn ws, kd48 1 s.regs.rdx.toBitVec.toNat, ConLecheX86.F2.Prove.Walk.Rest.none⟩ : GoMArgs V) (frame := Fp)
  case Fp =>
    exact (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        (memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ (tblCells s.regs.r14.toBitVec (tblRun x t Y) ∗ R))))
  case hd => omega
  case hmem =>
    simp only [goMC, gArgs, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells, callEntry,
      MachineData.noMem, Reg64s.get64, Reg64s.set64, List.length_singleton, Inst1M.a468,
      ConLecheX86.Prove.Store.pointsToWords32_cons, ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp]
    rw [Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by omega) (by omega), Inst1M.sub16_8,
      Inst1M.sub24_8, show dd - 16 - 16 = dd - 32 by omega, Inst1M.sub24_8']
    simp only [kd48, Inst1M.k48_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
    rw [hsp]; bv_omega
  case hdf => exact hdf
  case hargs =>
    simp only [goMC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok1, Inst1M.argsDec1 hrsi' hEv', Nat.le_refl _, fun _ => KOK.of_small (Nat.succ_pos 0) (by decide), fun _ => trivial,
      Inst1M.top468 hS', by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hdx]; exact hcx,
      by rw [hdi, hdx]; exact hL, hwl, hwb, fun _ => trivial, fun _ => hmi _, hsg, hlim48, ?_, fun _ => trivial,
      ConLecheX86.F2.Prove.Walk.RestOK.none _ _ _ _⟩
    intro hl
    rw [hr'] at hl ⊢
    have := hlimr (by omega)
    omega
  case hacc =>
    simp only [goMC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, List.length_singleton,
      Inst1M.a468]
    exact ⟨hacc', hvacc', hwacc, RdOK.of_wr (hwS.sub 464 4 (by omega))⟩
  case hstk =>
    show StackAt (dd - 32) (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [hsp]; exact Inst1M.stk_call32 hstk hdd32 hdd (Nat.le_refl _)
  case hend =>
    intro ra' a' s' hends hm'
    obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
    exact Runs.done (Or.inl (Inst1M.i1_exh (h14'.trans h14) (h15'.trans h15) hdf' (Inst1M.Kept.trans' hkept hk')
      (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb (Inst1M.any_absorb hm')))))))
  case hret =>
    intro s' _
    simp only [goMC]
    refine Inst1M.wpS_openE fun st' => Inst1M.wpS_openE fun img' => Inst1M.wpS_openE fun vi' =>
      Inst1M.wpS_openE fun gen' => Inst1M.wpS_openE fun ws' => Inst1M.wpS_openE fun c' =>
        Inst1M.wpS_pure fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc'', hgr, hlen', -, hsl', -⟩ := hφ
    have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
    simp only [tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblRun, tblPut]
    xrun hk
    xend
    rw [gArgs_args x s Ev gn ws hrsi'] at hrun
    simp only [gArgs, callEntry, Reg64s.get64, Reg64s.set64, afterCall, List.length_singleton] at hrun hvacc'' hgr
    rw [hdi, hdx, hsi] at hrun
    have hq := ConLecheX86.F2.Prove.Walk.Range.range_go (args := #[t.regs.rsi.toBitVec.toNat]) (n := 1) rfl
      (by decide) hL hcx hrun
    have hd' : t.regs.rdx.toBitVec.toNat < 65535 := by unfold satLbr at hcx; exact hcx
    obtain ⟨htok', hsame', htacc''⟩ := miss_post (s := x.vi.snd.base + Y) hY32 hYlen htok hsame htacc hok.wf
      hok'.wf hrdi hrsi hcx hdec hEv hq (key0_toNat hd' hrdi) rfl
    refine Inst1M.i1_ret st' img' ((vi', tblPut x.vi.2 (x.vi.2.base + Y)
        ((keyed x.vi.2.ws Y.toNat (key0 t) t.regs.rsi.toBitVec).set (Y.toNat / 8 + 3) _)) : V.Img × TblImg)
      (s.regs.r14.toBitVec + 468#64) 1#64 (BitVec.setWidth 32 s.regs.rsi.toBitVec) gen' ws' c' hdd ?_ rfl hsaved
      hkept ⟨Inst1M.inst1_go hok.wf (by rw [hdec]; rfl) hvd hL hcx hrun, hok', ⟨hvok', htok', hsame'⟩,
        ⟨by rw [← h14]; exact hvacc'', htacc''⟩, hgr, hlen', hsl'⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    ·
      rw [← hsp, Inst1M.grant3 _ (by omega) hdd, Inst1M.sub8_8,
        Inst1M.grant3 (s.regs.rsp.toBitVec - 16#64) (dd := dd - 16) (by omega) (by omega), Inst1M.sub16_8,
        Inst1M.sub24_8, show dd - 16 - 16 = dd - 32 by omega, ← h14, ← h15, cells_pair]
      simp only [Inst1M.Cells, StoreCells2, HotCellsApp2, HotCells, tblCells, tbl1Cells, tbl2Cells, tbl3Cells, tagCells, tblPut]
      simp only [gArgs, WalkCellsM, WalkCells, StateCells, StoreCells2, HotCellsApp2, HotCells,
        List.length_singleton, Inst1M.a468, ConLecheX86.Prove.Store.pointsToWords32_cons,
        ConLecheX86.Prove.Store.pointsToWords32_nil, sepConj_emp, hY24, hi3] at hm
      xsep hm

/-! ## The contract is met -/

theorem inst1MF3_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.Kept.Inst1CodeF3.code_inst1_m k)
    {V : Tables2} {g : TblImg} {dm : Nat} (cal : CalleesM V dm)
    (hgo : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m") ∧
      (goMC V dm false dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_p"))
    (dd : Nat) : (inst1C (imT V g) dm dd).Meets dd (Kraken.Labels.label! "inst1_m") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by omega) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    exact (cuts V g dm dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .go => r_go hk x R ra t
      | .obs Y => r_obs cal hk x R ra t Y
      | .run gn ws Y => r_run (hgo (dd - 32)).1 hk x R ra t gn ws Y) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.Kept.Inst1MF3
