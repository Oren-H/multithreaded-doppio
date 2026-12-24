import ConLecheX86.F2.Prove.F5.InstLiftGoC
import ConLecheX86.F2.Prove.F5.InstLiftGoBack
import ConLecheX86.F2.Prove.Walk.DoorBack
import ConLecheX86.F2.Prove.Walk.DoorAgain
import ConLecheX86.F2.Prove.Walk.CallHeW
import ConLecheX86.F2.Prove.Walk.JmpTail
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.F2.Prove.Walk.WkFullAsk
import ConLecheX86.F2.Prove.F5.InstLiftCode
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Walk.BwClear
import ConLecheX86.Hand.Memo.RangeNum
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import ConLecheX86.F2.Prove.F5.InstLiftC
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallQuot
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Walk
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumGeom oWn wnWords numW numCells_ents setEnts setEnts_ok)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Memo Says bwClearC raise_lt raise_ge)
open ConLecheX86.F2.Prove.Walk.Whole (setMark setMark_ok numCells_two)
open ConLecheX86.Prove.F5c.ILPTop (wpS_open1 wpS_pure1)

namespace ConLecheX86.F2.Prove.F5.InstLift
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5 ConLecheX86.Prove.F5.InstLift

/-! ## The model's top level -/

/-- The cells decode: the values decode (`VsOK`). -/
theorem vsOK_of_cells {st : Store} {cs : List (BitVec 32)} (h : ∀ c ∈ cs, (st.decodeE c.toNat).isSome) :
    VsOK st (valsOf cs) := by
  intro i hi
  simp only [valsOf, List.getElem_toArray, List.getElem_map]
  exact h _ (List.mem_reverse.mp (List.getElem_mem _))

theorem il_cut {st : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs) {e : Handle} {d : Nat}
    (hc : lbrCut st e d = true) : instLiftWF2 memoAlways st e vs d = some (e, st) := by
  rw [instLiftW_eq_ilw memoAlways hwf hvs, if_pos hc]

theorem il_go {st st' : Store} (hwf : st.WF) {vs : Array Handle} (hvs : VsOK st vs) {e r : Handle} {d : Nat}
    (hc : lbrCut st e d = false) (hd : d < satLbr) (h : ilw vs e d st = some (r, st')) :
    instLiftWF2 memoAlways st e vs d = some (r, st') := by
  rw [instLiftW_eq_ilw memoAlways hwf hvs, if_neg (by simp [hc]), if_pos hd, h]

/-! ## Helpers -/

theorem il_any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem il_any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact il_any_frame hm

/-- The cutoff at the cursor `d` (any `d`), read from the header's range field. -/
theorem il_lbrCut_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {c : Handle}
    (hd : (st.decodeE c).isSome) (d : Nat) :
    lbrCut st c d = (decide ((img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 < satLbr) &&
      decide ((img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 ≤ d)) := by
  obtain ⟨v, hv⟩ := view_of_isSome hd
  have h := ConLecheX86.F2.Prove.Walk.LiftGo.range_half hok hv
  have e : ConLecheX86.Prove.Store.fld (ConLecheX86.Prove.Store.hdrAt img.us c) 16 16 =
      (img.us.getD c 0).toNat / 2 ^ 16 % 2 ^ 16 := by
    simp only [ConLecheX86.Prove.Store.fld, ConLecheX86.Prove.Store.hdrAt, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (img.us.getD c 0).isLt (by decide))]
  rw [lbrCut, ← h, e]

theorem il_fld_r8 (w : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (w >>> 16)))).toNat = w.toNat / 2 ^ 16 % 2 ^ 16 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; lia

theorem il_zext_rdi {r : BitVec 64} (h : r.toNat < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; lia

theorem il_cut_false {a d : Nat} (h : ¬ a < 65535 ∨ d < a) : (decide (a < satLbr) && decide (a ≤ d)) = false := by
  unfold satLbr; rcases h with h | h <;> simp <;> lia

theorem il_cut_true {a d : Nat} (h1 : a < 65535) (h2 : a ≤ d) : (decide (a < satLbr) && decide (a ≤ d)) = true := by
  unfold satLbr; simp; lia

theorem il_ult_eq {a b : BitVec 64} {v : Bool} (h : a.ult b = v) : decide (a.toNat < b.toNat) = v := h

theorem il_grant3 (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hdd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗
        memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  rw [region_top_split (n := 8) (by lia) hdd]
  rw [region_top_split (r := r - BitVec.ofNat 64 8) (d := dd - 8) (n := 8) (by lia) (by lia)]
  rw [show dd - 8 - 8 = dd - 16 by lia]

theorem il_sub8_8 (r : BitVec 64) : r - 8#64 - 8#64 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem il_sub8_8' (r : BitVec 64) : r - 8#64 - 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem il_rdx_eq {r : BitVec 64} {n : Nat} (h : r.toNat = n) : r = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; lia)]

/-- The two halves of a cell joined from two words: the lower one. -/
theorem il_app_lo (a b : BitVec 32) : (a ++ b).extractLsb' 0 32 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_zero]
  have hb := b.isLt
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb a.toNat]
  lia

/-- The two halves of a cell joined from two words: the upper one. -/
theorem il_app_hi (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_eq_div_pow]
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb a.toNat]
  lia

/-- The entry's grant `dd + 16` below `r`: the pad word, the callee's return cell, the callee's grant `dd`. -/
theorem il_grant (r : BitVec 64) {dd : Nat} (hdd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 8#64 - 8#64) 8 ∗
        memRegion (r - 8#64 - 8#64 - BitVec.ofNat 64 dd) dd) := by
  have h := il_grant3 r (dd := dd + 16) (by lia) hdd
  rw [show dd + 16 - 16 = dd by lia] at h
  exact h

/-- The callee's stack at a call 16 bytes below the entry (`subq $8, %rsp; callq`). -/
theorem il_call16 [XHost] {d : Nat} {r : BitVec 64} (h : StackAt (d + 16) r) (hd : d + 16 < 2 ^ 64) :
    StackAt d (r - 16#64) := by
  have e : r - 16#64 - BitVec.ofNat 64 d = r - BitVec.ofNat 64 (d + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

/-- The callee's stack at a call from `t.rsp - 8`. -/
theorem il_stk_call [XHost] {dd d : Nat} {t : MachineData} (h : StackOK (dd + 16) t) (hdd : dd + 16 < 2 ^ 64)
    (hd : d ≤ dd) : StackAt d (t.regs.rsp.toBitVec - 8#64 - 8) := by
  rw [il_sub8_8']
  have h' := il_call16 (d := dd) h hdd
  exact StackAt.mono h' hd (by lia)

/-! ## Outcomes -/

def TopCells {V : Tables2} (S a : BitVec 64) (x : Args V) (w1 w2 : BitVec 64) (gen : BitVec 32)
    (ws : List (BitVec 64)) (c : NumSt) : SepProp :=
  LiftCells S x.lim gen x.wbase ws ∗ NumCells S c ∗ (X86WP.Heap.pointsToWords32 a x.cs) ∗ ((S + 472#64) ↦₆₄ w1) ∗
    ((S + 480#64) ↦₆₄ w2) ∗ memRegion (S + 3920#64) 8

variable [XHost]

theorem il_exh {V : Tables2} {m dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64}
    (h : GiveUpAt t a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (instLiftC V m dd).Outcome (dd + 16) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨h, hm⟩

theorem il_ret {V : Tables2} {m dd : Nat} {x : Args V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (st' : Store) (img' : StoreImg2) (vi' : V.Img) (gen' : BitVec 32) (ws' : List (BitVec 64)) (n1 n2 : BitVec 64) (c' : NumSt)
    (hd : dd + 16 < 2 ^ 64)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : instLiftWF2 memoAlways x.st t.regs.rdi.toBitVec.toNat (valsOf x.cs) t.regs.rcx.toBitVec.toNat =
        some (st.regs.rax.toBitVec.toNat, st') ∧
      StoreImgOK2 st' img' ∧ V.ok st' img' vi' ∧ V.acc t.regs.r14.toBitVec vi' ∧ Grow2 x.img img' ∧
      ws'.length = aWords ∧ StampsLe gen' ws' ∧ NumOK c' ∧
      ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen x.ws gen' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ V.cells t.regs.r14.toBitVec vi' ∗
        TopCells t.regs.r14.toBitVec (rangeAt t) x n1 n2 gen' ws' c') ∗ R)) :
    (instLiftC V m dd).Outcome (dd + 16) x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi'
    (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right n1
      (Entails.sepExists_right n2 (Entails.sepExists_right c' (SepProp.pure_intro hres))))))))

/-! ## The cut table -/

inductive Cut (V : Tables2) | entry | go | begun (c : NumSt) | full (ls : Go.LS V) (e : BitVec 32)

/-- The entry's facts, at every cut. -/
def Facts (V : Tables2) (m dd : Nat) (x : Args V) (t : MachineData) : Prop :=
  t.df = false ∧ (instLiftC V m dd).args x t ∧ (instLiftC V m dd).acc x t ∧ StackOK (dd + 16) t ∧
    RdOK t.regs.rsp.toBitVec 8 ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ dd + 16 < 2 ^ 64

/-- Past the entry: `e` not cut at `d`. -/
def Live {V : Tables2} (x : Args V) (t : MachineData) : Prop :=
  lbrCut x.st t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat = false

/-- The registers at `go` and `begun`: as at the entry. -/
def AtEntry (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdx = t.regs.rdx ∧
    s.regs.rcx = t.regs.rcx ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s

def Begun {V : Tables2} (x : Args V) (c : NumSt) : Prop :=
  Memo (Says (2 ^ 32) 65535 c.num (ILiftP (valsOf x.cs) x.st)) c.num c ∧ c.wk.mark = x.c.wk.mark

structure LeftOK {V : Tables2} (x : Args V) (t : MachineData) (ls : Go.LS V) : Prop where
  img : StoreImgOK2 ls.st ls.img
  vok : V.ok ls.st ls.img ls.vi
  vacc : V.acc t.regs.r14.toBitVec ls.vi
  grow : Grow2 x.img ls.img
  ext : Ext x.st ls.st
  len : ls.ws.length = aWords
  stamps : StampsLe ls.gen.walk ls.ws
  live : ∀ k, k < 16 → k ≠ liftKind → k ≠ ilKind → LiveFrom k x.gen x.ws ls.gen.walk ls.ws
  num : NumOK ls.gen.nst
  run : ilw (valsOf x.cs) t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat ls.st = ilw (valsOf x.cs) t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat x.st

def LeftCells {V : Tables2} (x : Args V) (t : MachineData) (ls : Go.LS V) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ ILCells t.regs.r14.toBitVec x.lim ls.gen x.wbase ls.ws ∗
    ((t.regs.r14.toBitVec + 472#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((t.regs.r14.toBitVec + 480#64) ↦₃₂ BitVec.ofNat 32 x.cs.length) ∗ X86WP.Heap.pointsToWords32 (rangeAt t) x.cs

def LeftAt {V : Tables2} (x : Args V) (t : MachineData) : SepProp := ∃∗ ls : Go.LS V, ⌜LeftOK x t ls⌝ ∗ LeftCells x t ls

def Frame9 (ra : Int64) (t : MachineData) (r : BitVec 64) (e : BitVec 32) : SepProp :=
  (r ↦₆₄ ra.toBitVec) ∗ ((r - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((r - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r - 24#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((r - 32#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    ((r - 40#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r - 48#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((r - 56#64) ↦₆₄ t.regs.rdx.toBitVec) ∗ ((r - 64#64) ↦₆₄ t.regs.rcx.toBitVec) ∗
    ((r - 72#64) ↦₆₄ BitVec.setWidth 64 e)

def FullMem {V : Tables2} (dd : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : Go.LS V) (e : BitVec 32) : SepProp :=
  Frame9 ra t t.regs.rsp.toBitVec e ∗ memRegion (t.regs.rsp.toBitVec - 72#64 - BitVec.ofNat 64 (dd - 56)) (dd - 56) ∗
    (LeftCells x t ls ∗ ((t.regs.r14.toBitVec + 484#64) ↦₃₂ x.o2.extractLsb' 32 32) ∗ ((t.regs.r14.toBitVec + 3920#64) ↦₆₄ 0#64) ∗ R)

omit [XHost] in
theorem il_grant9 (r : BitVec 64) {dd : Nat} (h : 64 ≤ dd) (hd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 (dd + 16)) (dd + 16) = (memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗ memRegion (r - 32#64) 8 ∗ memRegion (r - 40#64) 8 ∗
      memRegion (r - 48#64) 8 ∗ memRegion (r - 56#64) 8 ∗ memRegion (r - 64#64) 8 ∗ memRegion (r - 72#64) 8) ∗ memRegion (r - 72#64 - BitVec.ofNat 64 (dd - 56)) (dd - 56) := by
  have top : ∀ (q : BitVec 64) (n : Nat), 8 ≤ n → n < 2 ^ 64 → memRegion (q - BitVec.ofNat 64 n) n = memRegion (q - 8#64) 8 ∗ memRegion (q - 8#64 - BitVec.ofNat 64 (n - 8)) (n - 8) := fun q n h1 h2 => by
    rw [memRegion_split_top (n := 8) h1 h2]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    lia
  have e : ∀ a b c : Nat, a + b = c → r - BitVec.ofNat 64 a - BitVec.ofNat 64 b = r - BitVec.ofNat 64 c := fun a b c hc => by rw [BitVec.sub_sub, BitVec.ofNat_add_ofNat, hc]
  have n1 : dd + 16 - 8 = dd + 8 := by lia
  have n2 : dd + 8 - 8 = dd := by lia
  have n3 : dd - 8 - 8 = dd - 16 := by lia
  have n4 : dd - 16 - 8 = dd - 24 := by lia
  have n5 : dd - 24 - 8 = dd - 32 := by lia
  have n6 : dd - 32 - 8 = dd - 40 := by lia
  have n7 : dd - 40 - 8 = dd - 48 := by lia
  have n8 : dd - 48 - 8 = dd - 56 := by lia
  rw [top r (dd + 16) (by lia) hd, n1, top _ (dd + 8) (by lia) (by lia), n2, top _ dd (by lia) (by lia), top _ (dd - 8) (by lia) (by lia), n3, top _ (dd - 16) (by lia) (by lia), n4,
    top _ (dd - 24) (by lia) (by lia), n5, top _ (dd - 32) (by lia) (by lia), n6, top _ (dd - 40) (by lia) (by lia), n7, top _ (dd - 48) (by lia) (by lia), n8]
  simp only [e 8 8 16 rfl, e 16 8 24 rfl, e 24 8 32 rfl, e 32 8 40 rfl, e 40 8 48 rfl, e 48 8 56 rfl, e 56 8 64 rfl, e 64 8 72 rfl]
  simp only [sepConj_assoc]

def cuts (V : Tables2) (m dd : Nat) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut V) where
  lab
    | .entry => "inst_lift__door"
    | .go => "inst_lift__go"
    | .begun _ => "inst_lift__begun"
    | .full _ _ => "inst_lift__full"
  pre
    | .entry => fun s => s = t ∧ Facts V m dd x t
    | .go => fun s => AtEntry t s ∧ Facts V m dd x t ∧ Live x t
    | .begun c => fun s => AtEntry t s ∧ Facts V m dd x t ∧ Live x t ∧ t.regs.rcx.toBitVec.toNat < satLbr ∧ Begun x c
    | .full ls _ => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 72#64 ∧ s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Facts V m dd x t ∧ Live x t ∧
        t.regs.rcx.toBitVec.toNat < satLbr ∧ LeftOK x t ls
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗ ((instLiftC V m dd).pre x t.noMem ∗ R))
    | .go => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          TopCells s.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 x.gen x.ws x.c) ∗ R))
    | .begun c => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
        ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗
          TopCells s.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 x.gen x.ws c) ∗ R))
    | .full ls e => fun _ => SepProp.Satisfies (FullMem dd x R ra t ls e)
  meas
    | .entry => fun _ => 3
    | .go => fun _ => 2
    | .begun _ => fun _ => 1
    | .full _ _ => fun _ => 0

theorem instLiftC_pre (V : Tables2) (m dd : Nat) (x : Args V) (t : MachineData) :
    (instLiftC V m dd).pre x t.noMem = (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗
      V.cells t.regs.r14.toBitVec x.vi ∗ TopCells t.regs.r14.toBitVec (rangeAt t) x x.o1 x.o2 x.gen x.ws x.c) :=
  rfl

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {m dd : Nat} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k)
    (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  obtain ⟨hdf, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp16, hlimr, hnok, h80⟩,
    ⟨hacc, hvacc, ⟨hwacc, hna⟩, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  rw [instLiftC_pre]
  simp only [TopCells, LiftCells, StoreCells2, HotCells]
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  obtain ⟨-, hdiw, -⟩ := MkApp.kid_facts2 hok hdec
  have hfld := il_lbrCut_fld hok hdec s.regs.rcx.toBitVec.toNat
  rw [← il_fld_r8] at hfld
  have hrax := il_zext_rdi hrdi
  have hvs := vsOK_of_cells hcs
  xrun hk
  ·
    have h1 := il_ult_eq (by assumption :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = false)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false := by
      rw [hfld]; apply il_cut_false; left
      simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod] at h1; lia
    xcut .go
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm
  ·
    have h2 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = true)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false := by
      rw [hfld]; apply il_cut_false; right
      simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reduceMod] at h2; lia
    xcut .go
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩⟩, hF, hcut⟩
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm
  ·
    have h1 := il_ult_eq (by assumption :
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))).ult 65535#64 = true)
    have h2 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult
      (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16
        (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32 >>> 16)))) = false)
    have hcut : lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = true := by
      rw [hfld]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod] at h1 h2
      exact il_cut_true h1 (Nat.le_of_not_lt h2)
    xend
    refine il_ret x.st x.img x.vi x.gen x.ws x.o1 x.o2 x.c hdd rfl hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨?_, hok, hvok, hvacc, Grow2.refl _, hwl, hsl, hnok, fun k _ _ _ => LiveFrom.refl k _ _⟩ ?_
    · rw [il_cut hok.wf hvs hcut]; exact congrArg (fun v => some (v, x.st)) hrax.symm
    · simp only [TopCells, LiftCells, StoreCells2, HotCells]
      xsep hm

theorem il_grant64 (r : BitVec 64) {dd : Nat} (h : 64 ≤ dd) (hdd : dd + 16 < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - BitVec.ofNat 64 64) 64 ∗ memRegion (r - BitVec.ofNat 64 dd) (dd - 64) := by
  rw [region_top_split (r := r) (d := dd) (n := 64) h (by lia)]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 4000000 in
theorem r_go {V : Tables2} {m dd : Nat} (hclear : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) .go := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp16, hlimr, hnok, h80⟩,
    ⟨hacc, hvacc, ⟨hwacc, hna⟩, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have h64 : 64 ≤ dd := by lia
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  obtain ⟨Z, hZ⟩ : ∃ Z : SepProp, ∀ n, NumCells s.regs.r14.toBitVec { x.c with num := n } = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW n) ∗ Z :=
    ⟨((s.regs.r14.toBitVec + 3644#64) ↦₃₂ numW x.c.old) ∗ ((s.regs.r14.toBitVec + 3648#64) ↦₆₄ ConLecheX86.Hand.Kept.wnStep) ∗
      ((s.regs.r14.toBitVec + oWn) ↦₆₄* x.c.wn) ∗ ConLecheX86.Hand.Kept.WkTab.WkCells s.regs.r14.toBitVec x.c.wk, fun _ => rfl⟩
  have hZ0 : NumCells s.regs.r14.toBitVec x.c = ((s.regs.r14.toBitVec + 3640#64) ↦₃₂ numW x.c.num) ∗ Z := hZ x.c.num
  rw [il_grant _ hdd, il_grant64 _ h64 hdd]
  simp only [TopCells, LiftCells, hZ0]
  xrun hk
  ·
    xend
    exact il_exh ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ (il_any_absorb (il_any_absorb (il_any_frame hm)))
  ·
    have h1 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = true)
    have hcx' : t.regs.rcx.toBitVec.toNat < satLbr := by
      rw [← hcx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; unfold satLbr; lia
    have hN := raise_lt hnok.num (by assumption)
    xcut (.begun { x.c with num := x.c.num + 1 })
    · exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL, hcx',
        Memo.start hnok hN (Says.oldP (Nat.le_add_left 1 _) hN (Nat.lt_succ_self _)), rfl⟩
    · rw [ConLecheX86.F2.Prove.Walk.Range.numW_succ hN] at hm
      rw [il_grant _ hdd, il_grant64 _ h64 hdd, il_sub8_8, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      simp only [TopCells, LiftCells, hZ]
      xsep hm
  ·
    have h1 := il_ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = true)
    have hcx' : t.regs.rcx.toBitVec.toNat < satLbr := by
      rw [← hcx]; simp only [decide_eq_true_eq, BitVec.toNat_ofNat] at h1; unfold satLbr; lia
    have hN := raise_ge hnok.num (by assumption)
    rw [ConLecheX86.F2.Prove.Walk.Range.numW_last hnok.num hN]
    xcallHe hclear with ({ x.c with num := 0 } : NumSt) (frame := Fw)
    case Fw =>
      exact ((s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim) ∗ ((s.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((s.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
        (x.wbase ↦₆₄* x.ws) ∗ X86WP.Heap.pointsToWords32 (rangeAt t) x.cs ∗ ((s.regs.r14.toBitVec + 472#64) ↦₆₄ x.o1) ∗
        ((s.regs.r14.toBitVec + 480#64) ↦₆₄ x.o2) ∗ memRegion (s.regs.r14.toBitVec + 3920#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion (s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 dd) (dd - 64) ∗
        StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ V.cells s.regs.r14.toBitVec x.vi ∗ R
    case hd => lia
    case hmem =>
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [il_sub8_8', hZ, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hdf => exact hdf
    case hargs => exact ⟨hnok.len, by show NumGeom s.regs.r14.toBitVec; rw [h14]; exact hna.2.1⟩
    case hacc => exact ⟨hwS, by show WrOK (s.regs.r14.toBitVec + oWn) (8 * wnWords); rw [h14]; exact hna.1⟩
    case hstk =>
      show StackAt 64 (s.regs.rsp.toBitVec - 8#64 - 8)
      rw [hsp]; exact il_stk_call hstk hdd h64
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      repeat replace hm' := il_any_absorb hm'
      exact Runs.done (Or.inl (il_exh ⟨GiveUp.exhausted, h14'.trans h14, h15'.trans h15, hdf', hkept⟩ hm'))
    case hret =>
      intro s' _
      simp only [bwClearC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ConLecheX86.F2.Prove.Walk.Range.wpS_pure fun hφ => ?_
      obtain ⟨-, hcx2, hdx2, hdi2, hsi2, -, -, htn⟩ := hφ
      rw [show ({ x.c with num := 0 } : NumSt).cleared = x.c.cleared from rfl,
        il_sub8_8', show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      xrun hk
      xcut (.begun x.c.cleared)
      · exact ⟨⟨hsp, hdi2.trans hdi, hsi2.trans hsi, hdx2.trans hdx, hcx2.trans hcx, hsaved, rfl, hkept⟩, hF, hL, hcx',
          Memo.cleared hnok.wk htn (Says.oldP (N := 1) (M := 0) (Nat.le_refl 1) (by decide) (by decide)), rfl⟩
      · rw [il_grant _ hdd, il_grant64 _ h64 hdd, il_sub8_8, show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 80#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        simp only [TopCells, LiftCells]
        xsep hm

def gArgs {V : Tables2} (x : Args V) (t : MachineData) (c : NumSt) : GoArgs V :=
  ⟨x.st, x.img, x.vi, x.ws, x.wbase, ⟨x.gen, c⟩, x.lim, x.cs, t.regs.rsi.toBitVec⟩

omit [XHost] in
/-- The range's address, from the two registers, in the walk's form. -/
theorem il_range_eq {t : MachineData} {n : Nat} (h : t.regs.rdx.toBitVec.toNat = n) :
    rangeAt t = t.regs.rsi.toBitVec - BitVec.ofNat 64 (4 * n) := by
  have e := il_rdx_eq h
  simp only [rangeAt, e]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have := t.regs.rdx.toBitVec.isLt
  rw [← h]; lia

omit [XHost] in
theorem il_ents (e : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 e) = e := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem il_word {dd : Nat} {t : MachineData} (h : StackOK (dd + 16) t) (hdd : dd + 16 < 2 ^ 64) {n : Nat} (hn : n ≤ dd + 16) :
    WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 n) 8 ∧ RdOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 n) 8 :=
  ⟨StackOK.wr h hdd hn (by lia), StackOK.rd h hdd hn (by lia)⟩

set_option maxHeartbeats 4000000 in
theorem r_begun {V : Tables2} {m dd : Nat} (hgo : Go.MetGo V m (dd - 64)) {kl : Nat} (hleaf : XInfixAt Walk.Whole.leafCode kl) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)
    (c : NumSt) :
    (cuts V m dd x R ra t).Region ((instLiftC V m dd).Outcome (dd + 16) x R ra t) (.begun c) := by
  xenter hk
  obtain ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, hL, hcx', hmi, hmk⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp16, hlimr, hnok, h80⟩,
    ⟨hacc, hvacc, hwacc, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id (hacc' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  have h64 : 64 ≤ dd := by lia
  have hra := il_range_eq hlen.symm
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [hsp]
  have e484 : s.regs.r14.toBitVec + 480#64 + 4#64 = s.regs.r14.toBitVec + 484#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwE : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS.sub 3908 4 (by decide)
  have h20x : WrOK (s.regs.r14.toBitVec + 3920#64) 8 := hwS.sub 3920 8 (by decide)
  have hR20 : RdOK (s.regs.r14.toBitVec + 3920#64) 8 := RdOK.of_wr h20x
  obtain ⟨ZE, hZE, hZE'⟩ := numCells_ents s.regs.r14.toBitVec c
  obtain ⟨hw8, hr8⟩ := il_word hstk hdd (n := 8) (by lia)
  obtain ⟨hw16, hr16⟩ := il_word hstk hdd (n := 16) (by lia)
  obtain ⟨hw24, hr24⟩ := il_word hstk hdd (n := 24) (by lia)
  obtain ⟨hw32, hr32⟩ := il_word hstk hdd (n := 32) (by lia)
  obtain ⟨hw40, hr40⟩ := il_word hstk hdd (n := 40) (by lia)
  obtain ⟨hw48, hr48⟩ := il_word hstk hdd (n := 48) (by lia)
  obtain ⟨hw56, hr56⟩ := il_word hstk hdd (n := 56) (by lia)
  obtain ⟨hw64, hr64⟩ := il_word hstk hdd (n := 64) (by lia)
  obtain ⟨hw72, hr72⟩ := il_word hstk hdd (n := 72) (by lia)
  rw [hrs] at hw8 hr8 hw16 hr16 hw24 hr24 hw32 hr32 hw40 hr40 hw48 hr48 hw56 hr56 hw64 hr64 hw72 hr72
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
  have hr80 : (s.regs.rsp.toBitVec - 72#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 80 := by
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hnz : s.regs.rsp.toBitVec - 80#64 ≠ 0#64 := by
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [← hrs, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    have h2 := t.regs.rsp.toBitVec.isLt
    lia
  rw [il_grant9 _ h64 hdd]
  simp only [TopCells, LiftCells, hZE, StoreCells2, HotCells, pointsTo64_halves (s.regs.r14.toBitVec + 480#64), e484]
  xrun hk
  ·
    xend
    exact il_exh ⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩ (il_any_absorb (il_any_absorb (il_any_frame hm)))
  have hk32 : x.cs.length < 2 ^ 32 := by
    have h0 : (s.regs.rdx.toBitVec >>> 32).toNat = 0 := by
      have h : s.regs.rdx.toBitVec >>> 32 = 0#64 := by assumption
      rw [h]; rfl
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdx, ← hlen] at h0
    lia
  have h480 : BitVec.setWidth 32 s.regs.rdx.toBitVec = BitVec.ofNat 32 x.cs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hdx, hlen]
  have e80 : s.regs.rsp.toBitVec - 72#64 - 8#64 = s.regs.rsp.toBitVec - 80#64 := by rw [BitVec.sub_sub]; rfl
  refine Walk.Whole.wpS_callDoor (D := dd - 56) (d := dd - 64) (W := LeftAt x t) (kl := kl) (by xtgt)
    (hgo.know fun _ u => u.regs.r14 = t.regs.r14 ∧ u.regs.r15 = t.regs.r15 ∧ u.regs.rdi = t.regs.rdi ∧ u.regs.rsi = t.regs.rcx) (x := gArgs x t (setEnts c 0#32))
    (F := Frame9 ra s s.regs.rsp.toBitVec c.wk.ents ∗ ((s.regs.r14.toBitVec + 484#64) ↦₃₂ x.o2.extractLsb' 32 32) ∗ R) (by lia) (by lia) hleaf ?hX ?hcell ?hmem ?hal ?hdf ?hargs ?hret ?hback ?hend ?hacc ?hstk
  case hX =>
    rintro R' ra' u st hu ⟨⟨h1, h2, h3, h4, -, ls, hls, hl, hm⟩, k14, k15, kdi, ksi⟩
    change u.regs.r14 = t.regs.r14 at k14
    change u.regs.r15 = t.regs.r15 at k15
    change u.regs.rdi = t.regs.rdi at kdi
    change u.regs.rsi = t.regs.rcx at ksi
    rw [k14] at hls
    change ilw _ u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat _ = ilw _ u.regs.rdi.toBitVec.toNat u.regs.rsi.toBitVec.toNat _ at hl
    rw [kdi, ksi] at hl
    refine ⟨h1, h2, h3, h4, Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left ?_))) hm⟩
    refine Entails.sepExists_right ls (entails_trans ?_ (SepProp.pure_intro ⟨hls.img, hls.vok, hls.vacc, hls.grow, hls.ext, hls.len, hls.stamps, hls.live, hls.memo.1.ok, hl⟩))
    unfold Go.LSCells ILRange LeftCells
    rw [k14, k15, hra]
    exact entails_refl _
  case hcell => exact h20x
  case hmem =>
    simp only [instLiftGoC, gArgs, ILCells, ILRange, hZE', StoreCells2, HotCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, Frame9]
    rw [e80, ← hra, ← h480, ← hsi]
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0
    rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    refine ⟨?_, h14, h15, hdi, hcx⟩
    simp only [instLiftGoC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hok, hvok, by rw [hdi]; exact hrdi, by rw [hdi]; exact hdec, by rw [hcx]; exact Or.inl hcx',
      by rw [hdi, hcx]; exact hL, ⟨htop, hk32⟩, hcs, hwl, hwb, ⟨⟨setEnts_ok hmi.ok _, hmi.num, hmi.pos, hmi.first, hmi.second⟩, rfl, rfl⟩, hsl, hlim48, ?_⟩
    intro hl
    rw [hr80] at hl ⊢
    have := hlimr (by lia)
    lia
  case hacc =>
    simp only [instLiftGoC, gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hacc', by rw [h14]; exact hvacc, by rw [h14]; exact hwacc, ?_⟩
    rw [← hra]; exact hracc
  case hstk =>
    show StackAt (dd - 64) (s.regs.rsp.toBitVec - 72#64 - 8)
    have g1 := hstk.1.sub 0 (dd - 64 + 8) (by lia)
    have g2 := hstk.2.sub 0 (dd - 64 + 8) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (dd + 16) + BitVec.ofNat 64 0 = t.regs.rsp.toBitVec - 72#64 - 8 - BitVec.ofNat 64 (dd - 64) by
      apply BitVec.eq_of_toNat_eq
      rw [show (8 : BitVec 64) = 8#64 from rfl]
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia] at g1 g2
    rw [hsp]
    exact ⟨g1, g2⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (il_exh (GiveUpAt.trans (t := t) hends h14 h15 hkept) (Satisfies.mono (by xaf) hm')))
  case hret =>
    intro s' _
    simp only [instLiftGoC]
    refine wpS_open1 fun st' => wpS_open1 fun img' => wpS_open1 fun vi' => wpS_open1 fun gen' => wpS_open1 fun ws' => wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hok', hvok', hvacc', hgr, hlen', hmo', hsl', hlv'⟩ := hφ
    obtain ⟨ZF, hZF, hZF'⟩ := numCells_ents s.regs.r14.toBitVec gen'.nst
    simp only [ILCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, hZF, Frame9]
    rw [e80]
    xstep 2
    ·
      exact absurd (by assumption) hnz
    xrun hk
    xend
    simp only [gArgs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, afterCall] at hrun hvacc' hgr hlv'
    rw [hdi, hcx] at hrun
    refine il_ret st' img' vi' gen'.walk ws' t.regs.rsi.toBitVec (x.o2.extractLsb' 32 32 ++ BitVec.ofNat 32 x.cs.length) (setEnts gen'.nst c.wk.ents) hdd ?_ rfl
      hsaved hkept
      ⟨il_go hok.wf (vsOK_of_cells hcs) hL hcx' hrun, hok', hvok', by rw [← h14]; exact hvacc', hgr, hlen', hsl', setEnts_ok hmo'.1.ok _, hlv'⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _
      rw [hsp]
    · rw [hrs, ← h14, ← h15, il_grant9 _ h64 hdd, hra]
      simp only [TopCells, LiftCells, StoreCells2, HotCells, pointsTo64_halves (s.regs.r14.toBitVec + 480#64), e484, il_app_lo, il_app_hi, hZF']
      simp only [instLiftGoC, gArgs, ILCells, ILRange, LiftCells, StoreCells2, HotCells, callEntry, MachineData.noMem,
        Reg64s.get64, Reg64s.set64, il_ents] at hm
      xsep hm
  case hback =>
    intro s' hsp' h14' h15' hdf'
    unfold LeftAt
    refine wpS_open1 fun ls => wpS_pure1 fun hls => ?_
    change s'.regs.r14 = s.regs.r14 at h14'
    change s'.regs.r15 = s.regs.r15 at h15'
    have hsp2 : s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 72#64 := by rw [hsp']
    simp only [Reg64s.get64]
    rw [← h14']
    have hR' : RdOK (s'.regs.r14.toBitVec + 3920#64) 8 := by rw [h14']; exact hR20
    xstep 2
    ·
      xcut (.full ls c.wk.ents)
      · exact ⟨hsp2.trans (by rw [hrs]), h14'.trans h14, h15'.trans h15, hdf', hF, hL, hcx', hls⟩
      · simp only [FullMem, Frame9] at hm ⊢
        rw [← h14, hrs, ← hbx, ← hbp, ← h12, ← h13, ← hdi, ← hsi, ← hdx, ← hcx, ← h14']
        xsep hm

omit [XHost] in
theorem il_from {st st2 st' : Store} (hwf : st.WF) (hwf2 : st2.WF) (hx : Ext st st2) {cs : List (BitVec 32)} (hcs : ∀ c ∈ cs, (st.decodeE c.toNat).isSome) {e r : Handle} {d : Nat} (hdec : (st.decodeE e).isSome)
    (hc : lbrCut st e d = false) (hd : d < satLbr) (hrun : ilw (valsOf cs) e d st2 = ilw (valsOf cs) e d st) (h : instLiftWF2 memoAlways st2 e (valsOf cs) d = some (r, st')) :
    instLiftWF2 memoAlways st e (valsOf cs) d = some (r, st') := by
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have hvs := vsOK_of_cells hcs
  rw [instLiftW_eq_ilw memoAlways hwf2 (hvs.mono hx), if_neg (by rw [lbrCut_ext_view hx hv, hc]; decide), if_pos hd, hrun] at h
  exact il_go hwf hvs hc hd h

set_option maxHeartbeats 4000000 in
theorem r_full {V : Tables2} {mk dd : Nat} (hold : (instLiftC V mk dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift_b")) {k : Nat}
    (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) (x : Args V) (R : SepProp) (ra : Int64) (t : MachineData)
    (ls : Go.LS V) (e : BitVec 32) :
    (cuts V mk dd x R ra t).Region ((instLiftC V mk dd).Outcome (dd + 16) x R ra t) (.full ls e) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hF, hL, hcx', hls⟩ := hpre
  obtain ⟨hdft, ⟨hok, hvok, hrdi, hdec, hlen, htop, hcs, hwl, hwb, hsl, hlim48, hrsp80, hlimr, hnok, h80⟩,
    ⟨hacc, hvacc, hwacc, hracc, hwst⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hwS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hacc.1
  have h64 : 64 ≤ dd := by lia
  have hrs : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 72#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hwE : WrOK (s.regs.r14.toBitVec + 3908#64) 4 := hwS.sub 3908 4 (by decide)
  have hwM : WrOK (s.regs.r14.toBitVec + 96#64) 8 := hwS.sub 96 8 (by decide)
  have hrM : RdOK (s.regs.r14.toBitVec + 96#64) 8 := RdOK.of_wr hwM
  obtain ⟨Z, eZ, eZ'⟩ := numCells_two s.regs.r14.toBitVec ls.gen.nst
  have a8 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 64#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a16 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 56#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a24 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec + 48#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a32 : t.regs.rsp.toBitVec - 32#64 = s.regs.rsp.toBitVec + 40#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec + 32#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a48 : t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a56 : t.regs.rsp.toBitVec - 56#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a64 : t.regs.rsp.toBitVec - 64#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a72 : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := hsp.symm
  have hr8 := (il_word hstk hdd (n := 8) (by lia)).2
  have hr16 := (il_word hstk hdd (n := 16) (by lia)).2
  have hr24 := (il_word hstk hdd (n := 24) (by lia)).2
  have hr32 := (il_word hstk hdd (n := 32) (by lia)).2
  have hr40 := (il_word hstk hdd (n := 40) (by lia)).2
  have hr48 := (il_word hstk hdd (n := 48) (by lia)).2
  have hr56 := (il_word hstk hdd (n := 56) (by lia)).2
  have hr64 := (il_word hstk hdd (n := 64) (by lia)).2
  have hr72 := (il_word hstk hdd (n := 72) (by lia)).2
  rw [a8] at hr8; rw [a16] at hr16; rw [a24] at hr24; rw [a32] at hr32; rw [a40] at hr40; rw [a48] at hr48; rw [a56] at hr56; rw [a64] at hr64; rw [a72] at hr72
  have e484 : s.regs.r14.toBitVec + 480#64 + 4#64 = s.regs.r14.toBitVec + 484#64 := by rw [BitVec.add_assoc]; rfl
  have hspt : (⟨s.regs.rsp.toBitVec + 72#64⟩ : UInt64) = t.regs.rsp := UInt64.toBitVec_inj.mp hrs.symm
  simp only [FullMem, Frame9, LeftCells, ILCells]
  rw [a8, a16, a24, a32, a40, a48, a56, a64, a72, ← h14, ← h15, eZ]
  xrun hk
  refine exit_runs (fun m' hm' => ?_)
  refine jmp_tail hold (C := instLiftC V mk dd) (x := x) (R := R) (ra := ra) (t := t)
    (y := (⟨ls.st, ls.img, ls.vi, ls.ws, x.wbase, ls.gen.walk, x.lim, x.cs, t.regs.rsi.toBitVec, x.o2.extractLsb' 32 32 ++ BitVec.ofNat 32 x.cs.length,
      setMark (setEnts ls.gen.nst e) (ls.gen.nst.wk.mark - 1#64)⟩ : Args V)) (F := SepProp.emp)
    ?hsp ?hsv ?hkp ?hdf ?hal ?hd ?hm ?hargs ?hacc ?hstk ?hpost (fun _ _ => trivial) ?hends (fun _ hst => Or.inl hst)
  case hsp => exact hspt
  case hsv => exact ⟨rfl, rfl, rfl, rfl, h14, h15⟩
  case hkp => exact Kept.intro
  case hdf => exact hdf
  case hal =>
    show (s.regs.rsp.toBitVec + 72#64).toNat % 16 = 8
    rw [← hrs]; exact hal
  case hd => exact Nat.le_of_lt hdd
  case hm =>
    show m' ⊨ ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 72#64 - BitVec.ofNat 64 (dd + 16)) (dd + 16) ∗
      ((StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗ V.cells s.regs.r14.toBitVec ls.vi ∗ LiftCells s.regs.r14.toBitVec x.lim ls.gen.walk x.wbase ls.ws ∗
        NumCells s.regs.r14.toBitVec (setMark (setEnts ls.gen.nst e) (ls.gen.nst.wk.mark - 1#64)) ∗ X86WP.Heap.pointsToWords32 (rangeAt t) x.cs ∗
        ((s.regs.r14.toBitVec + 472#64) ↦₆₄ t.regs.rsi.toBitVec) ∗ ((s.regs.r14.toBitVec + 480#64) ↦₆₄ (x.o2.extractLsb' 32 32 ++ BitVec.ofNat 32 x.cs.length)) ∗
        memRegion (s.regs.r14.toBitVec + 3920#64) 8) ∗ (SepProp.emp ∗ R))
    rw [← hrs, il_grant9 _ h64 hdd, a8, a16, a24, a32, a40, a48, a56, a64, a72, eZ', emp_sepConj, pointsTo64_halves (s.regs.r14.toBitVec + 480#64), e484, il_app_lo, il_app_hi]
    simp only [LiftCells]
    xsep hm'
  case hargs =>
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdec
    refine ⟨hls.img, hls.vok, hrdi, by show (ls.st.decodeE t.regs.rdi.toBitVec.toNat).isSome; rw [ConLecheX86.Link.decodeE_ext hls.ext hE]; rfl, hlen, htop, fun v hv => ?_, hls.len, hwb, hls.stamps, hlim48, ?_, ?_,
      setMark_ok (setEnts_ok hls.num _) _, h80⟩
    · obtain ⟨F, hF'⟩ := Option.isSome_iff_exists.mp (hcs v hv)
      show (ls.st.decodeE v.toNat).isSome
      rw [ConLecheX86.Link.decodeE_ext hls.ext hF']; rfl
    · show 80 ≤ (s.regs.rsp.toBitVec + 72#64).toNat
      rw [← hrs]; exact hrsp80
    · show x.lim.toNat ≤ (s.regs.rsp.toBitVec + 72#64).toNat → (s.regs.rsp.toBitVec + 72#64).toNat + 32 + mk ≤ dd + x.lim.toNat
      rw [← hrs]; exact hlimr
  case hacc =>
    show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∧ V.acc s.regs.r14.toBitVec ls.vi ∧ (WrOK x.wbase (8 * aWords) ∧ Walk.Wn.NumAcc s.regs.r14.toBitVec) ∧ RdOK (rangeAt t) (4 * x.cs.length) ∧
      WrOK (s.regs.r14.toBitVec + 472#64) 16
    rw [h14, h15]
    exact ⟨hacc.of_grow hls.grow, hls.vacc, hwacc, hracc, hwst⟩
  case hstk =>
    show StackAt (dd + 16) (s.regs.rsp.toBitVec + 72#64)
    rw [← hrs]; exact hstk
  case hends => exact fun a u h => GiveUpAt.trans h h14 h15 Kept.intro
  case hpost =>
    intro u
    rw [sepConj_emp]
    simp only [instLiftC, MachineData.noMem]
    refine Entails.sepExists_elim fun st' => Entails.sepExists_elim fun img' => Entails.sepExists_elim fun vi' => Entails.sepExists_elim fun gen' => Entails.sepExists_elim fun ws' =>
      Entails.sepExists_elim fun n1 => Entails.sepExists_elim fun n2 => Entails.sepExists_elim fun c' => Entails.pure_left fun hp => ?_
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hp
    refine Entails.sepExists_right st' (Entails.sepExists_right img' (Entails.sepExists_right vi' (Entails.sepExists_right gen' (Entails.sepExists_right ws' (Entails.sepExists_right n1 (Entails.sepExists_right n2
      (Entails.sepExists_right c' (entails_trans ?_ (SepProp.pure_intro ⟨il_from hok.wf hls.img.wf hls.ext hcs hdec hL hcx' hls.run p1, p2, p3, by rw [← h14]; exact p4,
        ConLecheX86.Prove.Store.Grow2.comp hls.grow p5, p6, p7, p8, fun k h1 h2 h3 => (hls.live k h1 h2 h3).trans (p9 k h1 h2 h3)⟩)))))))))
    rw [h14, h15]
    exact entails_refl _

/-! ## The contract is met -/

theorem instLift_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5.InstLiftCode.code_top k) {kl : Nat} (hleaf : XInfixAt Walk.Whole.leafCode kl) {V : Tables2} {m dd : Nat}
    (hgo : Go.MetGo V m (dd - 64)) (hclear : bwClearC.Meets 64 (Kraken.Labels.label! "bw_clear"))
    (hold : (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift_b")) :
    (instLiftC V m dd).Meets (dd + 16) (Kraken.Labels.label! "inst_lift__door") := by
  rcases Nat.lt_or_ge (dd + 16) (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    obtain ⟨hal, hdf, _⟩ := hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    exact (cuts V m dd x R ra t).runs_label (fun
      | .entry => r_entry hk x R ra t
      | .go => r_go hclear hk x R ra t
      | .begun c => r_begun hgo hleaf hk x R ra t c
      | .full ls e => r_full hold hk x R ra t ls e) .entry rfl
      ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

end ConLecheX86.F2.Prove.F5.InstLift
