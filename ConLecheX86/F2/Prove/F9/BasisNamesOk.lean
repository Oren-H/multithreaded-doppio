import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.BasisHitAt
import ConLecheX86.Prove.F9.BasisReserved
import ConLecheX86.Prove.F9.PinListLink
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.Prove.F9.DeclIface
import ConLecheX86.F2.Prove.F9.BasisNamesSpec
import ConLecheX86.F2.Prove.F9.PinListSpec
import ConLecheX86.Prove.F9.Exh
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F9.BasisNamesOk

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link
open ConLecheX86.Prove.Store (StoreCells2 StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.Prove.F9.PinsB
open_if_ns ConLecheX86.F2.Prove.F9.PinsB
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt BlockAt declTag u32At)
open ConLecheX86.Prove.F9.Exh (exh meets_of_exh)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1 end_mem exit_tail outcome_tail ends_tail)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove.F9.BasisNames
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9

variable [XHost]

/-! ## `basis_hit_at` with the member bounds asked only when the counts agree -/

/-! ## The frame -/

section Main

open ConLecheX86.Prove.F9.BasisHitAt (nTot nTot_eq nTot_lt)
open ConLecheX86.Prove.F9.BlkMember (memW nTC rd_word rd_hi ult_ofNat ne_ofNat eq_ofNat hdr_fields)

/-- The cells of a call with DECL's state words and the H area written out (what the calls take apart). -/
def Core (x : BArgs) : SepProp :=
  StoreCells2 x.B x.S x.img ∗ ((x.S + 1080#64) ↦₆₄ x.d.db) ∗ ((x.S + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n) ∗
    ((x.S + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap) ∗ ((x.S + 1112#64) ↦₆₄ x.d.bb) ∗
    ((x.S + 1120#64) ↦₆₄ BitVec.ofNat 64 x.d.top) ∗ ((x.S + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap) ∗
    (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw) ∗ LimitCell x.S x.lim ∗ ((x.S + 8192#64) ↦₃₂* x.hs)

omit [XHost] in
theorem bcells_core (x : BArgs) (rsp : BitVec 64) :
    BCells x rsp = (StoreCells2 x.B x.S x.img ∗ (((x.S + 1080#64) ↦₆₄ x.d.db) ∗
      ((x.S + 1088#64) ↦₆₄ BitVec.ofNat 64 x.d.n) ∗ ((x.S + 1096#64) ↦₆₄ BitVec.ofNat 64 x.d.cap) ∗
      ((x.S + 1112#64) ↦₆₄ x.d.bb) ∗ ((x.S + 1120#64) ↦₆₄ BitVec.ofNat 64 x.d.top) ∗
      ((x.S + 1128#64) ↦₆₄ BitVec.ofNat 64 x.d.bcap) ∗ (x.d.db ↦₆₄* x.d.dw) ∗ (x.d.bb ↦₆₄* x.d.bw)) ∗
      LimitCell x.S x.lim ∗ ((x.S + 8192#64) ↦₃₂* x.hs) ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)) := rfl

abbrev w0 (x : BArgs) : BitVec 64 := x.d.dw.getD (4 * x.k) 0#64
abbrev w1 (x : BArgs) : BitVec 64 := x.d.dw.getD (4 * x.k + 1) 0#64
abbrev w3 (x : BArgs) : BitVec 64 := x.d.dw.getD (4 * x.k + 3) 0#64

/-- The block's header word index. -/
abbrev oB (x : BArgs) : Nat := (w3 x).toNat

def NotRes (x : BArgs) (j : Nat) : Bool :=
  !(x.hs.take 16).contains ((x.d.bw.getD (memW x.d.bw (oB x) j + 1) 0#64).setWidth 32)

/-! ## The model's reads, as `basis_hit_at` and the walk read them -/

/-! ## Reads inside a word list, at the current memory -/

/-! ## The returns -/

/-- **A return** of `basis_names_ok` (`rax` the machine function's answer), the frame given back: the model's
answer by `basisNamesM_eq_rec`. -/
theorem bn_ret {x : BArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {C5 C6 : SepProp}
    (h5 : C5 ⊢ memRegion (t.regs.rsp.toBitVec - 40#64) 8) (h6 : C6 ⊢ memRegion (t.regs.rsp.toBitVec - 48#64) 8)
    (hF : Facts x) (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec =
      if PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) then 1#64 else 0#64)
    {v1 v2 v3 v4 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ v4) ∗ C5 ∗ C6 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ Core x ∗ R)) :
    (exh basisNamesC).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, PinList.basisNamesM_eq_rec hF.recAt hF.pins hF.img.wf hF.dec, hres⟩⟩
  apply sysv_ret_mem (by lia)
  refine Satisfies.mono ?_ hm
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left
    (ConLecheX86.Prove.F9.BasisNames.frame_close _ _ hlo (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
      (pointsTo64_memRegion _ _) h5 h6))) ?_
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero]
  simp only [exh, basisNamesC_post, bcells_core, Core, MachineData.noMem]
  xent

/-- The ghost of `pin_list_ok` at the tail jump on basis kind `(r0, n)`. -/
def xLof (x : BArgs) (r0 n : Nat) (block : List CInfoH) (blk pins : List ConstantInfo) : ConLecheX86.F2.Prove.F9.PinList.LArgs :=
  ⟨x.S, x.B, x.st, x.img, x.hs, x.d, oB x, r0, n, block, blk, pins, x.lo, x.lim⟩

/-- **The tail jump to `pin_list_ok`** on a hit of basis kind `(r0, n)`: the frame given back, `pin_list_ok`'s X
form, its outcomes the function's (the model's answer is `pinListM` there, by `pinListM_eq`). -/
theorem bn_tail {x : BArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {M : DataMem → Prop}
    {T : MachineState → Prop} {block : List CInfoH} {blk pins : List ConstantInfo} {r0 n : Nat}
    (hP : (exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0 (Kraken.Labels.label! "pin_list_ok"))
    (hT : ∀ q, (exh basisNamesC).Outcome 0 x R ra t q → T q)
    (hF : Facts x) (hB : BlockAt x.d.bw x.d.top (oB x) block) (hblk : block.mapM x.st.decCI = some blk)
    (hpins : recsG gH r0 n = some pins) (hn : n < 2 ^ 16)
    (hval : PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) =
      PinList.pinListM x.st x.d.bw (oB x) x.hs r0 n)
    (hlo : x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (h14 : st.regs.r14.toBitVec = x.S) (h15 : st.regs.r15.toBitVec = x.B)
    (h14' : st.regs.r14 = t.regs.r14) (h15' : st.regs.r15 = t.regs.r15)
    (hdi : st.regs.rdi.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * oB x))
    (hsi : st.regs.rsi.toBitVec = x.S + BitVec.ofNat 64 (8192 + 4 * recBase r0))
    (hdx : st.regs.rdx.toBitVec = BitVec.ofNat 64 n)
    (hrB : RdOK x.B (4 * x.img.us.length)) (hr1112 : RdOK (x.S + 1112#64) 8)
    (hrBk : RdOK x.d.bb (8 * x.d.bw.length)) (hrH : RdOK (x.S + 8192#64) (4 * x.hs.length))
    (hr56 : RdOK (x.S + 56#64) 8) (hsa : StackArea x.lo t.regs.rsp.toBitVec)
    {C5 C6 : SepProp} {v1 v2 v3 v4 : BitVec 64}
    (h5 : C5 ⊢ memRegion (t.regs.rsp.toBitVec - 40#64) 8) (h6 : C6 ⊢ memRegion (t.regs.rsp.toBitVec - 48#64) 8)
    (hm : ∀ m, M m → m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v1) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v3) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ v4) ∗ C5 ∗ C6 ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ Core x ∗ R)) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "pin_list_ok") st M := by
  have hsp : st.regs.rsp = t.regs.rsp := UInt64.toBitVec_inj.1 hrsp
  refine exit_tail hP (x := xLof x r0 n block blk pins) (R := R) (ra := ra) (by lia) (fun m hm' => ?_)
    (by show st.regs.rsp.toBitVec.toNat % 16 = 8; rw [hrsp]; exact hal) hdf
    ⟨h14, h15, hdi, hsi, hdx, hF.img, hF.pins, hB, hblk, hpins, hF.tle, hF.blen, hn,
      by show _ ≤ st.regs.rsp.toBitVec.toNat; rw [hrsp]; exact hlo, hF.slack⟩
    ⟨hrB, hr1112, hrBk, hrH, hr56, by show StackArea x.lo st.regs.rsp.toBitVec; rw [hrsp]; exact hsa⟩
    (by show StackAt 0 st.regs.rsp.toBitVec; rw [hrsp]; exact hsa.guard (by lia))
    (fun m q _ h => hT _ (outcome_tail h hsp hsaved hkept ?_ ?_ ?_))
  · have h1 := hm m hm'
    show m ⊨ (st.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (st.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (ConLecheX86.F2.Prove.F9.PinList.LCells (xLof x r0 n block blk pins) st.regs.rsp.toBitVec ∗ R)
    rw [hrsp, show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero,
      show ConLecheX86.F2.Prove.F9.PinList.LCells (xLof x r0 n block blk pins) t.regs.rsp.toBitVec = BCells x t.regs.rsp.toBitVec from rfl,
      bcells_core]
    refine Satisfies.mono ?_ h1
    refine entails_trans (sepConj_mono_right (sepConj_mono_left
      (ConLecheX86.Prove.F9.BasisNames.frame_close _ _ (by lia) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _)
        (pointsTo64_memRegion _ _) h5 h6))) ?_
    simp only [Core]
    xent
  · funext _
    show ConLecheX86.F2.Prove.F9.PinList.LCells (xLof x r0 n block blk pins) st.regs.rsp.toBitVec = BCells x t.regs.rsp.toBitVec
    rw [hrsp]; rfl
  · intro v hv
    refine ⟨_, PinList.basisNamesM_eq_rec hF.recAt hF.pins hF.img.wf hF.dec, ?_⟩
    rw [show v.regs.rax.toBitVec = (if pinListOk blk pins then 1#64 else 0#64) from hv, hval,
      PinList.pinListM_eq hB hF.pins hF.img.wf hpins hblk]
  · intro a v h
    exact ⟨ends_tail h14' h15' hkept a v h.1, h.2⟩

/-- **A return from the loop** (the frame at `s.rsp`, 40 bytes below the entry's): `bn_ret` with the loop's cells. -/
theorem bn_retL {x : BArgs} {R : SepProp} {ra : Int64} {t st s : MachineData}
    (hfr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64)
    (hF : Facts x) (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 48#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec =
      if PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) then 1#64 else 0#64)
    {P : SepProp} (hP : P ⊢ ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
      ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
      (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (nTot x.d.bw (oB x))) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ Core x ∗ R)
    (hm : st.dmem ⊨ P) :
    (exh basisNamesC).Outcome 0 x R ra t ⟨st, ra⟩ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ConLecheX86.Prove.F9.BasisNames.loop_addrs hfr
  rw [a1, a2, a3, a4, a5, a6, a7] at hP
  exact bn_ret (C5 := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 (nTot x.d.bw (oB x)))
    (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (v1 := t.regs.rbx.toBitVec) (v2 := t.regs.rbp.toBitVec)
    (v3 := t.regs.r12.toBitVec) (v4 := t.regs.r13.toBitVec) (pointsTo64_memRegion _ _) (entails_refl _) hF hlo
    (by rw [hrsp, hfr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf hsaved hkept hres (Satisfies.mono (entails_trans hP (by xent)) hm)

/-- A read of the memory at the current point of a WP judgement, stated for the steps after it. -/
theorem wpS_read {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {ea : BitVec 64} {w : Width} {v : BitVec w.bits} (h : X86WP.MemRd (SepProp.Satisfies P) ea w v)
    (k : X86WP.MemRd (SepProp.Satisfies P) ea w v → X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := k h

set_option maxRecDepth 4000 in
theorem bn_out {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k) {x : BArgs} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {T : MachineState → Prop} (hT : ∀ q, (exh basisNamesC).Outcome 0 x R ra t q → T q)
    {P C5 C6 : SepProp} (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        C5 ∗ C6 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ Core x ∗ R))
    (h5 : C5 ⊢ memRegion (t.regs.rsp.toBitVec - 40#64) 8) (h6 : C6 ⊢ memRegion (t.regs.rsp.toBitVec - 48#64) 8)
    (hF : Facts x) (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : t.regs.rsp.toBitVec = st.regs.rsp.toBitVec + 40#64) (hrd : RdOK (st.regs.rsp.toBitVec + 8#64) 40)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec =
      if PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) then 1#64 else 0#64) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "basis_names_ok__out") st (SepProp.Satisfies P) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := ConLecheX86.Prove.F9.BasisNames.loop_addrs hrsp
  rw [← a2, ← a3, ← a4, ← a5, ← a1] at hP
  have r1 : RdOK (st.regs.rsp.toBitVec + 8#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r2 : RdOK (st.regs.rsp.toBitVec + 16#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r3 : RdOK (st.regs.rsp.toBitVec + 24#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r4 : RdOK (st.regs.rsp.toBitVec + 32#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r5 : RdOK (st.regs.rsp.toBitVec + 40#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  refine fun m hm => ?_
  revert m
  suffices h : X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "basis_names_ok__out") st (SepProp.Satisfies _)
    from fun m hm => h m (Satisfies.mono hP hm)
  clear hP
  xrun hk
  refine exit_runs fun m hm => ?_
  rw [a1, a2, a3, a4, a5, a6] at hm
  refine X86WP.Runs.done (hT _ ?_)
  refine bn_ret h5 h6 hF hlo ?_ hdf ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, h14, h15⟩ hkept hres hm
  show st.regs.rsp.toBitVec + 48#64 = _
  rw [hrsp, BitVec.add_assoc]; rfl

set_option maxRecDepth 4000 in
theorem bn_yes {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k) {x : BArgs} {R : SepProp} {ra : Int64}
    {t s st : MachineData} {T : MachineState → Prop} (hT : ∀ q, (exh basisNamesC).Outcome 0 x R ra t q → T q)
    {P C5 C6 : SepProp} (hP : P ⊢ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((((t.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
        C5 ∗ C6 ∗ memRegion x.lo ((t.regs.rsp.toBitVec - 48#64).toNat - x.lo.toNat)) ∗ Core x ∗ R))
    (h5 : C5 ⊢ memRegion (t.regs.rsp.toBitVec - 40#64) 8) (h6 : C6 ⊢ memRegion (t.regs.rsp.toBitVec - 48#64) 8)
    (hF : Facts x) (hlo : x.lo.toNat + 48 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : t.regs.rsp.toBitVec = st.regs.rsp.toBitVec + 40#64) (hrd : RdOK (st.regs.rsp.toBitVec + 8#64) 40)
    (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t s) (h14 : st.regs.r14 = t.regs.r14)
    (h15 : st.regs.r15 = t.regs.r15) (hkept : Kept t st)
    (hres : PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) = true) :
    X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "basis_names_ok__yes") st (SepProp.Satisfies P) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := ConLecheX86.Prove.F9.BasisNames.loop_addrs hrsp
  rw [← a2, ← a3, ← a4, ← a5, ← a1] at hP
  have r1 : RdOK (st.regs.rsp.toBitVec + 8#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r2 : RdOK (st.regs.rsp.toBitVec + 16#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r3 : RdOK (st.regs.rsp.toBitVec + 24#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r4 : RdOK (st.regs.rsp.toBitVec + 32#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have r5 : RdOK (st.regs.rsp.toBitVec + 40#64) 8 := hrd.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  refine fun m hm => ?_
  revert m
  suffices h : X86WP.ExitS (fun a s' => X86WP.Runs a s' T) (Kraken.Labels.label! "basis_names_ok__yes") st (SepProp.Satisfies _)
    from fun m hm => h m (Satisfies.mono hP hm)
  clear hP
  xrun hk
  refine exit_runs fun m hm => ?_
  rw [a1, a2, a3, a4, a5, a6] at hm
  refine X86WP.Runs.done (hT _ ?_)
  refine bn_ret h5 h6 hF hlo ?_ hdf ⟨hsaved.1, hsaved.2.1, hsaved.2.2.1, hsaved.2.2.2.1, h14, h15⟩ hkept (by rw [hres]; rfl) hm
  show st.regs.rsp.toBitVec + 48#64 = _
  rw [hrsp, BitVec.add_assoc]; rfl

/-! ## The model, branch by branch -/

omit [XHost] in
theorem byte_tag {x : BArgs} (hF : Facts x) :
    ((x.d.dw.getD (4 * x.k) 0#64).setWidth 8 : BitVec 8) = BitVec.ofNat 8 (declTag x.r) := by
  have := hF.recAt.tag
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [this]
  cases x.r <;> rfl

def LoopPre (x : BArgs) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  s.regs.r14.toBitVec = x.S ∧ Facts x ∧ x.lo.toNat + 128 ≤ t.regs.rsp.toBitVec.toNat ∧
  s.regs.rbx.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * oB x) ∧
  s.regs.rbp.toBitVec = BitVec.ofNat 64 (nTC x.d.bw (oB x)) ∧
  s.regs.r13.toBitVec.toNat ≤ nTot x.d.bw (oB x) ∧
  s.regs.r12.toBitVec = x.d.bb + BitVec.ofNat 64 (8 * memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat) ∧
  (∀ j, j < s.regs.r13.toBitVec.toNat → NotRes x j = true) ∧
  PinList.basisNamesM x.st x.d.bw x.hs (w0 x) (w1 x) (w3 x) = (List.range (nTot x.d.bw (oB x))).all (NotRes x) ∧
  (∀ j, j < nTot x.d.bw (oB x) → memW x.d.bw (oB x) j + 4 ≤ x.d.bw.length) ∧
  X86WP.RdOK x.d.bb (8 * x.d.bw.length) ∧ X86WP.RdOK (x.S + 8192#64) (4 * x.hs.length) ∧
  X86WP.RdOK (s.regs.rsp.toBitVec - 8#64) 56 ∧ X86WP.WrOK (s.regs.rsp.toBitVec - 8#64) 56

/-- The memory at the loop head: the return cell, the four saved words, the count slot, the call's return cell,
the rest of the stack area, the cells. -/
def LoopMem (x : BArgs) (R : SepProp) (ra : Int64) (t s : MachineData) : SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 (nTot x.d.bw (oB x))) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
    memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗ Core x ∗ R

def cuts (x : BArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F9.BasisNames.Cut where
  lab | .entry => "basis_names_ok" | .loop => "basis_names_ok__n"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ basisNamesC.args x s ∧ basisNamesC.acc x s
    | .loop => fun s => LoopPre x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (basisNamesC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies (LoopMem x R ra t s)
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => nTot x.d.bw (oB x) - s.regs.r13.toBitVec.toNat

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k) (hH : hitW.Meets 0 (Kraken.Labels.label! "basis_hit_at"))
    (hR : BasisReserved.basisReservedC.Meets 0 (Kraken.Labels.label! "basis_reserved"))
    (hP : (exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0 (Kraken.Labels.label! "pin_list_ok"))
    (x : BArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((exh basisNamesC).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, hdi, hF, hneed⟩,
    ⟨hrB, hr1080, hr1112, hrD, hrBk, hrH, hr56, hsa⟩⟩ := hpre
  have hlen : x.hs.length = 4096 := hF.pins.1
  rw [basisNamesC_pre, bcells_core, show t.noMem.regs.rsp = s.regs.rsp from hsp.symm,
    stack_split x.lo s.regs.rsp.toBitVec 48 (by lia), ConLecheX86.Prove.F9.BasisNames.region48]
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw48 : WrOK (s.regs.rsp.toBitVec - 48#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hrH0 := hrH
  have hr1112_0 := hr1112
  have hr56_0 := hr56
  rw [← h14] at hr1080 hr1112 hrH hr56
  have hr15 : RdOK (s.regs.r14.toBitVec + 8252#64) 4 := BasisReserved.acc_slot hrH 15 (by lia)
  rw [← h14]
  have hk58 : x.k < 2 ^ 58 := by have := hF.kn; have := hF.nle; have := hF.cap58; lia
  have hk4 : 4 * x.k + 3 < x.d.dw.length := by have := hF.kn; have := hF.nle; have := hF.dlen; lia
  have hra : x.d.db + s.regs.rdi.toBitVec <<< 5 = x.d.db + BitVec.ofNat 64 (8 * (4 * x.k)) :=
    ConLecheX86.Prove.F9.BasisNames.rec_addr hdi hk58
  have hrR : RdOK (x.d.db + s.regs.rdi.toBitVec <<< 5) 32 := by
    rw [hra]; exact hrD.sub (8 * (4 * x.k)) 32 (by lia)
  xstep 9
  refine ConLecheX86.Prove.F9.BasisNames.wpS_rec3 (a := x.d.db) (ws := x.d.dw) (j := 4 * x.k) (by xent) (by lia) hra (fun hb0 hb1 hb3 => ?_)
  rw [byte_tag hF] at hb0
  generalize hv : BitVec.ofNat 8 (declTag x.r) = v8 at hb0
  xstep 2
  clear hb0 hb1
  have ht := hF.recAt.tag
  have hspb : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  cases hr : x.r with
  | quotDecl qk cvF2 =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    xstep 4
    clear hb3
    refine bn_yes hk (fun _ h => Or.inl h) (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
      (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (s := s) (by rw [hspb, h14]; simp only [Core]; xent)
      (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
      (by show _ = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      (by show RdOK (s.regs.rsp.toBitVec - 40#64 + 8#64) 40; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hdf hsaved h14' h15' hkept ?_
    exact ConLecheX86.Prove.F9.BasisNames.bnM_quot ht
  | axiomDecl cvF2 =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    refine wpS_read (BasisHitAt.rd_slot (a := s.regs.r14.toBitVec + 8192#64) (vs := x.hs) (j := 15)
      (ea := s.regs.r14.toBitVec + 8252#64) (by xent) (by rw [BitVec.add_assoc]; rfl) (by lia)) (fun rd15 => ?_)
    xrun hk
    all_goals clear hb3
    · rename_i heq
      xend
      rw [hspb, h14] at hm
      refine bn_ret (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
        (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8)
        (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.r12.toBitVec)
        (v4 := s.regs.r13.toBitVec) (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
        (by show _ + 8#64 = _; rw [hspb]) hdf hsaved hkept ?_ (Satisfies.mono (by simp only [Core]; xent) hm)
      show (1#64 : BitVec 64) = _
      have e : (w1 x).toNat % 2 ^ 32 = PinList.sl x.hs 15 := by
        simp only [PinList.sl, ← heq, BitVec.toNat_setWidth]
      rw [ConLecheX86.Prove.F9.BasisNames.bnM_ax ht, e]; simp
    · rename_i hne
      xcallHe hR with ({ S := x.S, hs := x.hs } : BasisReserved.Args) (frame := F)
      case hd => lia
      case hmem =>
        simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
        rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero, ← h14]
        xent
      case hal =>
        show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
        rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
      case hdf => exact hdf
      case hargs => exact ⟨h14, show 16 ≤ x.hs.length by lia⟩
      case hacc => exact hrH0
      case hstk =>
        rw [X86WP.get64_rsp]
        show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
        rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s'' hres
        obtain ⟨hres1, -⟩ := hres
        simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
        rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
        xstep 2
        refine bn_out hk (fun _ h => Or.inl h) (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
          (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (s := s) (by rw [hspb, h14]; simp only [Core]; xent)
          (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
          (by show _ = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          (by show RdOK (s.regs.rsp.toBitVec - 40#64 + 8#64) 40; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved h14' h15' hkept ?_
        show BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rax.toBitVec ^^^ 1#32) = _
        simp only [ConLecheX86.Prove.F9.BasisNames.ce_rdi, ConLecheX86.Prove.F9.BasisNames.ac_rax, ConLecheX86.Prove.F9.BasisNames.nm_eq] at hres1
        rw [hres1, ConLecheX86.Prove.F9.BasisNames.bnM_ax ht, ← ConLecheX86.Prove.F9.BasisNames.name15, hne, Bool.false_or]
        exact ConLecheX86.Prove.F9.BasisNames.xor_res _
  | defnDecl cvF2 v hh =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    xrun hk
    clear hb3
    xcallHe hR with ({ S := x.S, hs := x.hs } : BasisReserved.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero, ← h14]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
    case hdf => exact hdf
    case hargs => exact ⟨h14, show 16 ≤ x.hs.length by lia⟩
    case hacc => exact hrH0
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres
      obtain ⟨hres1, -⟩ := hres
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
      xstep 2
      refine bn_out hk (fun _ h => Or.inl h) (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
        (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (s := s) (by rw [hspb, h14]; simp only [Core]; xent)
        (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
        (by show _ = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        (by show RdOK (s.regs.rsp.toBitVec - 40#64 + 8#64) 40; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved h14' h15' hkept ?_
      show BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rax.toBitVec ^^^ 1#32) = _
      simp only [ConLecheX86.Prove.F9.BasisNames.ce_rdi, ConLecheX86.Prove.F9.BasisNames.ac_rax, ConLecheX86.Prove.F9.BasisNames.nm_eq] at hres1
      rw [hres1, ConLecheX86.Prove.F9.BasisNames.bnM_plain (Or.inl ht)]
      exact ConLecheX86.Prove.F9.BasisNames.xor_res _
  | thmDecl cvF2 v =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    xrun hk
    clear hb3
    xcallHe hR with ({ S := x.S, hs := x.hs } : BasisReserved.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero, ← h14]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
    case hdf => exact hdf
    case hargs => exact ⟨h14, show 16 ≤ x.hs.length by lia⟩
    case hacc => exact hrH0
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres
      obtain ⟨hres1, -⟩ := hres
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
      xstep 2
      refine bn_out hk (fun _ h => Or.inl h) (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
        (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (s := s) (by rw [hspb, h14]; simp only [Core]; xent)
        (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
        (by show _ = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        (by show RdOK (s.regs.rsp.toBitVec - 40#64 + 8#64) 40; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved h14' h15' hkept ?_
      show BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rax.toBitVec ^^^ 1#32) = _
      simp only [ConLecheX86.Prove.F9.BasisNames.ce_rdi, ConLecheX86.Prove.F9.BasisNames.ac_rax, ConLecheX86.Prove.F9.BasisNames.nm_eq] at hres1
      rw [hres1, ConLecheX86.Prove.F9.BasisNames.bnM_plain (Or.inr (Or.inl ht))]
      exact ConLecheX86.Prove.F9.BasisNames.xor_res _
  | opaqueDecl cvF2 v =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    xrun hk
    clear hb3
    xcallHe hR with ({ S := x.S, hs := x.hs } : BasisReserved.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero, ← h14]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
    case hdf => exact hdf
    case hargs => exact ⟨h14, show 16 ≤ x.hs.length by lia⟩
    case hacc => exact hrH0
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres
      obtain ⟨hres1, -⟩ := hres
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
      xstep 2
      refine bn_out hk (fun _ h => Or.inl h) (C5 := memRegion (t.regs.rsp.toBitVec - 40#64) 8)
        (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8) (s := s) (by rw [hspb, h14]; simp only [Core]; xent)
        (entails_refl _) (entails_refl _) hF (by rw [← hspb]; lia)
        (by show _ = s.regs.rsp.toBitVec - 40#64 + 40#64; rw [hspb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        (by show RdOK (s.regs.rsp.toBitVec - 40#64 + 8#64) 40; exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) rfl hsaved h14' h15' hkept ?_
      show BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rax.toBitVec ^^^ 1#32) = _
      simp only [ConLecheX86.Prove.F9.BasisNames.ce_rdi, ConLecheX86.Prove.F9.BasisNames.ac_rax, ConLecheX86.Prove.F9.BasisNames.nm_eq] at hres1
      rw [hres1, ConLecheX86.Prove.F9.BasisNames.bnM_plain (Or.inr (Or.inr ht))]
      exact ConLecheX86.Prove.F9.BasisNames.xor_res _
  | indDecl block nP =>
    rw [hr] at hv ht
    simp only [declTag] at hv ht
    subst hv
    have hB : BlockAt x.d.bw x.d.top (oB x) block := by
      have h := hF.recAt; rw [hr] at h; exact h.2.2.1
    obtain ⟨blk, hblk⟩ : ∃ blk, block.mapM x.st.decCI = some blk := by
      have h := hF.dec; rw [hr] at h
      cases hm : block.mapM x.st.decCI with
      | none => simp [Store.decD, hm] at h
      | some b => exact ⟨b, rfl⟩
    have hbr := ConLecheX86.Prove.F9.BlkMember.blockAt_reads hB hF.tle (n := block.length) (Nat.le_refl _)
    have hnt : nTot x.d.bw (oB x) = block.length := ConLecheX86.Prove.F9.BasisNames.nTot_block hB
    have hbb : x.d.bb + x.d.dw.getD (4 * x.k + 3) 0#64 * 8#64 = x.d.bb + BitVec.ofNat 64 (8 * oB x) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, oB, w3]; lia
    xrun hk
    clear hb3
    xcallHe hH with ({ bb := x.d.bb, bw := x.d.bw, o := oB x, S := x.S, hs := x.hs, b := 128, c := 3 } :
      BasisHitAt.Args) (frame := F)
    case hd => lia
    case hmem =>
      simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
      try simp only [h14]
      xent
    case hal =>
      show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
      rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
    case hdf => first | exact hdf | rfl
    case hargs =>
      dsimp only [ConLecheX86.Prove.F9.BasisNames.hitW]
      refine ⟨?_, ?_, rfl, hbr.1, ?_, ?_, ?_, ?_, ?_⟩
      · exact hbb
      · rw [← h14]; rfl
      · intro he i hi; exact hbr.2 i (by lia)
      · have := hF.blen; lia
      · intro i hi; lia
      · lia
      · lia
    case hacc => exact ⟨hrBk, hrH0⟩
    case hstk =>
      rw [X86WP.get64_rsp]
      show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres
      obtain ⟨hres1, -⟩ := hres
      simp only [ConLecheX86.Prove.F9.BasisNames.ac_rax] at hres1
      simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
      xrun hk
      ·
        rename_i hz
        have hn1 : BasisHitAt.hitM x.d.bw (oB x) x.hs 128 3 = false := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz
        clear hres1 hz
        xcallHe hH with ({ bb := x.d.bb, bw := x.d.bw, o := oB x, S := x.S, hs := x.hs, b := 224, c := 4 } :
          BasisHitAt.Args) (frame := F)
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
          rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
          try simp only [h14]
          xent
        case hal =>
          show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
        case hdf => first | exact hdf | rfl
        case hargs =>
          dsimp only [ConLecheX86.Prove.F9.BasisNames.hitW]
          refine ⟨?_, ?_, rfl, hbr.1, ?_, ?_, ?_, ?_, ?_⟩
          · exact hbb
          · rw [← h14]; rfl
          · intro he i hi; exact hbr.2 i (by lia)
          · have := hF.blen; lia
          · intro i hi; lia
          · lia
          · lia
        case hacc => exact ⟨hrBk, hrH0⟩
        case hstk =>
          rw [X86WP.get64_rsp]
          show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
          rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
        case hend => intro _ _ _ h; exact h.elim
        case hret =>
          intro s'' hres
          obtain ⟨hres1, -⟩ := hres
          simp only [ConLecheX86.Prove.F9.BasisNames.ac_rax] at hres1
          simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
          rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
          xrun hk
          ·
            rename_i hz
            have hn2 : BasisHitAt.hitM x.d.bw (oB x) x.hs 224 4 = false := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz
            clear hres1 hz
            xcallHe hH with ({ bb := x.d.bb, bw := x.d.bw, o := oB x, S := x.S, hs := x.hs, b := 352, c := 2 } :
              BasisHitAt.Args) (frame := F)
            case hd => lia
            case hmem =>
              simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
              rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
              try simp only [h14]
              xent
            case hal =>
              show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
              rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
            case hdf => first | exact hdf | rfl
            case hargs =>
              dsimp only [ConLecheX86.Prove.F9.BasisNames.hitW]
              refine ⟨?_, ?_, rfl, hbr.1, ?_, ?_, ?_, ?_, ?_⟩
              · exact hbb
              · rw [← h14]; rfl
              · intro he i hi; exact hbr.2 i (by lia)
              · have := hF.blen; lia
              · intro i hi; lia
              · lia
              · lia
            case hacc => exact ⟨hrBk, hrH0⟩
            case hstk =>
              rw [X86WP.get64_rsp]
              show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
              rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
            case hend => intro _ _ _ h; exact h.elim
            case hret =>
              intro s'' hres
              obtain ⟨hres1, -⟩ := hres
              simp only [ConLecheX86.Prove.F9.BasisNames.ac_rax] at hres1
              simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
              rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
              xrun hk
              ·
                rename_i hz
                have hn3 : BasisHitAt.hitM x.d.bw (oB x) x.hs 352 2 = false := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz
                clear hres1 hz
                xcallHe hH with ({ bb := x.d.bb, bw := x.d.bw, o := oB x, S := x.S, hs := x.hs, b := 416, c := 2 } :
                  BasisHitAt.Args) (frame := F)
                case hd => lia
                case hmem =>
                  simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
                  rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
                  try simp only [h14]
                  xent
                case hal =>
                  show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
                  rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
                case hdf => first | exact hdf | rfl
                case hargs =>
                  dsimp only [ConLecheX86.Prove.F9.BasisNames.hitW]
                  refine ⟨?_, ?_, rfl, hbr.1, ?_, ?_, ?_, ?_, ?_⟩
                  · exact hbb
                  · rw [← h14]; rfl
                  · intro he i hi; exact hbr.2 i (by lia)
                  · have := hF.blen; lia
                  · intro i hi; lia
                  · lia
                  · lia
                case hacc => exact ⟨hrBk, hrH0⟩
                case hstk =>
                  rw [X86WP.get64_rsp]
                  show StackAt 0 (s.regs.rsp.toBitVec - 40#64 - 8)
                  rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8]; exact ConLecheX86.Prove.F9.BasisNames.stk0 hw48
                case hend => intro _ _ _ h; exact h.elim
                case hret =>
                  intro s'' hres
                  obtain ⟨hres1, -⟩ := hres
                  simp only [ConLecheX86.Prove.F9.BasisNames.ac_rax] at hres1
                  simp only [ConLecheX86.Prove.F9.BasisNames.hitW, BasisHitAt.hitC, X86WP.get64_rsp]
                  rw [ConLecheX86.Prove.F9.BasisNames.sub_40_8, memRegion_zero]
                  xstep 2
                  rotate_left
                  ·
                    rename_i hz
                    have hn4 : BasisHitAt.hitM x.d.bw (oB x) x.hs 416 2 = false := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz
                    clear hres1 hz
                    have hrk : RdOK (x.d.bb + x.d.dw.getD (4 * x.k + 3) 0#64 * 8#64) 8 := by
                      rw [hbb]; exact hrBk.sub _ _ (by lia)
                    refine ConLecheX86.Prove.F9.BasisNames.wpS_rdq (a := x.d.bb) (ws := x.d.bw) (j := oB x) (by xent) hbr.1 hbb (fun hrd => ?_)
                    xrun hk
                    have hcnt := ConLecheX86.Prove.F9.BasisNames.cnt_val (x.d.bw.getD (oB x) 0#64)
                    xcut .loop
                    · show LoopPre x t _
                      unfold LoopPre
                      refine ⟨?_, ?_, h14', h15', rfl, hkept, h14, hF, by rw [← hspb]; exact hneed, hbb,
                        hdr_fields _, Nat.zero_le _, ?_, ?_, ?_, fun j hj => hbr.2 j (by lia), hrBk, hrH0, ?_, ?_⟩
                      · have := hspb; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
                        rw [ConLecheX86.Prove.F9.BasisNames.toNat_sub40 (by lia)]; lia
                      · show x.d.bb + x.d.dw.getD (4 * x.k + 3) 0#64 * 8#64 + 8#64 =
                          x.d.bb + BitVec.ofNat 64 (8 * memW x.d.bw (oB x) 0)
                        rw [hbb, BitVec.add_assoc]
                        congr 1
                        apply BitVec.eq_of_toNat_eq
                        simp only [memW, BitVec.toNat_add, BitVec.toNat_ofNat]
                        lia
                      · intro j hj; exact absurd hj (by simp)
                      · rw [ConLecheX86.Prove.F9.BasisNames.bnM_ind ht]
                        simp only [hn1, hn2, hn3, hn4, Bool.false_eq_true, ite_false, ↓reduceIte]
                        rfl
                      · exact hrd48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                      · exact hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
                    · obtain ⟨hs1, hs2, hs3, hs4, -, -⟩ := hsaved
                      have hc' : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD (oB x) 0#64 >>> 16))) +
                            BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD (oB x) 0#64))) +
                          BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 16 (x.d.bw.getD (oB x) 0#64 >>> 32))) =
                          BitVec.ofNat 64 (nTot x.d.bw (oB x)) := by rw [hcnt, nTot_eq]
                      rw [hs1, hs2, hs3, hs4, hc'] at hm
                      simp only [LoopMem, Core]
                      have e1 : s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      have e2 : s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      have e3 : s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      have e4 : s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      have e5 : s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      have e6 : s.regs.rsp.toBitVec - 40#64 - 8#64 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                      rw [e1, e2, e3, e4, e5, e6]
                      exact Satisfies.mono (by xent) hm
                    · show nTot x.d.bw (oB x) - (0#64 : BitVec 64).toNat < 2 ^ 64
                      have := nTot_lt x.d.bw (oB x); lia
                  ·
                    rename_i hz
                    xrun hk
                    have hh : BasisHitAt.hitM x.d.bw (oB x) x.hs 416 2 = true := ConLecheX86.Prove.F9.BasisNames.hit_of_nz hres1 hz
                    refine bn_tail hP (fun _ h => Or.inl h) hF hB hblk gH_basis.2.2.2.1 (by decide) ?_
                      (by rw [← hspb]; exact hneed) hspb (by rw [← hspb]; exact hal) rfl hsaved hkept h14 h15 h14' h15' hbb
                      (by show s.regs.r14.toBitVec + 9856#64 = _; rw [h14]; try rfl) rfl hrB hr1112_0 hrBk hrH0 hr56_0
                      (by rw [← hspb]; exact hsa) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
                      (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (entails_refl _) (entails_refl _)
                      (fun m hm => by rw [hspb] at hm; exact Satisfies.mono (by simp only [Core]; xent) hm)
                    rw [ConLecheX86.Prove.F9.BasisNames.bnM_ind ht]
                    simp only [hn1, hn2, hn3, hh, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
              ·
                rename_i hz
                have hh : BasisHitAt.hitM x.d.bw (oB x) x.hs 352 2 = true := ConLecheX86.Prove.F9.BasisNames.hit_of_nz hres1 hz
                refine bn_tail hP (fun _ h => Or.inl h) hF hB hblk gH_basis.2.2.1 (by decide) ?_
                  (by rw [← hspb]; exact hneed) hspb (by rw [← hspb]; exact hal) rfl hsaved hkept h14 h15 h14' h15' hbb
                  (by show s.regs.r14.toBitVec + 9600#64 = _; rw [h14]; try rfl) rfl hrB hr1112_0 hrBk hrH0 hr56_0
                  (by rw [← hspb]; exact hsa) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
                  (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (entails_refl _) (entails_refl _)
                  (fun m hm => by rw [hspb] at hm; exact Satisfies.mono (by simp only [Core]; xent) hm)
                rw [ConLecheX86.Prove.F9.BasisNames.bnM_ind ht]
                simp only [hn1, hn2, hh, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
          ·
            rename_i hz
            have hh : BasisHitAt.hitM x.d.bw (oB x) x.hs 224 4 = true := ConLecheX86.Prove.F9.BasisNames.hit_of_nz hres1 hz
            refine bn_tail hP (fun _ h => Or.inl h) hF hB hblk gH_basis.2.1 (by decide) ?_
              (by rw [← hspb]; exact hneed) hspb (by rw [← hspb]; exact hal) rfl hsaved hkept h14 h15 h14' h15' hbb
              (by show s.regs.r14.toBitVec + 9088#64 = _; rw [h14]; try rfl) rfl hrB hr1112_0 hrBk hrH0 hr56_0
              (by rw [← hspb]; exact hsa) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
              (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (entails_refl _) (entails_refl _)
              (fun m hm => by rw [hspb] at hm; exact Satisfies.mono (by simp only [Core]; xent) hm)
            rw [ConLecheX86.Prove.F9.BasisNames.bnM_ind ht]
            simp only [hn1, hh, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
      ·
        rename_i hz
        have hh : BasisHitAt.hitM x.d.bw (oB x) x.hs 128 3 = true := ConLecheX86.Prove.F9.BasisNames.hit_of_nz hres1 hz
        refine bn_tail hP (fun _ h => Or.inl h) hF hB hblk gH_basis.1 (by decide) ?_
          (by rw [← hspb]; exact hneed) hspb (by rw [← hspb]; exact hal) rfl hsaved hkept h14 h15 h14' h15' hbb
          (by show s.regs.r14.toBitVec + 8704#64 = _; rw [h14]; try rfl) rfl hrB hr1112_0 hrBk hrH0 hr56_0
          (by rw [← hspb]; exact hsa) (v1 := s.regs.rbx.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.r12.toBitVec) (v4 := s.regs.r13.toBitVec) (entails_refl _) (entails_refl _)
          (fun m hm => by rw [hspb] at hm; exact Satisfies.mono (by simp only [Core]; xent) hm)
        rw [ConLecheX86.Prove.F9.BasisNames.bnM_ind ht]
        simp only [ hh, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k)
    (hR : BasisReserved.basisReservedC.Meets 0 (Kraken.Labels.label! "basis_reserved"))
    (x : BArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region ((exh basisNamesC).Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hfr, hal, h14', h15', hdf, hkept, h14, hF, hneed, hbx, hbp, hle, h12, hpro, hans, hbnd, hrBk, hrH,
    hrS, hwS⟩ := hpre
  have hlen : x.hs.length = 4096 := hF.pins.1
  have hn18 := nTot_lt x.d.bw (oB x)
  simp only [LoopMem, Core]
  xstep 3
  rotate_left
  ·
    rename_i hne
    simp only [beq_eq_false_iff_ne, ne_eq] at hne
    have hlt : s.regs.r13.toBitVec.toNat < nTot x.d.bw (oB x) := by
      have := ne_ofNat (by lia) hne; lia
    have hb := hbnd _ hlt
    have a12 : RdOK s.regs.r12.toBitVec 32 := by rw [h12]; exact hrBk.sub _ _ (by lia)
    refine ConLecheX86.Prove.F9.BasisNames.wpS_rdl (a := x.d.bb) (ws := x.d.bw) (j := memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat + 1)
      (ea := s.regs.r12.toBitVec + 8#64) (by xent)
      (by lia) (by rw [h12, BasisHitAt.addr_lo]) (fun hrn => ?_)
    xrun hk
    xcallHe hR with ({ S := x.S, hs := x.hs } : BasisReserved.Args) (frame := Fl)
    case hd => lia
    case hmem =>
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub8, memRegion_zero]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨h14, show 16 ≤ x.hs.length by lia⟩
    case hacc => exact hrH
    case hstk =>
      rw [X86WP.get64_rsp, ConLecheX86.Prove.F9.BasisNames.sub8]
      exact ConLecheX86.Prove.F9.BasisNames.stk0 (hwS.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s'' hres
      obtain ⟨hres1, -⟩ := hres
      simp only [ConLecheX86.Prove.F9.BasisNames.ce_rdi, ConLecheX86.Prove.F9.BasisNames.ac_rax, ConLecheX86.Prove.F9.BasisNames.sw3] at hres1
      simp only [BasisReserved.basisReservedC, X86WP.get64_rsp]
      rw [ConLecheX86.Prove.F9.BasisNames.sub8, memRegion_zero]
      xstep 4
      rotate_left 2
      ·
        rename_i hz hge
        have hnr : NotRes x s.regs.r13.toBitVec.toNat = true := by
          have := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz; simp only [NotRes, this, Bool.not_false]
        rw [hbp, ult_ofNat _ (by have := ConLecheX86.Prove.F9.BlkMember.nTC_lt x.d.bw (oB x); lia)] at hge
        simp only [decide_eq_false_iff_not, Nat.not_lt] at hge
        refine ConLecheX86.Prove.F9.BasisNames.wpS_rdh (a := x.d.bb) (ws := x.d.bw) (j := memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat + 2)
          (ea := s.regs.r12.toBitVec + 20#64) (by xent) (by lia) (by rw [h12, ConLecheX86.Prove.F9.BlkMember.addr_hi])
          (fun hrr => ?_)
        xrun hk
        have hi1 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        xcut .loop
        · show LoopPre x t _
          unfold LoopPre
          refine ⟨hfr, hal, h14', h15', rfl, hkept, h14, hF, hneed, hbx, hbp, ?_, ?_, ?_, hans, hbnd, hrBk, hrH,
            hrS, hwS⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat ≤ _; rw [hi1]; lia
          · show BitVec.setWidth 64
                (BitVec.setWidth 32 (x.d.bw.getD (memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat + 2) 0#64 >>> 32)) <<< 4 +
                s.regs.r12.toBitVec + 32#64 =
              x.d.bb + BitVec.ofNat 64 (8 * memW x.d.bw (oB x) (s.regs.r13.toBitVec + 1#64).toNat)
            rw [hi1, h12]
            simp only [memW, hge, ↓reduceIte]
            generalize x.d.bw.getD (memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat + 2) 0#64 = w
            generalize memW x.d.bw (oB x) s.regs.r13.toBitVec.toNat = mi
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
              BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.reducePow]
            have := w.isLt
            lia
          · show ∀ j, j < (s.regs.r13.toBitVec + 1#64).toNat → NotRes x j = true
            rw [hi1]; intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
            · exact hpro j h
            · rw [h]; exact hnr
        · simp only [LoopMem, Core]
          exact Satisfies.mono (by xent) hm
        · show nTot x.d.bw (oB x) - (s.regs.r13.toBitVec + 1#64).toNat <
            nTot x.d.bw (oB x) - s.regs.r13.toBitVec.toNat
          rw [hi1]; lia
      ·
        rename_i hz
        have hc := ConLecheX86.Prove.F9.BasisNames.hit_of_nz hres1 hz
        xrun hk
        xend
        refine bn_retL hfr hF (by lia) rfl rfl ⟨rfl, rfl, rfl, rfl, h14', h15'⟩ hkept ?_ ?_ hm
        · show (0#64 : BitVec 64) = _
          rw [hans]
          have hf : (List.range (nTot x.d.bw (oB x))).all (NotRes x) = false := by
            rw [Bool.eq_false_iff]; intro h
            rw [List.all_eq_true] at h
            have := h _ (List.mem_range.2 hlt)
            simp only [NotRes, hc, Bool.not_true, Bool.false_eq_true] at this
          rw [hf]; rfl
        · simp only [Core]; xent
      ·
        rename_i hz hlt2
        xrun hk
        have hnr : NotRes x s.regs.r13.toBitVec.toNat = true := by
          have := ConLecheX86.Prove.F9.BasisNames.nohit_of_z hres1 hz; simp only [NotRes, this, Bool.not_false]
        rw [hbp, ult_ofNat _ (by have := ConLecheX86.Prove.F9.BlkMember.nTC_lt x.d.bw (oB x); lia)] at hlt2
        simp only [decide_eq_true_eq] at hlt2
        have hi1 : (s.regs.r13.toBitVec + 1#64).toNat = s.regs.r13.toBitVec.toNat + 1 := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        xcut .loop
        · show LoopPre x t _
          unfold LoopPre
          refine ⟨hfr, hal, h14', h15', rfl, hkept, h14, hF, hneed, hbx, hbp, ?_, ?_, ?_, hans, hbnd, hrBk, hrH,
            hrS, hwS⟩
          · show (s.regs.r13.toBitVec + 1#64).toNat ≤ _; rw [hi1]; lia
          · show s.regs.r12.toBitVec + 32#64 =
              x.d.bb + BitVec.ofNat 64 (8 * memW x.d.bw (oB x) (s.regs.r13.toBitVec + 1#64).toNat)
            rw [hi1, h12, BitVec.add_assoc]
            congr 1
            have hnot : ¬ nTC x.d.bw (oB x) ≤ s.regs.r13.toBitVec.toNat := by lia
            simp only [memW, hnot, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            lia
          · show ∀ j, j < (s.regs.r13.toBitVec + 1#64).toNat → NotRes x j = true
            rw [hi1]; intro j hj
            rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
            · exact hpro j h
            · rw [h]; exact hnr
        · simp only [LoopMem, Core]
          exact Satisfies.mono (by xent) hm
        · show nTot x.d.bw (oB x) - (s.regs.r13.toBitVec + 1#64).toNat <
            nTot x.d.bw (oB x) - s.regs.r13.toBitVec.toNat
          rw [hi1]; lia
  ·
    rename_i heq
    have he := eq_ofNat (by lia) heq
    refine bn_yes hk (fun _ h => Or.inl h) (s := t)
      (C5 := (t.regs.rsp.toBitVec - 40#64) ↦₆₄ BitVec.ofNat 64 (nTot x.d.bw (oB x)))
      (C6 := memRegion (t.regs.rsp.toBitVec - 48#64) 8)
      (by obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ConLecheX86.Prove.F9.BasisNames.loop_addrs hfr
          rw [a1, a2, a3, a4, a5, a6, a7]; simp only [Core]; xent)
      (pointsTo64_memRegion _ _) (entails_refl _) hF (by lia) hfr
      (by show RdOK (s.regs.rsp.toBitVec + 8#64) 40; exact hrS.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) hdf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h14' h15' hkept ?_
    rw [hans]
    have hall : (List.range (nTot x.d.bw (oB x))).all (NotRes x) = true := by
      rw [List.all_eq_true]; intro j hj; exact hpro j (by rw [List.mem_range] at hj; lia)
    exact hall

/-! ## The theorems -/

/-- **`basis_names_ok`'s code meets the X form of its contract**, relative to its three callees' contracts. -/
theorem basisNames_meets_code {k : Nat} (hk : XInfixAt ConLecheX86.Prove.F9.BasisNames.code k)
    (hH : hitW.Meets 0 (Kraken.Labels.label! "basis_hit_at"))
    (hR : BasisReserved.basisReservedC.Meets 0 (Kraken.Labels.label! "basis_reserved"))
    (hP : (exh ConLecheX86.F2.Prove.F9.PinList.pinListC).Meets 0 (Kraken.Labels.label! "pin_list_ok")) :
    (exh basisNamesC).Meets 0 (Kraken.Labels.label! "basis_names_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk hH hR hP x R ra t | .loop => r_loop hk hR x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

end Main

end ConLecheX86.F2.Prove.F9.BasisNames
