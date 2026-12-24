import ConLecheX86.F2.Prove.F11.Iota.RecOfSeg
import ConLecheX86.F2.Prove.F11.Iota.PartsAtForms
import ConLecheX86.F2.Prove.F11.Iota.RecOfNoneRun
import ConLecheX86.F2.Prove.F11.Iota.RecOfRecBytes
import ConLecheX86.F2.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.AbsSorts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.RecOfBase
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafCall
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.SpineC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DreadSlotsCuts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.Iota.PartMotPre
import ConLecheX86.F2.Prove.F11.Iota.RecOfNone3
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11 (IArgs ibC ibWC IGeom IAt TierI)
open ConLecheX86.Prove.F11 (ISig IbRoom IbRoomOK IbRoomAcc ibAllocC round8)
open ConLecheX86.F2.Prove.F5.Spine (spineLenC2 spineFillC2)
open ConLecheX86.F2.Prove.F11.Iota.RecOfC
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc CRecOK KindAt CRecAt)

namespace ConLecheX86.F2.Prove.F11.Iota.RecOfE
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.RecOf
open_if_ns ConLecheX86.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota.RecOfM
open_if_ns ConLecheX86.F2.Prove.F11.Iota

variable [XHost] (T : TierI)

/-! ## The fresh room of a record, in the pieces its words are written through -/

omit [XHost] in
theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
/-- `rdi` at a callee's entry, on the state itself. -/
theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

omit [XHost] in
theorem mr_at (b : BitVec 64) (o i j n o' : Nat) (hn : i + j = n) (ho : o + i = o') (h : n ≤ 2 ^ 64) :
    memRegion (b + BitVec.ofNat 64 o) n =
      memRegion (b + BitVec.ofNat 64 o) i ∗ memRegion (b + BitVec.ofNat 64 o') j := by
  subst hn ho
  rw [memRegion_split _ i j h, BitVec.add_assoc, BitVec.ofNat_add]

omit [XHost] in
/-- The seven words of the `IotaRec` record, as `ib_alloc` hands them out. -/
theorem rec56 (b : BitVec 64) : memRegion b 56 =
    memRegion b 8 ∗ memRegion (b + 8#64) 8 ∗ memRegion (b + 16#64) 8 ∗ memRegion (b + 24#64) 8 ∗
      memRegion (b + 32#64) 8 ∗ memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 8 := by
  rw [show memRegion b 56 = memRegion b (8 + 48) from rfl, memRegion_split b 8 48 (by decide),
    mr_at b 8 8 40 48 16 rfl rfl (by decide), mr_at b 16 8 32 40 24 rfl rfl (by decide),
    mr_at b 24 8 24 32 32 rfl rfl (by decide), mr_at b 32 8 16 24 40 rfl rfl (by decide),
    mr_at b 40 8 8 16 48 rfl rfl (by decide)]

section Staging

variable {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}

/-- A u32 field of a word list, with the loaded value given as the model's number. -/
theorem wpS_rdu_or {P F1 F2 : SepProp} {b1 b2 ea : BitVec 64} {ws1 ws2 : List (BitVec 64)} {off1 off2 : Nat}
    {v : BitVec 32} (h1 : P ⊢ (b1 ↦₆₄* ws1) ∗ F1) (h2 : P ⊢ (b2 ↦₆₄* ws2) ∗ F2)
    (hor : ((ea - b1).toNat = off1 ∧ off1 % 4 = 0 ∧ off1 / 8 < ws1.length ∧
              ((ws1.getD (off1 / 8) 0#64) >>> (8 * (off1 % 8))).setWidth 32 = v) ∨
           ((ea - b2).toNat = off2 ∧ off2 % 4 = 0 ∧ off2 / 8 < ws2.length ∧
              ((ws2.getD (off2 / 8) 0#64) >>> (8 * (off2 % 8))).setWidth 32 = v))
    (kk : X86WP.MemRd (SepProp.Satisfies P) ea .W32 v → X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := by
  refine kk ?_
  rcases hor with ⟨a1, a2, a3, rfl⟩ | ⟨a1, a2, a3, rfl⟩
  · exact rd_u32' h1 a1 a2 a3
  · exact rd_u32' h2 a1 a2 a3

/-- A read's fact, put before the next step: the step takes it, where the search would try every cell of the memory. -/
theorem wpS_rd {P : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} (h : X86WP.MemRd (SepProp.Satisfies P) ea w v)
    (kk : X86WP.MemRd (SepProp.Satisfies P) ea w v → X86WP.wpS p Q E s (SepProp.Satisfies P)) :
    X86WP.wpS p Q E s (SepProp.Satisfies P) := kk h

end Staging

theorem none_ret {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k) {G : MachineState → Prop}
    {P F : SepProp} {sp rt w : BitVec 64} {ra : Int64} {bx bp x12 x13 : UInt64}
    {a0 a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12 a13 r14 r15 : UInt64} {z : RegZmms} {st : StatusFlags} {df : Bool} {dm : DataMem}
    (hsr : RdOK (sp - 72#64) 80) (hw : WrOK (r14.toBitVec + 944#64) 8)
    (hP : P ⊢ (((r14.toBitVec + 944#64) ↦₆₄ w) ∗ ((sp - 72#64) ↦₆₄ rt) ∗ ((sp - 32#64) ↦₆₄ x13.toBitVec) ∗
      ((sp - 24#64) ↦₆₄ x12.toBitVec) ∗ ((sp - 16#64) ↦₆₄ bp.toBitVec) ∗ ((sp - 8#64) ↦₆₄ bx.toBitVec) ∗ (sp ↦₆₄ ra.toBitVec)) ∗ F)
    (h : ∀ st' : StatusFlags, ExitS (fun a s' => Runs a s' G) ra
      { regs := { rax := ⟨0#64⟩, rbx := bx, rcx := a2, rdx := a3, rsi := a4, rdi := a5, rsp := ⟨sp + 8#64⟩, rbp := bp,
                  r8 := a8, r9 := a9, r10 := a10, r11 := a11, r12 := x12, r13 := x13, r14 := r14, r15 := r15 },
        zmms := z, status := st', df := df, dmem := dm }
      (SepProp.Satisfies ((((r14.toBitVec + 944#64) ↦₆₄ rt) ∗ ((sp - 72#64) ↦₆₄ rt) ∗ ((sp - 32#64) ↦₆₄ x13.toBitVec) ∗
        ((sp - 24#64) ↦₆₄ x12.toBitVec) ∗ ((sp - 16#64) ↦₆₄ bp.toBitVec) ∗ ((sp - 8#64) ↦₆₄ bx.toBitVec) ∗ (sp ↦₆₄ ra.toBitVec)) ∗ F))) :
    ExitS (fun a s' => Runs a s' G) (Kraken.Labels.label! "ib_iota_rec_of__none")
      { regs := { rax := a0, rbx := a1, rcx := a2, rdx := a3, rsi := a4, rdi := a5, rsp := ⟨sp - 72#64⟩, rbp := a7,
                  r8 := a8, r9 := a9, r10 := a10, r11 := a11, r12 := a12, r13 := a13, r14 := r14, r15 := r15 },
        zmms := z, status := st, df := df, dmem := dm }
      (SepProp.Satisfies P) := by
  suffices h2 : ExitS (fun a s' => Runs a s' G) (Kraken.Labels.label! "ib_iota_rec_of__none")
      { regs := { rax := a0, rbx := a1, rcx := a2, rdx := a3, rsi := a4, rdi := a5, rsp := ⟨sp - 72#64⟩, rbp := a7,
                  r8 := a8, r9 := a9, r10 := a10, r11 := a11, r12 := a12, r13 := a13, r14 := r14, r15 := r15 },
        zmms := z, status := st, df := df, dmem := dm }
      (SepProp.Satisfies ((((r14.toBitVec + 944#64) ↦₆₄ w) ∗ ((sp - 72#64) ↦₆₄ rt) ∗ ((sp - 32#64) ↦₆₄ x13.toBitVec) ∗
        ((sp - 24#64) ↦₆₄ x12.toBitVec) ∗ ((sp - 16#64) ↦₆₄ bp.toBitVec) ∗ ((sp - 8#64) ↦₆₄ bx.toBitVec) ∗ (sp ↦₆₄ ra.toBitVec)) ∗ F)) from
    fun m hm => h2 m (SepProp.Satisfies.mono hP hm)
  xrun hk
  exact fun m hm => h _ m (by xsep hm)

open ConLecheX86.F2.Prove.F11.Iota.IotaRecOf in
theorem nidx_at {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k) : XInfixAt b1 (k + b0.length) :=
  X86WP.infix_append_left (X86WP.infix_append_right
    (show XInfixAt (b0 ++ (b1 ++ (b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7))) k from hk))

omit [XHost] in
/-- A 32-bit field of a word as the load leaves it (`fld w lo 32` for `lo` the shift). -/
theorem u32_of_fld {w : BitVec 64} {lo x : Nat} (h : fld w lo 32 = x) :
    (w >>> lo).setWidth 32 = BitVec.ofNat 32 x := by
  have hx : w.toNat / 2 ^ lo % 2 ^ 32 = x := h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  generalize w.toNat / 2 ^ lo = y at hx
  lia

omit [XHost] in
/-- Two sides of a split that leave one and the same goal: `G` is read off the first side and proved once. It stands behind `Unit`, so that no search among the hypotheses takes it for the
goal of that moment. -/
theorem join_goal {X G : Prop} (f : (Unit → G) → X) (g : G) : X := f fun _ => g

/-- **A u32 field of the CREC at word `o`**, in the form `wpS_rdu_or` asks for: the address's offset from the
word list's base, its alignment, that the word is inside the list, and the loaded half as the model's number. -/
theorem crec_cell {ws : List (BitVec 64)} {lim o : Nat} {ci : CInfoH} {base c : BitVec 64} {d x : Nat}
    (wi lo : Nat) (hwi : d / 8 = wi) (hlo : 8 * (d % 8) = lo)
    (hok : CRecOK ws lim o ci) (hlim : lim ≤ ws.length) (hgeo : base.toNat + 8 * ws.length ≤ 2 ^ 64)
    (hc : c = base + BitVec.ofNat 64 (8 * o)) (hd : d % 4 = 0) (hd8 : d < 48)
    (hfld : fld (ws.getD (o + wi) 0) lo 32 = x) :
    (c + BitVec.ofNat 64 d - base).toNat = 8 * o + d ∧ (8 * o + d) % 4 = 0 ∧
      (8 * o + d) / 8 < ws.length ∧
      ((ws.getD ((8 * o + d) / 8) 0#64) >>> (8 * ((8 * o + d) % 8))).setWidth 32 = BitVec.ofNat 32 x := by
  subst hwi hlo
  have ho6 : o + 6 ≤ lim := hok.1
  have hlen : o + 6 ≤ ws.length := by lia
  refine ⟨?_, by lia, by lia, ?_⟩
  · subst hc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
    lia
  · rw [show (8 * o + d) / 8 = o + d / 8 by lia, show (8 * o + d) % 8 = d % 8 by lia]
    exact u32_of_fld hfld

section Region

variable (L : F2.Prove.F11.Leaf.EnvLink T.V) (nd nd1 : Nat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The entry region** of `ib_iota_rec_of`. -/
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.Iota.IotaRecOf.code k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hsl : spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmf : (minorsFromC T 0).Meets 0 (Kraken.Labels.label! "ib_minors_from"))
    (hsp : (PA.stripPisKW T nd1).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (h64 : 64 ≤ nd) (hnd1 : nd1 ≤ nd)
    (a : IArgs T IR) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 T L nd a R ra t).Region ((iotaRecOfC T L nd).Outcome 0 a R ra t) .entry := by
  xenter hk
  obtain ⟨hrsp, hsaved, hdf, hkept, hal16, hargs, hacc⟩ := hpre
  obtain ⟨⟨h14, h15, hdi, hrep, hφt, hlim, hneed, hroom⟩, hw⟩ := id hargs
  obtain ⟨hka, hra, -, harea⟩ := id hacc
  have hlive : LiveE a.σ.store a.a.ci.cv.type := hw.2.2.2
  have hneed' : a.lo.toNat + (80 + nd) ≤ s.regs.rsp.toBitVec.toNat := hneed
  have h72 : a.lo.toNat + 72 ≤ s.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) h72
  have hw944 : WrOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact hra.2.1
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := RdOK.of_wr hw944
  rw [show (iotaRecOfC T L nd).pre a t.noMem = ConLecheX86.F2.Prove.F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗
    IbRoom a.S a.rb a.rt a.rl ∗ (emp ∗ emp) ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat) from rfl]
  rw [← hrsp, frame9 h72]
  simp only [IbRoom, emp_sepConj]
  rw [← h14]
  xrun hk
  have hs72 : (s.regs.rsp.toBitVec - 72#64).toNat = s.regs.rsp.toBitVec.toNat - 72 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hs80 : (s.regs.rsp.toBitVec - BitVec.ofNat 64 80).toNat = s.regs.rsp.toBitVec.toNat - 80 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo72 : s.regs.rsp.toBitVec - 72#64 -
      BitVec.ofNat 64 ((s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat) = a.lo := by
    apply BitVec.eq_of_toNat_eq
    have := a.lo.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hs72]; lia
  xcallRe hal with (⟨a.rb, a.rt, a.rl⟩ : AllocArgs)
  case room => exact (s.regs.rsp.toBitVec - 72#64).toNat - a.lo.toNat
  case hroom => lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, ce_r14, IbRoom]
    rw [hlo72]
    xent
  case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hargs => exact hroom
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14, h14]; exact hra
  case hstk =>
    have hg := (harea.below (n := 80) (by lia)).guard (slack := 0) (by rw [hs80]; lia)
    simp only [Reg64s.get64]
    rwa [show s.regs.rsp.toBitVec - 72#64 - 8 = s.regs.rsp.toBitVec - BitVec.ofNat 64 80 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl ?_)
    refine ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg ?_ ?_ hkept ?_
    · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
    · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
    · simp only [← sepConj_assoc] at hm'
      exact any_frame hm'
  case hret =>
    intro s1 hres1
    have hrax1 : s1.regs.rax.toBitVec = a.rt := hres1.1
    have hr56 : round8 56 = 56 := by decide
    refine wpS_pure' (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hp1 => ?_)
    simp only [ibAllocC, ce_r14, ce_rdi, Reg64s.get64, IbRoom] at hp1 ⊢
    have hr56' : round8 (56#64).toNat = 56 := by decide
    rw [hr56', rec56 a.rt, hlo72]
    have hdi' : s.regs.rdi.toBitVec = a.a.c := hdi
    rw [hdi']
    obtain ⟨cvF2, mI, rP, isK, rulesF2, hci⟩ := hw.2.1
    obtain ⟨rb0, o, hco⟩ := hw.1
    have herep := L.ok a.fe a.σ.store a.x.img a.x.env hrep.2.2.1
    have heacc := L.acc a.S a.B a.x.env hka.2.2.1
    rw [hci] at hco
    simp only [ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells]
    have hrdc : ∀ d : Nat, d + 4 ≤ 48 → RdOK (a.a.c + BitVec.ofNat 64 d) 4 := by
      intro d hd
      rcases hco with ⟨hc, -, hok⟩ | ⟨hc, -, hok⟩
      · have ho6 : o + 6 ≤ (L.img a.x.env).et := hok.1
        have hlen : o + 6 ≤ (L.img a.x.env).ews.length := Nat.le_trans ho6 herep.et_le
        have hgeo := herep.eb_geom.2
        refine RdOK.within_wr heacc.1 ?_
        rw [hc, BitVec.add_assoc, ← BitVec.ofNat_add, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        lia
      · have ho6 : o + 6 ≤ (L.img a.x.env).rt := hok.1
        have hlen : o + 6 ≤ (L.img a.x.env).rws.length := Nat.le_trans ho6 herep.rt_le
        have hgeo := herep.rb_geom.2
        refine RdOK.within_wr heacc.2.2.2 ?_
        rw [hc, BitVec.add_assoc, ← BitVec.ofNat_add, X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        lia
    have hrd16a : RdOK (a.a.c + 16#64) 4 := hrdc 16 (by decide)
    have hrd24a : RdOK (a.a.c + 24#64) 4 := hrdc 24 (by decide)
    have hrd28a : RdOK (a.a.c + 28#64) 4 := hrdc 28 (by decide)
    refine wpS_rdu_or (ea := a.a.c + 28#64) (v := BitVec.ofNat 32 rP)
      (off1 := 8 * o + 28) (off2 := 8 * o + 28)
      (b1 := (L.img a.x.env).eb) (ws1 := (L.img a.x.env).ews)
      (b2 := (L.img a.x.env).rb) (ws2 := (L.img a.x.env).rws) (by xent) (by xent) ?hor28 (fun hrd28 => ?_)
    case hor28 =>
      rcases hco with ⟨hc, -, hok⟩ | ⟨hc, -, hok⟩
      · exact Or.inl (crec_cell 3 32 (by decide) (by decide) hok herep.et_le (by have := herep.eb_geom.2; lia) hc
          (by decide) (by decide) hok.2.2.2.2.2.2.2.1)
      · exact Or.inr (crec_cell 3 32 (by decide) (by decide) hok herep.rt_le (by have := herep.rb_geom.2; lia) hc
          (by decide) (by decide) hok.2.2.2.2.2.2.2.1)
    refine wpS_rdu_or (ea := a.a.c + 24#64) (v := BitVec.ofNat 32 mI)
      (off1 := 8 * o + 24) (off2 := 8 * o + 24)
      (b1 := (L.img a.x.env).eb) (ws1 := (L.img a.x.env).ews)
      (b2 := (L.img a.x.env).rb) (ws2 := (L.img a.x.env).rws) (by xent) (by xent) ?hor24 (fun hrd24 => ?_)
    case hor24 =>
      rcases hco with ⟨hc, -, hok⟩ | ⟨hc, -, hok⟩
      · exact Or.inl (crec_cell 3 0 (by decide) (by decide) hok herep.et_le (by have := herep.eb_geom.2; lia) hc
          (by decide) (by decide) hok.2.2.2.2.2.2.1)
      · exact Or.inr (crec_cell 3 0 (by decide) (by decide) hok herep.rt_le (by have := herep.rb_geom.2; lia) hc
          (by decide) (by decide) hok.2.2.2.2.2.2.1)
    have hraxI : s1.regs.rax = ⟨a.rt⟩ := by rw [← hrax1]
    have h56 : 56 ≤ a.rl.toNat - a.rt.toNat := by
      have h := hp1.1
      rw [show (56#64 : BitVec 64).toNat = 56 from by decide] at h
      exact h
    have e56a : (a.rt + 56#64).toNat = a.rt.toNat + 56 := by
      have := a.rl.isLt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
    have hwr8 : WrOK (a.rt + 8#64) 8 := by
      refine hra.2.2.2.within ?_
      have e : (a.rt + 8#64 - a.rt).toNat = 8 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e]; lia
    have h32 : mI < 2 ^ 32 ∧ rP < 2 ^ 32 ∧ cvF2.type < 2 ^ 32 := by
      rcases hco with ⟨-, -, hok⟩ | ⟨-, -, hok⟩ <;>
        (obtain ⟨-, -, -, ht, hki⟩ := hok
         obtain ⟨-, -, hmi, hrp, -, -⟩ := hki
         exact ⟨by rw [← hmi]; exact Nat.mod_lt _ (by decide),
           by rw [← hrp]; exact Nat.mod_lt _ (by decide),
           by have h2 : (CInfoH.recInfo cvF2 mI rP isK rulesF2).cv.type < 2 ^ 32 := by
                rw [← ht]; exact Nat.mod_lt _ (by decide)
              exact h2⟩)
    apply join_goal
    · intro key
      xrun hk stops ["ib_iota_rec_of__nidx"]
      all_goals
        first
          | (have hult : (BitVec.setWidth 64 (BitVec.ofNat 32 mI)).ult
                (BitVec.setWidth 64 (BitVec.ofNat 32 rP)) = false := by with_reducible assumption
             rw [show BitVec.setWidth 64 (BitVec.ofNat 32 mI) - BitVec.setWidth 64 (BitVec.ofNat 32 rP)
                   = BitVec.ofNat 64 (mI - rP) from by
               simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth,
                 BitVec.toNat_ofNat] at hult
               apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
               have := h32.1; have := h32.2.1
               lia])
          | (have hult : (BitVec.setWidth 64 (BitVec.ofNat 32 mI)).ult
                (BitVec.setWidth 64 (BitVec.ofNat 32 rP)) = true := by with_reducible assumption
             rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (mI - rP) from by
               simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hult
               apply BitVec.eq_of_toNat_eq
               simp only [BitVec.toNat_ofNat]
               have := h32.1; have := h32.2.1
               lia])
      · generalize Flags.sub _ _ = st
        revert st
        exact key ()
      · generalize Flags.logic _ _ = st
        revert st
        exact key ()
    intro st
    all_goals
      (rw [hraxI]
       refine X86WP.Loop.exit_goto_at (nidx_at hk) (X86WP.Loop.label_head (nidx_at hk) rfl) rfl ?_
       xstep 3
       refine wpS_rdu_or (ea := a.a.c + 16#64) (v := BitVec.ofNat 32 cvF2.type)
         (off1 := 8 * o + 16) (off2 := 8 * o + 16)
         (b1 := (L.img a.x.env).eb) (ws1 := (L.img a.x.env).ews)
         (b2 := (L.img a.x.env).rb) (ws2 := (L.img a.x.env).rws) (by xent) (by xent) ?hor16
         (fun hrd16 => ?_)
       case hor16 =>
         rcases hco with ⟨hc, -, hok⟩ | ⟨hc, -, hok⟩
         · exact Or.inl (crec_cell 2 0 (by decide) (by decide) hok herep.et_le
             (by have := herep.eb_geom.2; lia) hc
             (by decide) (by decide) hok.2.2.2.1)
         · exact Or.inr (crec_cell 2 0 (by decide) (by decide) hok herep.rt_le
             (by have := herep.rb_geom.2; lia) hc
             (by decide) (by decide) hok.2.2.2.1)
       xrun hk
       have hlive' : LiveE a.σ.store cvF2.type := by rw [hci] at hlive; exact hlive
       refine F2.Prove.F11.wpS_callKW _ (F := ?F1) (by xtgt) hsp
         (⟨a.S, a.B, a.fe, a.x, a.σ, a.φ, a.lo, a.lim, a.rb, a.rt + 56#64, a.rl,
           ⟨rP, cvF2.type⟩⟩ : IArgs T PA.SpA)
         ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
         ?hret ?hend
       case hw => trivial
       case hmem =>
         simp only [IAt, PA.stripPisKW, ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, IbRoom, emp_sepConj, sepConj_emp]
         rw [← h14]
         xent
       case h14 => exact h14
       case h15 => exact h15
       case hregs =>
         refine ⟨?_, ?_, hlive'⟩
         · show (BitVec.setWidth 64 (BitVec.ofNat 32 rP)).toNat = rP
           rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
           have := h32.2.1; lia
         · show (BitVec.setWidth 64 (BitVec.ofNat 32 cvF2.type)).toNat = cvF2.type
           have hlt : cvF2.type < 2 ^ 32 := h32.2.2
           rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
             Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
       case hrep => exact hrep
       case htop => exact hφt
       case hlo => exact hlim
       case hneed =>
         show a.lo.toNat + nd1 + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat
         rw [hs72]; lia
       case hroom =>
         have hle1 := hroom.le1; have hle2 := hroom.le2; have hat := hroom.al_top
         have hrl := a.rl.isLt
         have e : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
         exact ⟨by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), hroom.al_lim⟩
       case hacc => exact hka
       case hracc =>
         have hle2 := hroom.le2
         have hrl := a.rl.isLt
         have e : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
         exact room_acc_mono hra (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
       case hxacc => trivial
       case harea =>
         have hg := harea.below (n := 80) (by lia)
         rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
           at hg
       case hal => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
       case hdf => first | rfl | exact hdf
       case hend =>
         intro ra' a' s' hg' hm'
         refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
         · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
         · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
         · first
             | (simp only [← sepConj_assoc] at hm'; exact any_frame hm')
             | exact any_frame hm'
       case hret =>
         intro s2 v σ2 x2 φ2 rt2 hM2 hres2 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt2 hroom2 henv
         rcases v with _ | ⟨tys, b⟩
         ·
           have hrax0 := hres2.1
           simp only [bodyOr0] at hrax0
           have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
           have hmod : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) :
               AM RState (Option IotaRec)) a.σ = .ok (none, σ2) := by
             rw [hci]; exact iro_none1 (I := T.I) hI hM2
           have hs2 : s2.regs.rax.toBitVec = 0#64 :=
             BitVec.eq_of_toNat_eq (by first | exact hrax0 | simpa using hrax0)
           xstep 2
           all_goals (first | (rename_i hz; rw [hs2] at hz; simp at hz; done) | skip)
           all_goals
             (set_option maxRecDepth 8000 in
              simp only [IAt, IbRoom, emp_sepConj]
              rw [← h14]
              refine none_ret hk (sp := s.regs.rsp.toBitVec) (rt := a.rt) (w := rt2) (ra := ra) (bx := s.regs.rbx)
                (bp := s.regs.rbp) (x12 := s.regs.r12) (x13 := s.regs.r13) hsr hw944 (by xent) (fun st' => ?_)
              xend
              rw [h14] at hm
              simp only [sepConj_pure_left_comm] at hm
              obtain ⟨hpa, hm⟩ := RecOfNoneRun.sat_pure hm
              have hrl := a.rl.isLt
              have hle2 := hroom.le2
              have hlen : rt2.toNat - a.rt.toNat = 56 := by
                rw [hpa, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
              have hb8 := RecBytes.off8 s.regs.rsp.toBitVec
              have hb16 := RecBytes.off16 s.regs.rsp.toBitVec
              have hb24 := RecBytes.off24 s.regs.rsp.toBitVec
              have hb32 := RecBytes.off32 s.regs.rsp.toBitVec
              have hb40 := RecBytes.off40 s.regs.rsp.toBitVec
              have hb48 := RecBytes.off48 s.regs.rsp.toBitVec
              have hb56 := RecBytes.off56 s.regs.rsp.toBitVec
              have hb64 := RecBytes.off64 s.regs.rsp.toBitVec
              have hb72 := RecBytes.off72 s.regs.rsp.toBitVec
              refine RecOfNoneRun.iro_ret_none_rec T σ2 x2 φ2 rt2
                (((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 rP)) ∗
                  (⌜56 ≤ a.rl.toNat - a.rt.toNat ∧ True⌝ ∗
                    memRegion a.rt 8 ∗ memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗
                      memRegion (a.rt + 32#64) 8 ∗ memRegion (a.rt + 40#64) 8 ∗
                      memRegion (a.rt + 48#64) 8))
                (s.regs.rsp.toBitVec - 72#64)
                ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt)
                ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ a.a.c)
                (memRegion (s.regs.rsp.toBitVec - 56#64) 8)
                (memRegion (s.regs.rsp.toBitVec - 48#64) 8)
                (memRegion (s.regs.rsp.toBitVec - 40#64) 8)
                ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec)
                ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec)
                ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec)
                ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)
                (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)
                (by rw [hrsp]) (by rw [← hrsp]; exact h72)
                (pointsTo64_memRegion _ _) (by rw [hb8]; exact pointsTo64_memRegion _ _)
                (by rw [hb16] <;> exact entails_refl _) (by rw [hb24] <;> exact entails_refl _)
                (by rw [hb32] <;> exact entails_refl _)
                (by rw [hb40]; exact pointsTo64_memRegion _ _)
                (by rw [hb48]; exact pointsTo64_memRegion _ _)
                (by rw [hb56]; exact pointsTo64_memRegion _ _)
                (by rw [hb64]; exact pointsTo64_memRegion _ _)
                (by rw [hb72]; exact pointsTo64_memRegion _ _)
                (by rw [hrsp]) (by first | rfl | exact hdf) rfl hsaved hkept hmod hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk
                henv hroom (by lia) hroom2.le2 ?_ ?_
              · rw [hlen, rec56, sepConj_pure_left_comm]
                refine pure_elim fun _ => ?_
                refine Entails.trans (sepConj_mono_left (pointsTo64_memRegion _ _)) ?_
                xent
              · show m ⊨ _
                xsep hm)
         ·
           have hraxb : s2.regs.rax.toBitVec.toNat = b := hres2.1
           have hlb := hres2.2.1
           have hwf2 : σ2.store.WF := hrep2.1.wf
           have hbpos : 1 ≤ b := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hwf2 hlb
           have hb32 : b < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf2 hlb
           simp only [IAt, IbRoom, emp_sepConj]
           rw [← h14]
           refine wpS_pure' RecBytes.float4 (fun hp1 => ?_)
           xstep 2
           rotate_left
           ·
             have hwr0 : WrOK a.rt 8 := by
               refine hra.2.2.2.within ?_
               have e : (a.rt - a.rt).toNat = 0 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
               rw [e]; lia
             xrun hk
             refine F2.Prove.F11.wpS_callKW _
               (F := a.rt ↦₆₄ s2.regs.rdx.toBitVec ∗
                 (⌜tys.length = rP ∧ s2.regs.rdx.toBitVec = a.rt + 56#64 ∧
                     rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * tys.length)⌝ ∗
                   IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                     memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                       (round8 (4 * tys.length) - 4 * tys.length)) ∗
                 (a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 rP) ∗
                 (⌜56 ≤ a.rl.toNat - a.rt.toNat ∧ True⌝ ∗
                     memRegion (a.rt + 16#64) 8 ∗
                       memRegion (a.rt + 24#64) 8 ∗
                         memRegion (a.rt + 32#64) 8 ∗
                           memRegion (a.rt + 40#64) 8 ∗ memRegion (a.rt + 48#64) 8) ∗
                 (s.regs.rsp.toBitVec - 64#64) ↦₆₄ a.a.c ∗
                   (s.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt ∗
                     (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
                       (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                         (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                           (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                             s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                               (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                                   memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
                                     memRegion (s.regs.rsp.toBitVec - 56#64) 8) ∗
                                 R)
               (by xtgt) hsp
               (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
                 ⟨mI - rP + 1, b⟩⟩ : IArgs T PA.SpA)
               ?hmem2 ?h14b ?h15b ?hregs2 ?hrep2' ?htop2 ?hlo2 ?hneed2 ?hroom2' ?hw2 ?hacc2 ?hracc2 ?hxacc2
               ?harea2 ?hal2 ?hdf2 ?hret2 ?hend2
             case hw2 => trivial
             case hmem2 =>
               simp only [IAt, PA.stripPisKW, ConLecheX86.F2.Prove.F7.KCells, L.cells, EnvCells, IbRoom, emp_sepConj, sepConj_emp]
               rw [← h14]
               xent
             case h14b => exact h14
             case h15b => exact h15
             case hregs2 =>
               refine ⟨?_, ?_, hlb⟩
               ·
                 show (BitVec.ofNat 64 (mI - rP) + 1#64).toNat = mI - rP + 1
                 have hmi : mI < 2 ^ 32 := h32.1
                 first
                   | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
                   | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia)
               ·
                 show (BitVec.setWidth 64 (BitVec.setWidth 32 s2.regs.rax.toBitVec)).toNat = b
                 have hb64 : b < 2 ^ 64 := Nat.lt_trans hb32 (by decide)
                 simp only [BitVec.toNat_setWidth, hraxb, Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hb64]
             case hrep2' => exact hrep2
             case htop2 => exact Nat.le_trans hφ2 hφt
             case hlo2 => exact hlim
             case hneed2 =>
               show a.lo.toNat + nd1 + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat
               rw [hs72]; lia
             case hroom2' => exact hroom2
             case hacc2 => exact hka2
             case hracc2 =>
               have hle2 := hroom2.le2
               have hrl := a.rl.isLt
               have e : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
               have h1 := hrt2
               exact room_acc_mono hra (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
             case hxacc2 => trivial
             case harea2 =>
               have hg := harea.below (n := 80) (by lia)
               rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80
                   = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hg
             case hal2 => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
             case hdf2 => first | rfl | exact hdf
             case hend2 =>
               intro ra' a' s' hg' hm'
               refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
               · rw [F7.callEntry_r14]; exact hsaved.2.2.2.2.1
               · rw [F7.callEntry_r15]; exact hsaved.2.2.2.2.2
               · first
                   | (simp only [← sepConj_assoc] at hm'; exact any_frame hm')
                   | exact any_frame hm'
             case hret2 =>
               intro s3 v3 σ3 x3 φ3 rt3 hM3 hres3 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt3 hroom3 henv3
               rcases v3 with _ | ⟨tys3, b3⟩
               ·
                 have hrax0 : s3.regs.rax.toBitVec.toNat = 0 := hres3.1
                 have hs3 : s3.regs.rax.toBitVec = 0#64 := by
                   apply BitVec.eq_of_toNat_eq
                   simp only [BitVec.toNat_ofNat]; lia
                 have hw64 : mI - rP + 1 < 2 ^ 64 := by have := h32.1; lia
                 have hge3 : a.rt.toNat ≤ rt3.toNat := by
                   have e1 : (a.rt + 56#64).toNat ≤ rt2.toNat := hrt2
                   have e2 : rt2.toNat ≤ rt3.toNat := hrt3
                   have e3 : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
                   lia
                 have hle3 : rt3.toNat ≤ a.rl.toNat := hroom3.le2
                 have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
                 have hmod : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) :
                     AM RState (Option IotaRec)) a.σ = .ok (none, σ3) := by
                   rw [hci]
                   exact iro_none2 (I := T.I) hI hM2 hw64 hM3
                 xstep 2
                 all_goals (first | (rename_i hz; rw [hs3] at hz; simp at hz; done) | skip)
                 all_goals
                   (set_option maxRecDepth 8000 in
                    simp only [IAt, IbRoom, emp_sepConj]
                    rw [← h14]
                    refine none_ret hk (sp := s.regs.rsp.toBitVec) (rt := a.rt) (w := rt3) (ra := ra) (bx := s.regs.rbx)
                      (bp := s.regs.rbp) (x12 := s.regs.r12) (x13 := s.regs.r13) hsr hw944 (by xent) (fun st' => ?_)
                    xend
                    rw [h14] at hm
                    simp only [sepConj_pure_left_comm] at hm
                    obtain ⟨hpa, hm⟩ := RecOfNoneRun.sat_pure hm
                    have hrl := a.rl.isLt
                    have hle2 := hroom.le2
                    have hb8 := RecBytes.off8 s.regs.rsp.toBitVec
                    have hb16 := RecBytes.off16 s.regs.rsp.toBitVec
                    have hb24 := RecBytes.off24 s.regs.rsp.toBitVec
                    have hb32' := RecBytes.off32 s.regs.rsp.toBitVec
                    have hb40 := RecBytes.off40 s.regs.rsp.toBitVec
                    have hb48 := RecBytes.off48 s.regs.rsp.toBitVec
                    have hb56 := RecBytes.off56 s.regs.rsp.toBitVec
                    have hb64 := RecBytes.off64 s.regs.rsp.toBitVec
                    have hb72 := RecBytes.off72 s.regs.rsp.toBitVec
                    refine RecOfNoneRun.iro_ret_none_rec T σ3 x3 φ3 rt3
                      ((a.rt ↦₆₄ s2.regs.rdx.toBitVec) ∗
                        (⌜tys.length = rP ∧ s2.regs.rdx.toBitVec = a.rt + 56#64 ∧
                             rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * tys.length)⌝ ∗
                          IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                            memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                              (round8 (4 * tys.length) - 4 * tys.length)) ∗
                        ((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 rP)) ∗
                        (⌜56 ≤ a.rl.toNat - a.rt.toNat ∧ True⌝ ∗
                          memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗
                            memRegion (a.rt + 32#64) 8 ∗ memRegion (a.rt + 40#64) 8 ∗
                              memRegion (a.rt + 48#64) 8))
                      (s.regs.rsp.toBitVec - 72#64)
                      ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt)
                      ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ a.a.c)
                      (memRegion (s.regs.rsp.toBitVec - 56#64) 8)
                      (memRegion (s.regs.rsp.toBitVec - 48#64) 8)
                      (memRegion (s.regs.rsp.toBitVec - 40#64) 8)
                      ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec)
                      ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec)
                      ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec)
                      ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)
                      (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)
                      (by rw [hrsp]) (by rw [← hrsp]; exact h72)
                      (pointsTo64_memRegion _ _) (by rw [hb8]; exact pointsTo64_memRegion _ _)
                      (by rw [hb16] <;> exact entails_refl _) (by rw [hb24] <;> exact entails_refl _)
                      (by rw [hb32'] <;> exact entails_refl _)
                      (by rw [hb40]; exact pointsTo64_memRegion _ _)
                      (by rw [hb48]; exact pointsTo64_memRegion _ _)
                      (by rw [hb56]; exact pointsTo64_memRegion _ _)
                      (by rw [hb64]; exact pointsTo64_memRegion _ _)
                      (by rw [hb72]; exact pointsTo64_memRegion _ _)
                      (by rw [hrsp]) (by first | rfl | exact hdf) rfl hsaved hkept hmod hrep3
                      (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3) hka3 (Store.Ext.trans hext2 hext3)
                      (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk) (henv3.trans henv) hroom
                      hge3 hle3 ?_ ?_
                    ·
                      have hu : (Leaf.u32s tys).length = tys.length := by simp [Leaf.u32s]
                      have hlen : rt3.toNat - a.rt.toNat = 56 + round8 (4 * tys.length) := by
                        have e3 : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
                        rw [hpa, hp1.2.2, e3]; lia
                      rw [hlen, ← ConLecheX86.Prove.F11.G2.AbsSorts.memRegion_join a.rt 56
                        (round8 (4 * tys.length)) (a.rt + 56#64) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia), rec56]
                      have hlb' : IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                          memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                            (round8 (4 * tys.length) - 4 * tys.length) ⊢
                          memRegion (a.rt + 56#64) (round8 (4 * tys.length)) := by
                        have h := RecBytes.list_bytes (a.rt + 56#64) (Leaf.u32s tys) (by rw [hu]; lia)
                        rwa [hu] at h
                      refine SepProp.entails_trans ?_ (sepConj_mono_right hlb')
                      refine SepProp.entails_trans RecBytes.drop2 ?_
                      xent
                    · show m ⊨ _
                      xsep hm)
               ·
                 have hraxb3 : s3.regs.rax.toBitVec.toNat = b3 := hres3.1
                 have hlb3 := hres3.2.1
                 have hwf3 : σ3.store.WF := hrep3.1.wf
                 have hbpos3 : 1 ≤ b3 := ConLecheX86.Prove.F11.G4.P2.LiveE.pos hwf3 hlb3
                 have hb323 : b3 < 2 ^ 32 := ConLecheX86.Prove.F7.LiveE.lt32 hwf3 hlb3
                 have hne3 : ¬ (s3.regs.rax.toBitVec = 0#64) := by
                   intro h0
                   have h1 : (1 : Nat) ≤ b3 := hbpos3
                   have h0' : b3 = 0 := by rw [← hraxb3, h0]; decide
                   rw [h0'] at h1
                   exact absurd h1 (by decide)
                 simp only [IAt, IbRoom, emp_sepConj]
                 rw [← h14]
                 first
                   | refine wpS_pure' RecBytes.float5 (fun hp3 => ?_)
                   | refine wpS_pure' RecBytes.float6 (fun hp3 => ?_)
                   | refine wpS_pure' RecBytes.float4 (fun hp3 => ?_)
                   | refine wpS_pure' RecBytes.float3 (fun hp3 => ?_)
                 xrun hk
                 all_goals
                   (first
                     | (exfalso
                        first
                          | (have hz : (s3.regs.rax.toBitVec == 0#64) = true := by with_reducible assumption
                             rw [beq_iff_eq] at hz
                             exact hne3 hz)
                          | (have hz : s3.regs.rax.toBitVec = 0#64 := by with_reducible assumption
                             exact hne3 hz))
                     | skip)
                 refine F2.Prove.F7.wpS_callSpineLen (V := T.V) (by xtgt) hsl
                   (⟨a.S, a.B, a.fe, x3, σ3, φ3, false, a.lo, a.lim, ()⟩ : KArgs T.V Unit)
                   x3 σ3 φ3 emp b3
                   (F := (s.regs.rsp.toBitVec - 64#64) ↦₆₄ s3.regs.rdx.toBitVec ∗
                     ((s.regs.r14.toBitVec + 936#64) ↦₆₄ a.rb ∗
                         (s.regs.r14.toBitVec + 944#64) ↦₆₄ rt3 ∗
                           (s.regs.r14.toBitVec + 952#64) ↦₆₄ a.rl ∗
                             memRegion rt3 (a.rl.toNat - rt3.toNat)) ∗
                       (⌜tys3.length = mI - rP + 1 ∧ s3.regs.rdx.toBitVec = rt2 ∧
                             rt3.toNat = rt2.toNat + round8 (4 * tys3.length)⌝ ∗
                           IbList rt2 (Leaf.u32s tys3) ∗
                             memRegion (rt2 + BitVec.ofNat 64 (4 * tys3.length))
                               (round8 (4 * tys3.length) - 4 * tys3.length)) ∗
                         a.rt ↦₆₄ s2.regs.rdx.toBitVec ∗
                           (⌜tys.length = rP ∧ s2.regs.rdx.toBitVec = a.rt + 56#64 ∧
                                 rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * tys.length)⌝ ∗
                               IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                                 memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                                   (round8 (4 * tys.length) - 4 * tys.length)) ∗
                             (a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 rP) ∗
                               (⌜56 ≤ a.rl.toNat - a.rt.toNat ∧ True⌝ ∗
                                   memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗
                                     memRegion (a.rt + 32#64) 8 ∗ memRegion (a.rt + 40#64) 8 ∗
                                       memRegion (a.rt + 48#64) 8) ∗
                                 (s.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt ∗
                                   (s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec ∗
                                     (s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec ∗
                                       (s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec ∗
                                         (s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec ∗
                                           s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗
                                             (memRegion (s.regs.rsp.toBitVec - 40#64) 8 ∗
                                                 memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗
                                                   memRegion (s.regs.rsp.toBitVec - 56#64) 8) ∗ R)
                   ?hmemS (by first | exact h14 | exact h14.symm) (by first | exact h15 | exact h15.symm)
                   ?hrdiS hlb3 hrep3 hka3 ?hareaS ?hlo8S
                   ?halS (by first | rfl | exact hdf) ?hretS
                 case hmemS =>
                   simp only [F2.Prove.F7.KAt, emp_sepConj, sepConj_emp]
                   rw [← h14]
                   xent
                 case hrdiS =>
                   show (BitVec.setWidth 64 (BitVec.setWidth 32 s3.regs.rax.toBitVec)).toNat = b3
                   have hb64 : b3 < 2 ^ 64 := Nat.lt_trans hb323 (by decide)
                   simp only [BitVec.toNat_setWidth, hraxb3, Nat.mod_eq_of_lt hb323,
                     Nat.mod_eq_of_lt hb64]
                 case hareaS =>
                   have hg := harea.below (n := 80) (by lia)
                   rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 80
                       = s.regs.rsp.toBitVec - 72#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hg
                 case hlo8S =>
                   show a.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - 72#64).toNat
                   rw [hs72]; lia
                 case halS => show (s.regs.rsp.toBitVec - 72#64).toNat % 16 = 0; lia
                 case hretS =>
                   intro s4 ⟨kc, hd4, hnk4, hfn4, hrax4, hrdx4, hhl4⟩
                   obtain ⟨v4, hv4⟩ := Option.isSome_iff_exists.1 hhl4
                   have hI : ILaw T.I := ⟨T.store_eq, T.isEquivL_eq⟩
                   have hfuel : b3 < 3 * coreWalkFuel := by
                     have e : (3 : Nat) * coreWalkFuel = 12000000000 := rfl
                     rw [e]
                     exact Nat.lt_trans hb323 (by decide)
                   have hgaf : (@getAppFn RState T.I coreWalkFuel b3 : AM RState Handle) σ3 =
                       .ok (hd4, σ3) :=
                     getAppFn_of_appFnS (I := T.I) hI coreWalkFuel hwf3 hfuel hfn4
                   obtain ⟨hd0, hd3, hwslen, hdlt, hd32⟩ :=
                     F2.Prove.F11.Dread.SlotsProof.sl_live hrep3.1 hhl4
                   have hrdx4' : s4.regs.rdx.toBitVec.toNat = hd4 := hrdx4
                   have hrax4' : s4.regs.rax.toBitVec.toNat = kc := hrax4
                   have hd3' : s4.regs.rdx.toBitVec.toNat + 3 ≤ x3.img.us.length := by
                     rw [hrdx4']; exact hd3
                   have hdlt' : s4.regs.rdx.toBitVec.toNat < x3.img.us.length := by
                     rw [hrdx4']; exact hdlt
                   have hd32' : s4.regs.rdx.toBitVec.toNat < 2 ^ 32 := by
                     rw [hrdx4']; exact hd32
                   have htag : BitVec.setWidth 32 (BitVec.setWidth 8 (x3.img.us.getD hd4 0#32))
                       = BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e v4)) :=
                     F2.Prove.F11.Dread.SlotsProof.sl_tag hrep3.1.arena hv4
                   have htag' : BitVec.setWidth 32
                         (BitVec.setWidth 8 (x3.img.us.getD s4.regs.rdx.toBitVec.toNat 0#32))
                       = BitVec.ofNat 32 (ConLecheX86.Prove.Store.tagOf (.e v4)) := by
                     rw [hrdx4']; exact htag
                   have hrB : RdOK s.regs.r15.toBitVec (4 * x3.img.us.length) := by
                     first
                       | (rw [h15]; exact hka3.1.2.1)
                       | (rw [← h15]; exact hka3.1.2.1)
                       | exact hka3.1.2.1
                   unfold F2.Prove.F7.KAt
                   dsimp only
                   rw [F2.Prove.F11.Dread.SlotsProof.KCells_arena]
                   simp only [emp_sepConj, sepConj_emp]
                   first | rw [← h15] | skip
                   refine wpS_rd (ea := s.regs.r15.toBitVec + s4.regs.rdx.toBitVec * 4#64) (w := .W8)
                     (v := BitVec.setWidth 8 (x3.img.us.getD s4.regs.rdx.toBitVec.toNat 0#32))
                     (by rw [WordList.ix4_addr0]; exact MemRd.of_words32_unit_lowU (by xent) (by decide) hdlt')
                     (fun hrdt => ?_)
                   xstep 2
                   rotate_left
                   focus
                     obtain ⟨kb0, hkb0⟩ := RecBytes.bvar_of_byte_one htag' (by with_reducible assumption)
                     have hd4u : s4.regs.rdx.toBitVec.toNat + 3 < x3.img.us.length := by
                       have hsp := F2.Prove.F11.viewE_span hrep3.1.wf2 hrep3.1.arena hv4
                       rw [hkb0] at hsp
                       have hu : 4 ≤ (Node.e (.bvar kb0)).units := by
                         have := ConLecheX86.Prove.F11.words_e_ge (.bvar kb0)
                         unfold Node.units; simp only [Node.small, Bool.false_eq_true, ↓reduceIte]; lia
                       have h2 := hsp.2
                       rw [hrdx4']
                       try dsimp only [Handle] at h2 hu ⊢
                       lia
                     refine wpS_rd (ea := s.regs.r15.toBitVec + s4.regs.rdx.toBitVec * 4#64 + 8#64) (w := .W64)
                       (v := ConLecheX86.Prove.Store.u64At x3.img.us (s4.regs.rdx.toBitVec.toNat + 2))
                       (by rw [WordList.ix4_addr _ _ 8 (by decide)]; exact MemRd.of_words32_pairU (by xent) (by lia))
                       (fun hrdp => ?_)
                     xrun hk stops ["ib_iota_rec_of__mot"]
                   rotate_left 2
                   ·
                     have hw : mI - rP + 1 < 2 ^ 64 := by have := h32.1; lia
                     have hge3 : a.rt.toNat ≤ rt3.toNat := by
                       have e1 : (a.rt + 56#64).toNat ≤ rt2.toNat := hrt2
                       have e2 : rt2.toNat ≤ rt3.toNat := hrt3
                       have e3 : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
                       lia
                     have hle3 : rt3.toNat ≤ a.rl.toNat := hroom3.le2
                     have hmod : (@iotaRecOfF2 RState T.I a.a.ci.cv (IR.mI a.a.ci) (IR.rP a.a.ci) :
                         AM RState (Option IotaRec)) a.σ = .ok (none, σ3) := by
                       rw [hci]
                       exact RecBytes.iro_none3_of_byte (I := T.I) hI hM2 hw hM3 hgaf hv4 htag' (by with_reducible assumption)
                     refine none_ret hk (sp := s.regs.rsp.toBitVec) (rt := a.rt) (w := rt3) (ra := ra) (bx := s.regs.rbx)
                       (bp := s.regs.rbp) (x12 := s.regs.r12) (x13 := s.regs.r13) hsr hw944 (by xent) (fun st' => ?_)
                     xend
                     rw [h14, h15] at hm
                     have hrl := a.rl.isLt
                     have hle2 := hroom.le2
                     have hb8 := RecBytes.off8 s.regs.rsp.toBitVec
                     have hb16 := RecBytes.off16 s.regs.rsp.toBitVec
                     have hb24 := RecBytes.off24 s.regs.rsp.toBitVec
                     have hb32' := RecBytes.off32 s.regs.rsp.toBitVec
                     have hb40 := RecBytes.off40 s.regs.rsp.toBitVec
                     have hb48 := RecBytes.off48 s.regs.rsp.toBitVec
                     have hb56 := RecBytes.off56 s.regs.rsp.toBitVec
                     have hb64 := RecBytes.off64 s.regs.rsp.toBitVec
                     have hb72 := RecBytes.off72 s.regs.rsp.toBitVec
                     refine RecOfNoneRun.iro_ret_none_rec T σ3 x3 φ3 rt3
                       ((⌜tys3.length = mI - rP + 1 ∧ s3.regs.rdx.toBitVec = rt2 ∧
                             rt3.toNat = rt2.toNat + round8 (4 * tys3.length)⌝ ∗
                           IbList rt2 (Leaf.u32s tys3) ∗
                             memRegion (rt2 + BitVec.ofNat 64 (4 * tys3.length))
                               (round8 (4 * tys3.length) - 4 * tys3.length)) ∗
                         (a.rt ↦₆₄ s2.regs.rdx.toBitVec) ∗
                           (⌜tys.length = rP ∧ s2.regs.rdx.toBitVec = a.rt + 56#64 ∧
                                 rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * tys.length)⌝ ∗
                               IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                                 memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                                   (round8 (4 * tys.length) - 4 * tys.length)) ∗
                             ((a.rt + 8#64) ↦₆₄ BitVec.setWidth 64 (BitVec.ofNat 32 rP)) ∗
                               (⌜56 ≤ a.rl.toNat - a.rt.toNat ∧ True⌝ ∗
                                 memRegion (a.rt + 16#64) 8 ∗ memRegion (a.rt + 24#64) 8 ∗
                                   memRegion (a.rt + 32#64) 8 ∗ memRegion (a.rt + 40#64) 8 ∗
                                     memRegion (a.rt + 48#64) 8))
                       (s.regs.rsp.toBitVec - 72#64)
                       ((s.regs.rsp.toBitVec - 72#64) ↦₆₄ a.rt)
                       ((s.regs.rsp.toBitVec - 64#64) ↦₆₄ s3.regs.rdx.toBitVec)
                       (memRegion (s.regs.rsp.toBitVec - 56#64) 8)
                       (memRegion (s.regs.rsp.toBitVec - 48#64) 8)
                       (memRegion (s.regs.rsp.toBitVec - 40#64) 8)
                       ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec)
                       ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec)
                       ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec)
                       ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)
                       (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec)
                       (by rw [hrsp]) (by rw [← hrsp]; exact h72)
                       (pointsTo64_memRegion _ _) (by rw [hb8]; exact pointsTo64_memRegion _ _)
                       (by rw [hb16] <;> exact entails_refl _) (by rw [hb24] <;> exact entails_refl _)
                       (by rw [hb32'] <;> exact entails_refl _)
                       (by rw [hb40]; exact pointsTo64_memRegion _ _)
                       (by rw [hb48]; exact pointsTo64_memRegion _ _)
                       (by rw [hb56]; exact pointsTo64_memRegion _ _)
                       (by rw [hb64]; exact pointsTo64_memRegion _ _)
                       (by rw [hb72]; exact pointsTo64_memRegion _ _)
                       (by rw [hrsp]) (by first | rfl | exact hdf) rfl hsaved hkept hmod hrep3
                       (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3) hka3 (Store.Ext.trans hext2 hext3)
                       (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk) (henv3.trans henv) hroom
                       hge3 hle3 ?_ ?_
                     ·
                       rw [sepConj_assoc]
                       refine pure_elim fun hp3 => ?_
                       have hu : (Leaf.u32s tys).length = tys.length := by simp [Leaf.u32s]
                       have hu3 : (Leaf.u32s tys3).length = tys3.length := by simp [Leaf.u32s]
                       have q2 : rt2.toNat = (a.rt + 56#64).toNat + round8 (4 * tys.length) := hp1.2.2
                       have q3 : rt3.toNat = rt2.toNat + round8 (4 * tys3.length) := hp3.2.2
                       have hrt2l := rt2.isLt
                       have hrt3l := rt3.isLt
                       have e56 : (a.rt + 56#64).toNat = a.rt.toNat + 56 := e56a
                       have hs := RecBytes.region_split_two_toNat (rt := a.rt) (rt2 := rt2) (rt' := rt3)
                         (vs := Leaf.u32s tys) (ws := Leaf.u32s tys3) e56
                         (by rw [hu]; exact q2) (by rw [hu3]; exact q3) hrt3l
                       rw [hu, hu3] at hs
                       rw [hs, rec56 a.rt]
                       have hlb1 : IbList (a.rt + 56#64) (Leaf.u32s tys) ∗
                           memRegion (a.rt + 56#64 + BitVec.ofNat 64 (4 * tys.length))
                             (round8 (4 * tys.length) - 4 * tys.length) ⊢
                           memRegion (a.rt + 56#64) (round8 (4 * tys.length)) := by
                         have h := RecBytes.list_bytes (a.rt + 56#64) (Leaf.u32s tys) (by rw [hu]; lia)
                         rwa [hu] at h
                       have hlb3 : IbList rt2 (Leaf.u32s tys3) ∗
                           memRegion (rt2 + BitVec.ofNat 64 (4 * tys3.length))
                             (round8 (4 * tys3.length) - 4 * tys3.length) ⊢
                           memRegion rt2 (round8 (4 * tys3.length)) := by
                         have h := RecBytes.list_bytes rt2 (Leaf.u32s tys3) (by rw [hu3]; lia)
                         rwa [hu3] at h
                       refine SepProp.entails_trans ?_ (sepConj_mono_right (sepConj_mono hlb1 hlb3))
                       refine SepProp.entails_trans (sepConj_mono_right RecBytes.drop2) ?_
                       xent
                     ·
                       show m ⊨ _
                       rw [F2.Prove.F11.Dread.SlotsProof.KCells_arena]
                       xsep hm
                   all_goals (
                     obtain ⟨kb, hkb⟩ := RecBytes.bvar_of_byte_one htag' (by with_reducible assumption)
                     have hbv : σ3.store.viewE? hd4 = some (.bvar kb) := by rw [hv4, hkb]
                     refine ConLecheX86.F2.Prove.F11.Iota.RecOfMot.r_mot T L nd hk hal hsl hsf hmf h64 a R ra t
                       (n := 2 ^ 130) (Nat.pow_le_pow_right (by lia) (by lia))
                       (⟨σ2, σ3, x3, φ3, rt2, rt3, tys, b, tys3, b3, hd4, kb⟩ :
                         ConLecheX86.F2.Prove.F11.Iota.RecOfMot.MG T) _ ?_ ?_
                     ·
                       have hM2' : (@stripPis RState T.I rP a.a.ci.cv.type : AM RState _) a.σ
                           = .ok (some (tys, b), σ2) := by
                         rw [hci]; exact hM2
                       have hM3' : (@stripPis RState T.I (mI - rP + 1) b : AM RState _) σ2
                           = .ok (some (tys3, b3), σ3) := hM3
                       refine PartMotPre.motPre_of T L nd a t _
                         (⟨σ2, σ3, x3, φ3, rt2, rt3, tys, b, tys3, b3, hd4, kb⟩ :
                           ConLecheX86.F2.Prove.F11.Iota.RecOfMot.MG T)
                         (by rw [hci]; rfl) (by rw [hci]; rfl)
                         (by rw [← hrsp]; exact (BitVec.sub_add_cancel _ _).symm)
                         hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 ?_
                         hkept
                         (by rw [← hsaved.2.2.2.2.1]; exact h14) (by rw [← hsaved.2.2.2.2.2]; exact h15)
                         ⟨s, hrsp, hargs, hacc⟩ (by rw [← hrsp]; exact hal16)
                         rfl rfl rfl ?_
                         (by lia) (by lia)
                         hrep3 (ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo2 hgeo3) (henv3.trans henv) hka3
                         (Store.Ext.trans hext2 hext3) (Nat.le_trans hφ3 hφ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext2 hext3 hext2_pk hext3_pk) hroom3
                         hM2' hM3' hgaf hbv
                         hp1.1 hres2.2.2 ?_ hres3.2.2 hp1.2.2
                         (by have := a.rl.isLt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) ?_
                       ·
                         first | rfl | exact hdf
                       ·
                         obtain ⟨ent4, he4, hn4⟩ := ConLecheX86.Prove.F11.entry_of_viewE hbv
                         have hkb16 : kb < 2 ^ 16 := by
                           have hf := hrep3.1.wf.fits _ _ he4
                           rw [hn4] at hf
                           simpa [ConLecheX86.Model.Node.fits] using hf
                         have hbv' : σ3.store.viewE? s4.regs.rdx.toBitVec.toNat = some (.bvar kb) := by
                           rw [hrdx4']; exact hbv
                         have hpay : ConLecheX86.Prove.Store.u64At x3.img.us (s4.regs.rdx.toBitVec.toNat + 2)
                             = BitVec.ofNat 64 kb :=
                           (F2.Prove.F11.viewE_fields hrep3.1.arena hbv').1
                         have hkbw : (ConLecheX86.Prove.Store.u64At x3.img.us (s4.regs.rdx.toBitVec.toNat + 2)).toNat = kb := by
                           rw [hpay, BitVec.toNat_ofNat]; lia
                         have hnI32 : mI - rP < 2 ^ 32 := by have := h32.1; lia
                         first
                           | exact RecBytes.mot_rax_zero (rP := rP) (nI := mI - rP) h32.2.1 hnI32 hkb16 hkbw
                               (by with_reducible assumption)
                           | exact RecBytes.mot_rax_sub (rP := rP) (nI := mI - rP) h32.2.1 hnI32 hkb16 hkbw
                               (by with_reducible assumption)
                       ·
                         exact hp3.1
                       ·
                         exact hp3.2.2
                     ·
                       intro m hm
                       rw [h14, h15] at hm
                       rw [← F2.Prove.F11.Dread.SlotsProof.KCells_arena] at hm
                       have hrdx1 : s2.regs.rdx.toBitVec = a.rt + 56#64 := hp1.2.1
                       have hrdx2 : s3.regs.rdx.toBitVec = rt2 := hp3.2.1
                       rw [hrdx1, hrdx2] at hm
                       have hm' := SepProp.Satisfies.mono RecBytes.drop3 hm
                       have hrPe : IR.rP a.a.ci = rP := by rw [hci]; rfl
                       have hb8 := RecBytes.off8 s.regs.rsp.toBitVec
                       have hb16 := RecBytes.off16 s.regs.rsp.toBitVec
                       have hb24 := RecBytes.off24 s.regs.rsp.toBitVec
                       have hb32' := RecBytes.off32 s.regs.rsp.toBitVec
                       have hb40 := RecBytes.off40 s.regs.rsp.toBitVec
                       have hb48 := RecBytes.off48 s.regs.rsp.toBitVec
                       have hb56 := RecBytes.off56 s.regs.rsp.toBitVec
                       have hb64 := RecBytes.off64 s.regs.rsp.toBitVec
                       have hb72 := RecBytes.off72 s.regs.rsp.toBitVec
                       simp only [RecOfMot.MotMem, IbRoom, hrPe, emp_sepConj, hb8, hb16, hb24, hb32', hb40,
                         hb48, hb56, hb64, hb72]
                       rw [← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
                       xsep hm')
           ·
             exfalso
             have hne : ¬ (s2.regs.rax.toBitVec = 0#64) := by
               intro h0
               have h1 : (1 : Nat) ≤ b := hbpos
               have h0' : b = 0 := by rw [← hraxb, h0]; decide
               rw [h0'] at h1
               exact absurd h1 (by decide)
             first
               | (have hz : (s2.regs.rax.toBitVec == 0#64) = true := by with_reducible assumption
                  rw [beq_iff_eq] at hz
                  exact hne hz)
               | (have hz : s2.regs.rax.toBitVec = 0#64 := by with_reducible assumption
                  exact hne hz))

end Region

end ConLecheX86.F2.Prove.F11.Iota.RecOfE
