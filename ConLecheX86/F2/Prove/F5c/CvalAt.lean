import ConLecheX86.F2.Prove.F5c.CtyAt
import ConLecheX86.Hand.Lx.CtAtX
import ConLecheX86.F2.Prove.F5c.CvalCode
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F5c.CvalAt
import ConLecheX86.F2.Store.WordsAt2

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)
open ConLecheX86.F2.Prove.Kept (cvalRead halfGetC)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)
open ConLecheX86.Hand.Lx (LxCells LxOK LXArgs LxPairs lxWordsN oOvlN)
open ConLecheX86.Hand.Lx.CtAtX ConLecheX86.Hand.Lx.IlpXOwn

namespace ConLecheX86.F2.Prove.F5c.CtAt.Cval
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

open ConLecheX86.F2.Prove.F5c.CtAt
open ConLecheX86.F2.Prove.F5c.CtAt.Facts
open ConLecheX86.Prove.F5c.CtAt (defnVal)
open_if_ns ConLecheX86.F2.Prove.F5c
open ConLecheX86.Prove.F5c.CtAt.Cty (wpS_rax wpS_rdx hi32_eq lo32_eq lo32w)

open ConLecheX86.Prove.F5c.CtAt.Cval (kind2 NG NG.off Cut)

variable [XHost]

theorem cpre_eq (V : Tables2) (x : CtArgsX V) (t : MachineData) (R : SepProp) :
    (cvalAtCX V).pre x t.noMem ∗ R = CtMem x.toCtArgs t.regs.r15.toBitVec t.regs.r14.toBitVec t.regs.rsp.toBitVec
      x.img x.vi x.f x.gen x.ws ∗ (LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗ R) := sepConj_assoc _ _ _

/-- The entry's facts, at every cut. -/
def TFacts (V : Tables2) (x : CtArgsX V) (t : MachineData) : Prop :=
  t.df = false ∧ (cvalAtCX V).args x t ∧ (cvalAtCX V).acc x t ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

def NFacts (V : Tables2) (x : CtArgsX V) (t : MachineData) (g : NG) : Prop :=
  cvalRead x.img.us x.k = 0 ∧ x.env.findV x.st x.n = some g.c ∧ CRecOK g.xws g.xlim g.o g.c ∧
    g.xlim ≤ g.xws.length ∧ 0 < g.xb.toNat ∧ g.xb.toNat + 8 * g.xws.length ≤ 2 ^ 64 ∧
    RdOK g.xb (8 * g.xws.length) ∧
    EnvCells t.regs.r14.toBitVec x.e =
      (g.xb ↦₆₄* g.xws) ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ g.rest) ∧
    g.f1 ≤ x.f ∧ x.st.viewLs? x.us = some g.usL ∧ defnVal g.c = some g.v ∧
    Store.fld (g.xws.getD (g.o + 2) 0) 32 32 = g.v ∧
    (x.e.n = 0 → g.xb = x.e.eb ∧ g.xws = x.e.ews ∧ g.xlim = x.e.et)

def cuts (V : Tables2) (x : CtArgsX V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ConLecheX86.Prove.F5c.CtAt.Cval.Cut where
  lab | .entry => "const_val_at" | .n _ => "const_val_at__n"
  pre
    | .entry => fun s => s = t ∧ TFacts V x t
    | .n g => fun s => s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbx.toBitVec.toNat = x.k ∧
        s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
        s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ TFacts V x t ∧ NFacts V x t g ∧
        s.regs.rax.toBitVec = g.xb + BitVec.ofNat 64 g.o * 8#64 ∧
        s.regs.rdi.toBitVec = g.xb + BitVec.ofNat 64 (4 * (2 * g.off + 1)) ∧
        s.regs.rsi.toBitVec = t.regs.r15.toBitVec + BitVec.ofNat 64 (4 * (x.us + 4)) ∧
        s.regs.rdx.toBitVec.toNat = min g.c.cv.lps.length g.usL.length ∧ s.regs.r11.toBitVec.toNat = x.n
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((cvalAtCX V).pre x t.noMem ∗ R))
    | .n g => fun _ => SepProp.Satisfies ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
        (memRegion (t.regs.rsp.toBitVec - 24#64) 8 ∗ (StackCells x.lo (t.regs.rsp.toBitVec - 32#64) ∗
        (memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
        (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
          ((g.xb ↦₆₄* g.xws) ∗ (((t.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 x.e.n) ∗ (g.rest ∗
          (FuelCell t.regs.r14.toBitVec g.f1 ∗ (((t.regs.r14.toBitVec + 704#64) ↦₆₄ x.lit) ∗
          (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ (LxCells t.regs.r14.toBitVec x.lxb x.lxws ∗ R))))))))))))))))
  meas | .entry => fun _ => 2 | .n _ => fun _ => 1

set_option maxHeartbeats 4000000 in
theorem r_entry {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.CvalCode.code k) (cal : CtCalleesX V)
    (x : CtArgsX V) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V x R ra t).Region ((cvalAtCX V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hF⟩ := hpre
  subst hst
  refine ct_wpS_mem_intro fun mm hmm => ?_
  have hEne : x.e.ews ≠ [] → x.e.rws ≠ [] → x.e.eb ≠ x.e.rb := fun h1 h2 =>
    ct_eb_ne_rb (ct_sat_env hmm) h1 h2
  obtain ⟨hdf, ⟨⟨hpre, hlxok, hlxb⟩, hdi, hpick, hfit⟩, ⟨⟨hacc, hvacc, hEacc, hwacc, harea⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, hview, hdec, hf64, hlit0, hlit1, hname, hwl, hwb, hsl⟩ := id hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc
  have hB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hwB
  have hfit32 : x.lo.toNat + 32 ≤ s.regs.rsp.toBitVec.toNat := by have := hfit.2; lia
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 80) (by have := hfit.2; lia)
  obtain ⟨hlo, hhi, hk7, ⟨wn, hwn⟩, hn32, hus32, hdl, hk32⟩ := const_facts hok hview
  have hbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = x.k := by
    rw [ILPTop.zext32 (by lia)]; exact hdi
  obtain ⟨usL, hvl, hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hdl
  have hl32 : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf.cap_le
  have htl : x.img.top ≤ x.img.us.length := by rw [hok.arena.len, hok.top]; exact hok.wf.top_le
  have hesi : (BitVec.setWidth 64 (x.img.us.getD
      ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32)).toNat = x.us := by
    rw [hbx, hhi]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  rw [cpre_eq, ctMem_eq, ILPTop.stack4 hfit32]
  xrun hk
  xcallRe cal.cvalGet with (⟨x.img.us, x.k⟩ : ConLecheX86.F2.Prove.Kept.HArgs)
  case room => exact 8
  case hroom => lia
  case hD => decide
  case hmem =>
    rw [ConLecheX86.F2.Prove.Kept.halfGetC_pre]
    simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs => exact ⟨hdi, hk7, hl32⟩
  case hacc => exact hB
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend => intro _ _ _ h; exact h.elim
  case hret =>
    intro s' hres
    have hres' : s'.regs.rax.toBitVec.toNat = cvalRead x.img.us x.k := hres
    rw [halfGet_post]
    xrun hk
    ·
      have hmiss : cvalRead x.img.us x.k = 0 := by
        have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 32 s'.regs.rax.toBitVec = 0#32)
        simp only [BitVec.toNat_setWidth, BitVec.toNat_zero] at h
        have hwlt := (x.img.us.getD (x.k + 7) 0#32).isLt
        unfold cvalRead at hres' ⊢; lia
      xcallRe cal.find with
        ({ st := x.st, V := x.env, img := x.img, e := x.e, n := x.n, f := x.f } : ConLecheX86.F2.Prove.Env.FindArgs)
      case room => exact 8
      case hroom => lia
      case hD => decide
      case hmem =>
        rw [find_preP]
        simp only [callEntry, Reg64s.get64, Reg64s.set64, StoreCells2]
        rw [show s.regs.rsp.toBitVec - 24#64 - 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xent
      case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hdf => rfl
      case hargs =>
        refine ⟨⟨hok, hrep, ⟨wn, hwn⟩, ?_⟩, hf64⟩
        simp only [callEntry, Reg64s.get64, Reg64s.set64]
        rw [hbx, hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
      case hacc => exact ⟨hacc, hEacc⟩
      case hstk =>
        simp only [Reg64s.get64]
        refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      case hend =>
        intro ra' a' s1 hends hm'
        have hg' := GiveUpAt.trans (t := s) hends rfl rfl ⟨rfl, rfl, rfl, rfl⟩
        repeat (first
          | exact Runs.done (Or.inl (Or.inr ⟨hg', hm'⟩))
          | replace hm' := any_absorb hm')
      case hret =>
        intro s'' hres2
        rw [find_postP]
        refine ILPTop.wpS_open1 fun f1 => ILPTop.wpS_pure1 fun hf1 => ?_
        obtain ⟨⟨hfr, hdi2, h9, h10, h11⟩, hrdxP⟩ := hres2
        cases hfv : x.env.findV x.st x.n with
        | none =>
          simp only [hfv] at hfr
          obtain ⟨hra0, hrd0⟩ := hfr
          refine wpS_rax hra0 ?_
          simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells2]
          xrun hk
          xend
          replace hm := any_frame hm
          repeat (first
            | exact ct_exhX GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hm
            | replace hm := any_absorb hm)
        | some c =>
          simp only [hfv] at hfr
          obtain ⟨xb, xws, xlim, o, rest, hra, hrd, hc, hxl, hxb0, hxb, hxr, hsplit, hxe0⟩ :=
            crec_splitX s.regs.r14.toBitVec hrep hEacc hfr
          have hxe : x.e.n = 0 → xb = x.e.eb ∧ xws = x.e.ews ∧ xlim = x.e.et := fun h0 =>
            hxe0 (hrdxP h0 (by show x.env.findV x.st x.n ≠ none; rw [hfv]; exact Option.some_ne_none _))
              (hEne (by intro h0'; have := hrep.et_pos; have := hrep.et_le; rw [h0'] at this; simp at this; lia))
          obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hc hxl
          generalize hobd : BitVec.ofNat 64 o = ob at hra
          have hob : ob.toNat = o := by
            rw [← hobd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
          have hoffz : (BitVec.setWidth 64 (BitVec.setWidth 32
              (xws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat = Store.fld (xws.getD (o + 1) 0) 32 32 := by
            rw [hob, hi32_eq]; rfl
          refine wpS_rax hra (wpS_rdx hrd ?_)
          simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64, StoreCells2]
          rw [hsplit]
          have hr8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (xws.getD (BitVec.setWidth 64 (BitVec.setWidth 32
              (xws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat 0#64))).toNat = c.cv.lps.length := by
            rw [hoffz, lo32w, ← hcnt0]; simp only [Env.u32At, Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.mul_zero]; rfl
          have hdx : (u64At x.img.us ((BitVec.setWidth 64 (x.img.us.getD
              ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 3) 0#32)).toNat + 2)).toNat =
              usL.length := by
            rw [hesi, hcnt, BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (by lia)
          xrun hk
          · exfalso
            have h0 : xb + ob * 8#64 = 0#64 := by assumption
            have h1 := congrArg BitVec.toNat h0
            simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h1
            lia
          ·
            xend
            replace hm := any_frame hm
            repeat (first
              | exact ct_exhX GiveUp.exhausted rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hm
              | replace hm := any_absorb hm)
          · have hb : (BitVec.setWidth 64 (BitVec.setWidth 32 (xws.getD (BitVec.setWidth 64 (BitVec.setWidth 32
                (xws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat 0#64))).ult (u64At x.img.us ((BitVec.setWidth 64
                (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat
                + 3) 0#32)).toNat + 2)) = false := by assumption
            simp only [BitVec.ult, decide_eq_false_iff_not, hr8, hdx] at hb
            obtain ⟨v, hdv, hvw⟩ := kind2 hc.2.2.2.2 (by rw [← hob]; assumption)
            have hn11 : (BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rdi.toBitVec)).toNat = x.n := by
              have h1 : s''.regs.rdi.toBitVec = BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32) :=
                congrArg (fun r => r.toBitVec) hdi2
              rw [h1, hbx, hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
            xcut (.n ⟨c, xb, xws, xlim, o, rest, f1, usL, v⟩)
            · refine ⟨rfl, hbx, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
                ⟨hmiss, hfv, hc, hxl, hxb0, hxb, hxr, hsplit, hf1, hvl, hdv, hvw, hxe⟩, by rw [← hobd], ?_, ?_, ?_, hn11⟩
              · rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [hoffz]; show _ = 4 * (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1) % 2 ^ 64; lia
              · rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [hesi]; lia
              · rw [hdx]; lia
            · simp only [StoreCells2]
              xsep hm
          · have hb : (BitVec.setWidth 64 (BitVec.setWidth 32 (xws.getD (BitVec.setWidth 64 (BitVec.setWidth 32
                (xws.getD (ob.toNat + 1) 0#64 >>> 32))).toNat 0#64))).ult (u64At x.img.us ((BitVec.setWidth 64
                (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat
                + 3) 0#32)).toNat + 2)) = true := by assumption
            simp only [BitVec.ult, decide_eq_true_eq, hr8, hdx] at hb
            obtain ⟨v, hdv, hvw⟩ := kind2 hc.2.2.2.2 (by rw [← hob]; assumption)
            have hn11 : (BitVec.setWidth 64 (BitVec.setWidth 32 s''.regs.rdi.toBitVec)).toNat = x.n := by
              have h1 : s''.regs.rdi.toBitVec = BitVec.setWidth 64 (x.img.us.getD ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat + 2) 0#32) :=
                congrArg (fun r => r.toBitVec) hdi2
              rw [h1, hbx, hlo]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
            xcut (.n ⟨c, xb, xws, xlim, o, rest, f1, usL, v⟩)
            · refine ⟨rfl, hbx, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hF,
                ⟨hmiss, hfv, hc, hxl, hxb0, hxb, hxr, hsplit, hf1, hvl, hdv, hvw, hxe⟩, by rw [← hobd], ?_, ?_, ?_, hn11⟩
              · rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [hoffz]; show _ = 4 * (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1) % 2 ^ 64; lia
              · rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
                rw [hesi]; lia
              · rw [hr8]; lia
            · simp only [StoreCells2]
              xsep hm
    ·
      xend
      have hne : cvalRead x.img.us x.k ≠ 0 := by
        intro h0
        rw [h0] at hres'
        have h1 : s'.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hres'
        have h2 : (BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false := by assumption
        rw [h1] at h2
        exact absurd h2 (by decide)
      refine ct_ret2X x.st x.img x.vi x.ws x.gen x.f x.lxws s.regs.rbp.toBitVec s.regs.rbx.toBitVec hfit32 rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨Nat.le_refl _, hwl, hsl, ?_⟩ hlxok ?_
      · rw [ite_eq_left hne]; exact ⟨hres', rfl, rfl, rfl⟩
      · simp only [StoreCells2]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_n {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.CvalCode.code k) (cal : CtCalleesX V)
    (hres : ILPRes) (hLR : LxRes) (x : CtArgsX V) (R : SepProp) (ra : Int64) (t : MachineData) (g : NG) :
    (cuts V x R ra t).Region ((cvalAtCX V).Outcome 0 x R ra t) (.n g) := by
  rcases g with ⟨c, xb, xws, xlim, o, rest, f1, usL, v⟩
  xenter hk
  dsimp only [NG.off, NFacts] at hpre
  obtain ⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept, hF, hN, hra, hrdi, hrsi, hrdx, hr11⟩ := hpre
  obtain ⟨hdft, ⟨⟨hpre, hlxok, hlxb⟩, hdi, hpick, hfit⟩, ⟨⟨hacc, hvacc, hEacc, hwacc, harea⟩, hlxacc⟩, hal⟩ := id hF
  obtain ⟨hok, hvok, hrep, hview, hdec, hf64, hlit0, hlit1, hname, hwl, hwb, hsl⟩ := id hpre
  obtain ⟨hmiss, hfv, hc, hxl, hxb0, hxb, hxr, hsplit, hf1, hvl, hdv, hvw, hxe⟩ := id hN
  obtain ⟨hlo, hhi, hk7, ⟨wn, hwn⟩, hn32, hus32, hdl, hk32⟩ := const_facts hok hview
  obtain ⟨usL', hvl', hcnt, hul32, husb, hustop, hush, hulv⟩ := ls_facts hok hdl
  have e : usL' = usL := Option.some.inj (hvl'.symm.trans hvl)
  subst usL'
  obtain ⟨hcnt0, hlpsb, hoffl, hlpsh, ho6⟩ := crec_lps hc hxl
  have hslack : cStackSlack = 331776 := rfl
  obtain ⟨hfit1, hfit2⟩ := hfit
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 80) (by lia)
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hs24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have htl : x.img.top ≤ x.img.us.length := by rw [hok.arena.len, hok.top]; exact hok.wf.top_le
  have hsplit0 := hsplit
  rw [← h14] at hsplit
  rw [ht, ILPTop.a24_8, ILPTop.a24_16, ILPTop.a24_24, ILPTop.a24_32, ← h14, ← h15]
  generalize hobd : BitVec.ofNat 64 o = ob at hra
  have hob : ob.toNat = o := by
    rw [← hobd, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  rw [← h15] at hrsi
  rw [← h14, ← h15] at hacc
  rw [← h14] at hvacc hlxacc
  have hrcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (xws.getD (ob.toNat + 2) 0#64 >>> 32))).toNat = v := by
    rw [hob, hi32_eq]; exact hvw
  have hdty : (x.st.decodeE v).isSome := hpick c v hfv hdv
  have hty32 : v < 2 ^ 32 := (MkApp.kid_facts2 hok hdty).2.2
  have hFl : Store.fld (xws.getD (o + 1) 0) 32 32 + ConLecheX86.Prove.Env.listWords c.cv.lps.length ≤ xlim :=
    hc.2.2.1.1
  unfold ConLecheX86.Prove.Env.listWords at hFl
  have htk : (xws.take xlim).length = xlim := by rw [List.length_take]; lia
  have hLok : ConLecheX86.F2.Prove.F5c.LPLists.OK ⟨xb, xws.take xlim, .ext (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1),
      .arena (x.us + 4), c.cv.lps, usL⟩ x.st x.img (min c.cv.lps.length usL.length) := by
    refine ⟨rfl, ⟨by (try dsimp only); rw [htk]; lia, fun i hi => ?_⟩, ⟨by (try dsimp only); lia, fun i hi => ?_⟩,
      fun v hv => hulv v (List.mem_of_mem_take hv), by (try dsimp only); rw [htk]; lia⟩
    · (try dsimp only at hi ⊢); rw [u32Of_take _ (by lia)]; exact hlpsh i (by lia)
    · (try dsimp only at hi ⊢); exact hush i (by lia)
  have hus0 : x.us ≠ 0 := by
    obtain ⟨ent, hent, -⟩ := ConLecheX86.Prove.Store.node?_eq_some (ConLecheX86.Link.node?_of_viewLs hvl)
    exact Nat.one_le_iff_ne_zero.mp (hok.wf.span x.us ent hent).1
  have hn64 : x.e.n < 2 ^ 64 := by
    have := hrep.n_le; unfold ConLecheX86.Prove.Env.COVL at this; lia
  have harea8 : StackArea x.lo (s.regs.rsp.toBitVec - 8) := by
    have h := harea.below (n := 32) (by lia)
    rwa [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
  rw [ht] at hsr hsw
  refine wpS_rax hra ?_
  xrun hk
  rw [ct_words_split xb xws xlim hxl]
  xcallRe (ilpXOwn_meets cal.ilp) with
    ({ st := x.st, img := x.img, vi := x.vi,
       L := ⟨xb, xws.take xlim, .ext (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1), .arena (x.us + 4), c.cv.lps, usL⟩,
       n := min c.cv.lps.length usL.length, ws := x.ws, wbase := x.wbase, gen := x.gen, lim := x.lim,
       lo := x.lo, lxb := x.lxb, lxws := x.lxws, ovl := BitVec.ofNat 64 x.e.n,
       us := x.us, nmOf := nmX x } : LXArgs V)
  case room => exact 8
  case hroom => lia
  case hD => decide
  case hmem =>
    rw [ilpXOwn_pre]
    simp only [ilpXOwn, ilpXQ, ilpOwn, ilpQ, oOvlN, callEntry, Reg64s.get64, Reg64s.set64, own_ext, own_arena,
      sepConj_emp]
    rw [ILPTop.sub8_lit]
    xent
  case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; lia
  case hdf => exact hdf
  case hargs =>
    simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hok, hvok, hLok, hwl, hwb, hsl⟩, ⟨hrdi, hrsi, hrdx⟩, ?_, ?_, ⟨hfit1, ?_⟩, hlxok.1, hlxb, ?_, hlxok.2⟩
    · rw [hrcx]; exact hty32
    · rw [hrcx]; exact Option.isSome_iff_exists.mp hdty
    · show x.lo.toNat + 48 ≤ (s.regs.rsp.toBitVec - 8).toNat; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · intro hov
      have h0 : x.e.n = 0 := by
        have h1 := congrArg BitVec.toNat hov
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at h1; exact h1
      by_cases hz : min c.cv.lps.length usL.length = 0
      · exact Or.inr hz
      · exact Or.inl ⟨⟨rfl, hvl, hus0, hus32, by (try dsimp only); lia, by (try dsimp only); lia⟩,
          lxName_of_find hok hrep h0 ⟨wn, hwn⟩ hfv hr11 rfl rfl (Nat.min_le_left _ _)⟩
  case hacc =>
    refine ⟨⟨hacc, hvacc, ⟨hxr.within (by rw [BitVec.sub_self, htk]; simp; lia), trivial, trivial⟩, hwacc, harea8⟩,
      hlxacc, ?_⟩
    simp only [callEntry, Reg64s.get64, Reg64s.set64, oOvlN]
    exact RdOK.within (RdOK.of_wr hacc.1) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hstk =>
    simp only [Reg64s.get64]
    refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s1 hends hm'
    have hg' := GiveUpAt.trans (t := t) hends h14 h15 hkept
    repeat (first
      | exact Runs.done (Or.inl (Or.inr ⟨hg', hm'⟩))
      | replace hm' := any_absorb hm')
  case hret =>
    intro s1 _
    rw [ilpXOwn_post]
    refine wpS_own ?_
    simp only [ilpXOwn, ilpOwn, oOvlN, own_ext, own_arena, sepConj_emp]
    simp only [ilpXQ']
    refine ILPTop.wpS_open1 fun st1 => ILPTop.wpS_open1 fun img1 => ILPTop.wpS_open1 fun vi1 =>
      ILPTop.wpS_open1 fun gen1 => ILPTop.wpS_open1 fun ws1 => ILPTop.wpS_open1 fun lxws1 =>
        ILPTop.wpS_pure1 fun hφ => ?_
    obtain ⟨hrun, hok1, hvok1, hvacc1, hstep, hlen1, hsl1, hlx1, hna1⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hrun hvacc1
    rw [hrcx] at hrun
    have hlv : LvOK c.cv.lps usL x.st = true := by
      obtain ⟨-, -, -, h4, -⟩ := hLok
      show (usL.take (min c.cv.lps.length usL.length)).all (fun v => (x.st.decodeL v).isSome) = true
      exact List.all_eq_true.mpr h4
    obtain ⟨hwf1, hx1, hlit1', hd1, hr0, hr32⟩ := hres hok.wf2 hlv hdty hrun
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64]
    xrun hk
    have hfresh := fresh_ok (x := x.toCtArgs) hpre (by lia) hok1 hx1 hstep hlit1' s1.regs.rax.toBitVec.toNat
    have hlenI : img1.us.length = x.img.us.length := hstep.grow.len
    have harea56 : StackArea x.lo (s.regs.rsp.toBitVec - 8 - 48#64) := by
      have h := harea.below (n := 80) (by lia)
      rwa [ht, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8 - 48#64 by
        ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at h
    xcallRe cal.cvalPut with putArgs x.toCtArgs st1 img1 s1.regs.rax.toBitVec.toNat
    case room => exact 56
    case hroom => lia
    case hD => decide
    case hmem =>
      rw [put_pre, fCells_eq]
      simp only [putArgs, callEntry, Reg64s.get64, Reg64s.set64, limit_eq]
      refine SepProp.entails_trans (Q := (StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
        memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗ ?pfr) ?h1 ?h2
      case h1 => xent
      case h2 =>
        rw [← ILPTop.sub8_lit, put_carve (by lia)]; xent
    case hal => show (s.regs.rsp.toBitVec).toNat % 16 = 0; lia
    case hdf => rfl
    case hargs =>
      simp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨?_, rfl, ?_, ?_, hfresh, x.n, x.us, ConLecheX86.Link.node?_of_viewE (hx1.viewE? hview)⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.k
        rw [ILPTop.zext32 (by lia)]; exact hbx
      · show x.k + 7 < img1.us.length; lia
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat % 2 ^ 32 =
          s1.regs.rax.toBitVec.toNat
        rw [ILPTop.zext32 hr32]; exact Nat.mod_eq_of_lt hr32
    case hacc => exact ⟨StoreAcc2.of_grow hacc hstep.1, harea56⟩
    case hstk =>
      simp only [Reg64s.get64]
      refine ⟨hsr.within ?_, hsw.within ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hend =>
      intro ra' a' s2 hends hm'
      have hg' := GiveUpAt.trans (t := t) hends h14 h15 hkept
      repeat (first
        | exact Runs.done (Or.inl (Or.inr ⟨hg', hm'⟩))
        | replace hm' := any_absorb hm')
    case hret =>
      intro s2 _
      simp only [ConLecheX86.F2.Prove.Kept.CtPut.ctPutC]
      refine ILPTop.wpS_open1 fun st2 => ILPTop.wpS_open1 fun img2 => ILPTop.wpS_pure1 fun hpost => ?_
      simp only [fCells_eq, putArgs, callEntry, afterCall, Reg64s.get64, Reg64s.set64]
      xrun hk
      xend
      have hz : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat =
          s1.regs.rax.toBitVec.toNat := ILPTop.zext32 hr32
      have htb := t.regs.rsp.toBitVec.isLt
      refine ct_ret3X st2 img2 vi1 ws1 gen1 f1 lxws1 s.regs.rsp.toBitVec t.regs.rbp.toBitVec t.regs.rbx.toBitVec
        ((xb ↦₆₄* xws.take xlim) ∗ ((xb + BitVec.ofNat 64 (8 * xlim)) ↦₆₄* xws.drop xlim)) rest ht (by lia)
        (by lia) (by rw [hsplit0, ct_words_split xb xws xlim hxl]) ?_ rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_
        ⟨lx_after_put hLR hpost hwf1 hlx1, hna1⟩ ?_
      · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
        rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      · dsimp only
        rw [hz]
        refine ⟨hf1, hlen1, hsl1, ?_⟩
        rw [ite_eq_right (fun h => h hmiss)]
        exact ⟨c, v, usL, st1, img1, hfv, hdv, hvl, hrun, hr0, hr32, hok1, hvok1, h14 ▸ hvacc1,
          hstep, hpost⟩
      · rw [h14, h15] at hm
        rw [ht, show s.regs.rsp.toBitVec - 8 - 32#64 - 16#64 = s.regs.rsp.toBitVec - 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        xsep hm

/-- **`const_val_at` meets `cvalAtCX V`**, on the text as `CvalCode` copies it. -/
theorem cval_meets_code {V : Tables2} {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.CvalCode.code k) (cal : CtCalleesX V)
    (hres : ILPRes) (hLR : LxRes) :
    (cvalAtCX V).Meets 0 (Kraken.Labels.label! "const_val_at") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts V x R ra t).runs_label (fun
    | .entry => r_entry hk cal x R ra t
    | .n g => r_n hk cal hres hLR x R ra t g) .entry rfl ⟨rfl, hdf, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Prove.F5c.CtAt.Cval

namespace ConLecheX86.F2.Prove.F5c.CtAt
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

variable [XHost]

end ConLecheX86.F2.Prove.F5c.CtAt
