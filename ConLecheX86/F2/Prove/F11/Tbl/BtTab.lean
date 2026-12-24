import ConLecheX86.F2.Prove.F11.Tbl.BtCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Tbl.BlockTablesCode (code)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl

/-- A table's bytes: the head's three cells, the bodies' slots, the pad. -/
theorem tab_split (ta : BitVec 64) (nF : Nat) (hn : nF < 2 ^ 32) :
    memRegion ta (8 * tabWords nF) = memRegion ta 4 ∗ memRegion (ta + 4#64) 4 ∗ memRegion (ta + 8#64) 8 ∗
      memRegion (ta + 16#64) (4 * nF) ∗ memRegion (ta + 16#64 + BitVec.ofNat 64 (4 * nF)) (4 * (nF % 2)) := by
  have e1 : 8 * tabWords nF = 4 + (4 + (8 + (4 * nF + 4 * (nF % 2)))) := by unfold tabWords; lia
  have a1 : ta + 4#64 + BitVec.ofNat 64 4 = ta + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : ta + 8#64 + BitVec.ofNat 64 8 = ta + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, memRegion_split ta 4 _ (by lia), memRegion_split (ta + BitVec.ofNat 64 4) 4 _ (by lia)]
  rw [show ta + BitVec.ofNat 64 4 = ta + 4#64 from rfl, a1, memRegion_split (ta + 8#64) 8 _ (by lia), a2,
    memRegion_split (ta + 16#64) (4 * nF) _ (by lia)]

/-- Bring one assertion to the front of the precondition (the stepping tactic tries the cells in order). -/
macro "xfront " p:term : tactic =>
  `(tactic| refine wpS_conseq (M' := SepProp.Satisfies ($p ∗ _)) (fun m hm => Satisfies.mono (by xent) hm) ?_)

/-- The head's three pieces of a table's bytes as cells (any values). -/
theorem wpS_tab_head [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B C M4 M5 F : SepProp} {ta : BitVec 64}
    (h : ∀ (c f : BitVec 32) (q : BitVec 64), wpS p Q E s (Satisfies (A ∗ B ∗ C ∗
      ((ta ↦₃₂ c) ∗ ((ta + 4#64) ↦₃₂ f) ∗ ((ta + 8#64) ↦₆₄ q) ∗ M4 ∗ M5) ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗
      (memRegion ta 4 ∗ memRegion (ta + 4#64) 4 ∗ memRegion (ta + 8#64) 8 ∗ M4 ∗ M5) ∗ F)) := by
  intro m hm
  have h1 := Satisfies.mono (Q := memRegion ta 4 ∗ (A ∗ B ∗ C ∗
    (memRegion (ta + 4#64) 4 ∗ memRegion (ta + 8#64) 8 ∗ M4 ∗ M5) ∗ F)) (by xent) hm
  obtain ⟨c, h1⟩ := sat_front_four h1
  have h2 := Satisfies.mono (Q := memRegion (ta + 4#64) 4 ∗ ((ta ↦₃₂ c) ∗ A ∗ B ∗ C ∗
    (memRegion (ta + 8#64) 8 ∗ M4 ∗ M5) ∗ F)) (by xent) h1
  obtain ⟨f, h2⟩ := sat_front_four h2
  have h3 := Satisfies.mono (Q := memRegion (ta + 8#64) 8 ∗ (((ta + 4#64) ↦₃₂ f) ∗ (ta ↦₃₂ c) ∗ A ∗ B ∗ C ∗
    (M4 ∗ M5) ∗ F)) (by xent) h2
  rw [memRegion_eight, sepExists_sepConj_left] at h3
  obtain ⟨hh, ⟨q, hq⟩, hk⟩ := h3
  dsimp only at hq
  exact h c f q m (Satisfies.mono (by xent) ⟨hh, hq, hk⟩)

theorem w32_nil (a : BitVec 64) : X86WP.Heap.pointsToWords32 a [] = emp := rfl
theorem w32_one (a : BitVec 64) (v : BitVec 32) :
    X86WP.Heap.pointsToWords32 a [v] = ((a ↦₃₂ v) ∗ X86WP.Heap.pointsToWords32 (a + 4#64) []) := rfl

theorem and1_toNat (x : BitVec 32) : (x &&& 1#32).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and]; simp only [BitVec.toNat_ofNat, Nat.reduceMod]; exact Nat.and_one_is_mod _

/-- Four owned bytes in the precondition as a 32-bit cell, its address written in the stepper's form. -/
theorem wpS_front4 [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F : SepProp} {a b : BitVec 64} (hab : a = b) (hP : P ⊢ memRegion a 4 ∗ F)
    (h : ∀ v : BitVec 32, wpS p Q E s (Satisfies ((b ↦₃₂ v) ∗ F))) : wpS p Q E s (Satisfies P) := by
  intro m hm
  obtain ⟨v, hv⟩ := sat_front_four (Satisfies.mono hP hm)
  subst hab; exact h v m hv

variable [XHost] (T : TierI)

set_option maxHeartbeats 4000000 in
theorem r_tab {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (ge : GE T) (u : MachineData)
    (X Y : BitVec 64) (ws : List (BitVec 64)) (P : SepProp)
    (hC : Common T FA nd a t u ge.toG) (hlt : ge.i < a.a.p.members.length) (hpa : a.a.p.projAllowed ge.i = true)
    (hsc : (a.a.p.members.getD ge.i default).structCtor? = some (cOf a.a.p ge.i))
    (heIn : InRO a.a.R (MsAddr ge.hdr ge.i) ge.e) (hel : ge.e.length = 5)
    (hname : (lo32 ge.e 0).toNat = (a.a.p.members.getD ge.i default).cvT.name)
    (hcwIn : InRO a.a.R Y ge.cw) (hY : Y = CsAddr ge.hdr ge.e 0) (hcwl : ge.cw.length = 3)
    (hc0 : (lo32 ge.cw 0).toNat = (cOf a.a.p ge.i).1.name)
    (hc0t : (hi32 ge.cw 0).toNat = (cOf a.a.p ge.i).1.type)
    (hc1 : (lo32 ge.cw 1).toNat = (cOf a.a.p ge.i).2)
    (hX : X = MsAddr ge.hdr ge.i) (hr13 : u.regs.r13.toBitVec = X) (hrax : u.regs.rax.toBitVec = ge.ta)
    (hrt : ge.rt.toNat = ge.ta.toNat + 8 * tabWords (cOf a.a.p ge.i).2) (hta : a.rt.toNat ≤ ge.ta.toNat)
    (hta8 : ge.ta.toNat % 8 = 0)
    (hEF : TQPart a.a.pa a.a.p ge.es a.rt ws ∧ 8 * ws.length = ge.ta.toNat - a.rt.toNat)
    (hwt : WrOK u.regs.rax.toBitVec (8 * tabWords (cOf a.a.p ge.i).2))
    (hP : P ⊢ (u.regs.rsp.toBitVec ↦₆₄ Y) ∗ (Y ↦₆₄ᵣ* ge.cw) ∗ (u.regs.rbx.toBitVec ↦₆₄ᵣ* ge.hdr) ∗
        memRegion u.regs.rax.toBitVec (8 * tabWords (cOf a.a.p ge.i).2) ∗
        (KCells T.V a.S a.B ge.x ∗ KnotWords a.S a.lim ge.φ false ∗ IbRoom a.S a.rb ge.rt a.rl ∗
          memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ ROCells a.a.R ∗ (X ↦₆₄ᵣ* ge.e) ∗
          (u.regs.rbp.toBitVec ↦₆₄* ws) ∗
          ((u.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ R)) :
    wpS (⸨prog|
  movq 0(%rsp), %rcx
  movl 0(%rcx), %edx
  movl %edx, 0(%rax)
  movl 8(%rcx), %edx
  movl %edx, 4(%rax)
  movl 12(%rbx), %edx
  movq %rdx, 8(%rax)
  movl 8(%rcx), %edx
  testl $1, %edx
  je ib_block_tables__even
  movl $0, 16(%rax,%rdx,4)⸩)
      (fun s' => Runs (Host.addrOf (k + List.length BlockTablesCode.b0 + List.length BlockTablesCode.b1)) s'
        ((cuts2 T FA nd a R ra t).Tgt ((blockTablesKW T FA (64 + nd)).Outcome 0 a R ra t)
          (2 * (a.a.p.members.length - ge.i) + 2)))
      (fun a_1 s' => Runs a_1 s'
        ((cuts2 T FA nd a R ra t).Tgt ((blockTablesKW T FA (64 + nd)).Outcome 0 a R ra t)
          (2 * (a.a.p.members.length - ge.i) + 2)))
      u (SepProp.Satisfies P) := by
  obtain ⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
    hdone, hlvb, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hroom⟩ := id hC
  obtain ⟨-, hra, hRacc, harea⟩ := id hacc
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + (64 + nd)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : u.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (u.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := u.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = u.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  obtain ⟨hhl, -, hNP, -, -, -, -⟩ := id hH
  have hnF32 : (cOf a.a.p ge.i).2 < 2 ^ 32 := by rw [← hc1]; exact (lo32 ge.cw 1).isLt
  have hin' : InRO a.a.R u.regs.rbx.toBitVec ge.hdr := by rw [hrbx]; exact hin
  have hrh : RdOK u.regs.rbx.toBitVec (8 * ge.hdr.length) := ro_acc hRacc hin'
  have hhl8 : 8 < ge.hdr.length := by rw [hhl]; decide
  have hrc : RdOK Y (8 * ge.cw.length) := ro_acc hRacc hcwIn
  have hcwl2 : 2 < ge.cw.length := by rw [hcwl]; decide
  rw [tab_split _ _ hnF32] at hP
  refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono hP hm) ?_
  generalize hFR : (KCells T.V a.S a.B ge.x ∗ KnotWords a.S a.lim ge.φ false ∗ IbRoom a.S a.rb ge.rt a.rl ∗
          memRegion a.lo (u.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ ROCells a.a.R ∗ (X ↦₆₄ᵣ* ge.e) ∗
          (u.regs.rbp.toBitVec ↦₆₄* ws) ∗
          ((u.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((u.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
          ((u.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ R) = FR
  generalize hM4 : memRegion (u.regs.rax.toBitVec + 16#64) (4 * (cOf a.a.p ge.i).2) = M4
  generalize hM5 : memRegion (u.regs.rax.toBitVec + 16#64 + BitVec.ofNat 64 (4 * (cOf a.a.p ge.i).2))
    (4 * ((cOf a.a.p ge.i).2 % 2)) = M5
  refine wpS_tab_head (fun c0 f0 q0 => ?_)
  replace hY := hY.symm
  replace hX := hX.symm
  have hR0 : RdOK Y 4 := RdOK.within hrc (by rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; lia)
  have hR8 : RdOK (Y + 8#64) 4 := hrc.sub 8 4 (by lia)
  have hR12 : RdOK (u.regs.rbx.toBitVec + 12#64) 4 := hrh.sub 12 4 (by lia)
  have hW0 : WrOK u.regs.rax.toBitVec 4 :=
    WrOK.within hwt (by rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; unfold tabWords; lia)
  have hW4 : WrOK (u.regs.rax.toBitVec + 4#64) 4 := hwt.sub 4 4 (by unfold tabWords; lia)
  have hW8 : WrOK (u.regs.rax.toBitVec + 8#64) 8 := hwt.sub 8 8 (by unfold tabWords; lia)
  have hw1 : (BitVec.setWidth 32 (ge.cw.getD 1 0#64)).toNat = (cOf a.a.p ge.i).2 := hc1
  have hrdx : (BitVec.setWidth 64 (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0))).toNat = (cOf a.a.p ge.i).2 := by
    rw [BitVec.ushiftRight_zero, u32_toNat]; exact hc1
  have hcv : (BitVec.setWidth 32 (ge.cw.getD 0 0#64 >>> 0)).toNat = (cOf a.a.p ge.i).1.name := by
    rw [BitVec.ushiftRight_zero]; exact hc0
  have hfv : (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0)).toNat = (cOf a.a.p ge.i).2 := by
    rw [BitVec.ushiftRight_zero]; exact hc1
  have hpv : (BitVec.setWidth 64 (BitVec.setWidth 32 (ge.hdr.getD 1 0#64 >>> 32))).toNat = a.a.p.nP := by
    rw [u32_toNat]; exact hNP
  have heX : InRO a.a.R X ge.e := by rw [← hX]; exact heIn
  have hcs' : InRO a.a.R (CsAddr ge.hdr ge.e 0) ge.cw := by rw [hY]; exact hcwIn
  xstep 10
  case ht =>
    rename_i hev
    have hev' : BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0) &&& 1#32 = 0#32 := by assumption
    have hpar : (cOf a.a.p ge.i).2 % 2 = 0 := by
      have h1 := congrArg BitVec.toNat hev'
      rw [and1_toNat, BitVec.ushiftRight_zero, hw1] at h1
      exact h1
    clear hev hev'
    xrun hk
    xcut (.even ge)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
        hdone, hlvb, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hroom⟩, hlt, hpa, hsc, heIn, hel, hname, hcs', hcwl, hc0, hc0t,
        hc1, hr13.trans hX.symm, hrax, hY.symm, hrdx, hrt, hta, hta8⟩
    · subst hFR hM4 hM5
      have hm1 := give_sat hcwIn (Satisfies.mono (Q := (Y ↦₆₄ᵣ* ge.cw) ∗ (ROCells a.a.R ∗ _)) (by xent) hm)
      have hm2 := give_sat hin' (Satisfies.mono (Q := (u.regs.rbx.toBitVec ↦₆₄ᵣ* ge.hdr) ∗ (ROCells a.a.R ∗ _))
        (by xent) hm1)
      have hm3 := give_sat heX (Satisfies.mono (Q := (X ↦₆₄ᵣ* ge.e) ∗ (ROCells a.a.R ∗ _)) (by xent) hm2)
      have hm4 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _))
        (Satisfies.mono (Q := (u.regs.rsp.toBitVec ↦₆₄ Y) ∗ _) (by xent) hm3)
      rw [hpar, show 4 * 0 = 0 from rfl, memRegion_zero] at hm4
      refine sat_ex_pure ⟨ws, BitVec.setWidth 32 (ge.cw.getD 0 0#64 >>> 0),
        BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0),
        BitVec.setWidth 64 (BitVec.setWidth 32 (ge.hdr.getD 1 0#64 >>> 32)), []⟩
        ⟨hEF.1, hEF.2, hcv, hfv, hpv, by simp only [List.length_nil]; lia⟩ ?_
      delta TabCells LCells
      dsimp only
      rw [← hrax, w32_nil]
      xsep hm4
    · show 2 * (a.a.p.members.length - ge.i) + 1 < 2 * (a.a.p.members.length - ge.i) + 2
      lia
  · rename_i hodd
    have hodd' : (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0) &&& 1#32 == 0#32) = false := by assumption
    have hpar : (cOf a.a.p ge.i).2 % 2 = 1 := by
      have h0 := beq_eq_false_iff_ne.1 hodd'
      have h1 : (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0) &&& 1#32).toNat ≠ 0 :=
        fun h => h0 (BitVec.eq_of_toNat_eq h)
      rw [and1_toNat, BitVec.ushiftRight_zero, hw1] at h1
      lia
    clear hodd hodd'
    have haddr : u.regs.rax.toBitVec + 16#64 + BitVec.ofNat 64 (4 * (cOf a.a.p ge.i).2) =
        u.regs.rax.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0)) * 4#64 + 16#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrdx]
      lia
    have hWp : WrOK (u.regs.rax.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0)) * 4#64 +
        16#64) 4 := by
      refine hwt.within ?_
      rw [BitVec.add_assoc, bv_add_sub_cancel_left]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hrdx]
      unfold tabWords; lia
    subst hM5
    rw [hpar, show 4 * 1 = 4 from rfl]
    refine wpS_front4 haddr (by xent) (fun v5 => ?_)
    xstep 1
    xrun hk
    xcut (.even ge)
    · refine ⟨⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
        hdone, hlvb, hrep, hgeo, hka, hext, hφ, hext_pk, hrt0, hroom⟩, hlt, hpa, hsc, heIn, hel, hname, hcs', hcwl, hc0, hc0t,
        hc1, hr13.trans hX.symm, hrax, hY.symm, hrdx, hrt, hta, hta8⟩
    · subst hFR hM4
      have hm1 := give_sat hcwIn (Satisfies.mono (Q := (Y ↦₆₄ᵣ* ge.cw) ∗ (ROCells a.a.R ∗ _)) (by xent) hm)
      have hm2 := give_sat hin' (Satisfies.mono (Q := (u.regs.rbx.toBitVec ↦₆₄ᵣ* ge.hdr) ∗ (ROCells a.a.R ∗ _))
        (by xent) hm1)
      have hm3 := give_sat heX (Satisfies.mono (Q := (X ↦₆₄ᵣ* ge.e) ∗ (ROCells a.a.R ∗ _)) (by xent) hm2)
      have hm4 := Satisfies.mono (sepConj_mono_left (pointsTo64_memRegion _ _))
        (Satisfies.mono (Q := (u.regs.rsp.toBitVec ↦₆₄ Y) ∗ _) (by xent) hm3)
      refine sat_ex_pure ⟨ws, BitVec.setWidth 32 (ge.cw.getD 0 0#64 >>> 0),
        BitVec.setWidth 32 (ge.cw.getD 1 0#64 >>> 0),
        BitVec.setWidth 64 (BitVec.setWidth 32 (ge.hdr.getD 1 0#64 >>> 32)), [0#32]⟩
        ⟨hEF.1, hEF.2, hcv, hfv, hpv, by simp only [List.length_cons, List.length_nil]; lia⟩ ?_
      delta TabCells LCells
      dsimp only
      rw [← hrax, w32_one, w32_nil, haddr]
      xsep hm4
    · show 2 * (a.a.p.members.length - ge.i) + 1 < 2 * (a.a.p.members.length - ge.i) + 2
      lia

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
