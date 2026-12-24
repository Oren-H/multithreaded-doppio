import ConLecheX86.F2.Walk.Parse
import ConLecheX86.F2.Walk.TextP
import ConLecheX86.F2.Compose.SketchCText
import ConLecheX86.F2.Compose.FrPost.AreasJunction
import ConLecheX86.F2.Again.Exits
import ConLecheX86.Prove.F0.GiveUp
import ConLecheX86.Prove.F0.Exits
import ConLecheX86Text.F0Exits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Walk.Parse

open ConLecheX86.Prove.F9.ClCheck (zbytes padOf zb_region pre_frame pre_frame2 keep_tail ret_tail drop_two wr_at
  addr_boot addr_zero ArgCells saved0 exitCells_def exit_cells_open carve boot_of_ult wr_from callPre_def
  BootOK Wof Lof RO3 GrantAcc Cut ExitsAt wbase_aligned)
open ConLecheX86.F2.Prove.F9.ClCheck (Gaps block0 gapOffs ArgCellsOfW)
open ConLecheX86.Prove.F9.ClCheckCap (FrontOutRE frontOutE_eq)
open ConLecheX86.F2.Prove.F9.ClCheckCap (PartsCE)
open ConLecheX86.Check (CallArgs ClaimAcc PureAccepts callPre bytesOf SliceOk)
open ConLecheX86.Prove.F9.Top
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.C (PartsF2 KeepCells)
variable [XHost]
open ConLecheX86.Prove.Exit (GiveUpAt Saved ExitCells)
open ConLecheX86.Prove.F9.Decl (room StackCells)
open ConLecheX86.Prove.F9.Flush (FlushI)

attribute [local irreducible] ConLecheX86.F2.Prove.F9.ClCheck.Gaps

omit [XHost] in
theorem boot_split (w : BitVec 64) :
    zbytes (w + 4096#64) 2093048 ⊢ zbytes (w + 4096#64) 2093016 ∗ memRegion (w + 2097112#64) 32 := by
  rw [show (2093048 : Nat) = 2093016 + 32 from rfl, ConLecheX86.Prove.F9.ClCheck.zbytes_split,
    show w + 4096#64 + BitVec.ofNat 64 2093016 = w + 2097112#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
  exact sepConj_mono_right (zb_region _ 32)

omit [XHost] in
theorem addr_boot32 (a : BitVec 64) : a + 2097152#64 - 8 - BitVec.ofNat 64 32 = a + BitVec.ofNat 64 2097112 := by
  ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

omit [XHost] in
theorem ac_out (a b c d r : SepProp) : a ∗ (b ∗ (c ∗ (d ∗ r))) = (a ∗ b ∗ c ∗ d) ∗ r := by ac_rfl

/-- **The end of an exit is `cl_parse`'s return**, with the answer 1, 2 or 3 (not 4, so the post is `anyHeap`). -/
theorem exit_tgt {code ro : Program} {k0 k1 : Nat} {J : CallArgs → SepProp} {x : CallArgs} {R : SepProp} {ra : Int64} {t s' : MachineData} {S : BitVec 64} {w : Saved} {F : SepProp} {n : Nat}
    {st : MachineState} {v : BitVec 64} (hv : v = 1#64 ∨ v = 2#64 ∨ v = 3#64) (hp : ConLecheX86.Prove.Exit.ExitPost v S w ra.toBitVec F s' st) (hw : w.Of t) (hdf : s'.df = false)
    (hkept : Kept t s') (hF : ExitCells S w ∗ F ⊢ anyHeap ∗ R) :
    (cutsP code ro k0 k1 J x R ra t).Tgt ((clParseC code ro k0 k1 J).Outcome 0 x R ra t) n st := by
  obtain ⟨hpc, hret, hk, hax⟩ := ConLecheX86.Prove.Exit.ExitPost.ret hp hw hdf hkept (Q := anyHeap ∗ R) hF
  rw [Int64.ofBitVec_toBitVec] at hpc hret
  have hne : st.data.noMem.regs.rax.toBitVec ≠ ANS_PARSED := by
    show st.data.regs.rax.toBitVec ≠ 4#64
    rw [hax]; rcases hv with rfl | rfl | rfl <;> decide
  refine Or.inl (Or.inl ⟨hpc, ?_, hk, ?_⟩)
  · have hpost : (clParseC code ro k0 k1 J).post x t.noMem st.data.noMem = anyHeap := by
      show (if _ then _ else _) = _
      rw [ite_eq_right hne]
    rw [hpost]; exact hret
  · show 1 ≤ st.data.regs.rax.toNat ∧ st.data.regs.rax.toNat ≤ 4
    have : st.data.regs.rax.toBitVec = v := hax
    rcases hv with rfl | rfl | rfl <;> (rw [← UInt64.toNat_toBitVec, this]; decide)

/-- **The layout's give-up**: it goes to the exit that asks nothing. -/
theorem exit_contL (X : ConLecheX86.F2.Again.ExitsAt) {code ro : Program} {k0 k1 : Nat} {J : CallArgs → SepProp} {x : CallArgs}
    {R : SepProp} {ra : Int64}
    {t e s' : MachineData} {a' : Int64} {S : BitVec 64} {w : Saved} {A Y : SepProp} {n : Nat}
    (hg : ConLecheX86.Prove.Exit.LeaveAt e a' s') (hS : e.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hw : w.Of t) (hkept : Kept t e)
    (hm : s'.dmem ⊨ anyHeap ∗ (A ∗ (ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (Y ∗ R))))) :
    Runs a' s' ((cutsP code ro k0 k1 J x R ra t).Tgt ((clParseC code ro k0 k1 J).Outcome 0 x R ra t) n) := by
  have hm' : s'.dmem ⊨ ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ ((anyHeap ∗ A) ∗ (Y ∗ R))) := by
    refine Satisfies.mono ?_ hm
    xent
  obtain ⟨rfl, h14, -, hdf, hk⟩ := hg
  have h14' : s'.regs.r14.toBitVec = S := by rw [h14]; exact hS
  refine (ConLecheX86.F2.Again.leave_runs X.hl (s0 := s') h14' rfl hrS hrR hm').mono fun st hp => ?_
  refine exit_tgt (Or.inr (Or.inr rfl)) hp hw hdf (ConLecheX86.Prove.Exit.kept_trans hkept hk) ?_
  rw [← sepConj_assoc, ← sepConj_assoc]
  exact sepConj_mono_left (entails_anyHeap _)

theorem exit_contOff (X : ConLecheX86.F2.Again.ExitsAt) {code ro : Program} {k0 k1 : Nat} {J : CallArgs → SepProp} {x : CallArgs}
    {R : SepProp} {ra : Int64}
    {t e s' : MachineData} {a' : Int64} {S : BitVec 64} {w : Saved} {A Y : SepProp} {n : Nat}
    (hg : GiveUpAt e a' s') (hS : e.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hf : RdOK (S + 57741312#64) 8) (hrR : RdOK w.ersp 8)
    (hw : w.Of t) (hkept : Kept t e) (hA : A ⊢ ((S + 57741312#64) ↦₆₄ 0#64) ∗ anyHeap)
    (hm : s'.dmem ⊨ anyHeap ∗ (A ∗ (ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (Y ∗ R))))) :
    Runs a' s' ((cutsP code ro k0 k1 J x R ra t).Tgt ((clParseC code ro k0 k1 J).Outcome 0 x R ra t) n) := by
  have hm' : s'.dmem ⊨ ExitCells S w ∗ ((w.ersp ↦₆₄ ra.toBitVec) ∗ (ConLecheX86.F2.Again.Flag S 0#64 ∗ ((anyHeap ∗ anyHeap) ∗ (Y ∗ R)))) := by
    refine Satisfies.mono ?_ (Satisfies.mono (sepConj_mono_right (sepConj_mono_left hA)) hm)
    unfold ConLecheX86.F2.Again.Flag
    xent
  refine (ConLecheX86.F2.Again.runs_off X.hr X.hd X.he X.hl hg hS hrS hf hrR hm').mono fun st ⟨v, hv, hp⟩ => ?_
  exact exit_tgt hv hp hw hg.2.2.2.1 (ConLecheX86.Prove.Exit.kept_trans hkept hg.2.2.2.2) (entails_trans (Entails.of_eq (ac_out _ _ _ _ _)) (sepConj_mono_left (entails_anyHeap _)))

variable [ConLecheX86.F2.Flush.Tiers.SecondRun]

set_option maxHeartbeats 4000000 in
theorem r_parse {k : Nat} (hk : XInfixAt codeP k) {code' ro : Program} {k0 k1 : Nat} (P : PartsF2 code' ro k0 k1)
    (X : ConLecheX86.F2.Again.ExitsAt) (x : CallArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsP code' ro k0 k1 (JPar P) x R ra t).Region ((clParseC code' ro k0 k1 (JPar P)).Outcome 0 x R ra t)
      .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hcin, hapart⟩, hacc, hal⟩ := hpre
  obtain ⟨hrI, hrP, hrW, hwW, hrR, hwR, hrImg⟩ := hacc
  xrun hk
  · rename_i hge
    obtain ⟨hdi, hsi, hdx, hcx, hw8, hr9, hsI, hsP, hsW, -⟩ := hcin
    obtain ⟨GR, hg1, hg2⟩ := gaps_split (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)
    have hboot8 : (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat + 2097152 ≤ s.regs.r9.toBitVec.toNat := boot_of_ult _ _ hge
    have hwl : x.wlen < 2 ^ 64 := hr9 ▸ s.regs.r9.toBitVec.isLt
    have hboot : (padOf x.work).toNat + 2097152 ≤ x.wlen := by
      rw [← hw8, ← hr9]; exact hboot8
    have hbootR : (padOf s.regs.r8.toBitVec).toNat + 2097152 ≤ x.wlen := by rw [hw8]; exact hboot
    have hwW8 : WrOK s.regs.r8.toBitVec x.wlen := hw8 ▸ hwW
    have hwF := wr_from s.regs.r8.toBitVec hwW8 (by rw [hw8]; lia)
    have hent : (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ callPre code' ro k0 k1 x ∗ R ⊢
        (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 8#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 16#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 24#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 32#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 40#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 48#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 64#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 512#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 520#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 1208#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 1408#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 1416#64) ↦₆₄ 0#64) ∗
          ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 1424#64) ↦₆₄ 0#64) ∗
          (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 4088#64) ↦₆₄ 0#64) ∗ GR ∗
          zbytes (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 4096#64) 2093016 ∗
          memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 2097112#64) 32 ∗
          memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 2097144#64) 8 ∗
          zbytes (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec + 2097152#64)
            (x.wlen - (padOf s.regs.r8.toBitVec).toNat - 2097152) ∗
          zbytes s.regs.r8.toBitVec (padOf s.regs.r8.toBitVec).toNat ∗
          RO3 code' ro k0 k1 x ∗ R)) := by
      rw [callPre_def, show pointsToBytes x.work (List.replicate x.wlen 0#8) = zbytes x.work x.wlen from rfl,
        carve _ _ hboot, ← hw8]
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (block0P _ hg1)))))))) ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
          (zb_region _ 8)))))))))) ?_
      refine entails_trans (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (boot_split _))))))))) ?_
      simp only [RO3, exitCells_def, ArgCells, saved0]
      xent
    refine wpS_conseq (M' := SepProp.Satisfies _) (fun m hm => Satisfies.mono hent hm) ?_
    xrun hk
    have hWofE : Wof x = s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) := by
      show x.work + padOf x.work = _; rw [← hw8]
    have hLofE : (BitVec.ofNat 64 (Lof x) : BitVec 64) = s.regs.r9.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; lia), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show x.wlen - (padOf x.work).toNat < 2 ^ 64; lia)]
      show x.wlen - (padOf x.work).toNat = s.regs.r9.toNat - _
      rw [hr9, ← hw8]
    have hsiE : BitVec.ofNat 64 x.b.size = s.regs.rsi.toBitVec := by
      rw [← hsi]; exact BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)
    have hPA : ConLecheX86.Hand.Own.PinCells.PinsAt x := ⟨hdx, hcx⟩
    have hA : ArgCellsOfW x = ArgCells (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) 4611686018427387904#64 (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32))
        s.regs.rsi.toBitVec (s.regs.r9.toBitVec - BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) s.regs.rdi.toBitVec 0#64
        0#64 := by
      simp only [ArgCellsOfW]; rw [hWofE, hLofE, hsiE, hdi]
    have hWal := wbase_aligned s.regs.r8.toBitVec x.wlen (hw8 ▸ hsW) (by lia)
    have hWn : (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat = s.regs.r8.toBitVec.toNat + (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat := hWal.1
    have hWa : (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat % 2 ^ 21 = 0 := hWal.2
    have hsW8 : s.regs.r8.toBitVec.toNat + x.wlen ≤ 2 ^ 64 := hw8 ▸ hsW
    let wS : Saved := ⟨s.regs.rsp.toBitVec, s.regs.rbx.toBitVec, s.regs.rbp.toBitVec, s.regs.r12.toBitVec,
      s.regs.r13.toBitVec, s.regs.r14.toBitVec, s.regs.r15.toBitVec⟩
    let Z2 : SepProp := zbytes (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) + 2097152#64) (x.wlen - (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat - 2097152)
    let Junk : SepProp := zbytes (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) + 4096#64) 2093016 ∗ zbytes s.regs.r8.toBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat
    let Junk2 : SepProp := zbytes s.regs.r8.toBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat
    have hLz : Lof x - 2097152 = x.wlen - (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat - 2097152 := by
      unfold Lof; rw [← hw8]
    have hZr : zbytes (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32) + 2097152#64) (x.wlen - (BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)).toNat - 2097152) =
        P.ArenaZ x ∗ P.ZRest x := by
      rw [← P.arena_split x hboot, hWofE, hLz]
    have hwL : WrOK (Wof x) (Lof x) := by
      show WrOK (x.work + padOf x.work) (x.wlen - (padOf x.work).toNat); rw [← hw8]; exact hwF
    have hwS : wS.Of t := ⟨congrArg (·.toBitVec) hsp, congrArg (·.toBitVec) hsaved.1,
        congrArg (·.toBitVec) hsaved.2.1, congrArg (·.toBitVec) hsaved.2.2.1,
        congrArg (·.toBitVec) hsaved.2.2.2.1, congrArg (·.toBitVec) hsaved.2.2.2.2.1,
        congrArg (·.toBitVec) hsaved.2.2.2.2.2⟩
    have hr56 : RdOK (Wof x) 56 := hWofE ▸ RdOK.of_wr (wr_at hwF 0 56 (by lia) (addr_zero _))
    xcallHe P.el with (P.elx x) (frame := F1)
    case F1 => exact P.ElF x ∗ (ExitCells (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) wS ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((P.ZRest x ∗ (RO3 code' ro k0 k1 x ∗ Junk)) ∗ R)))
    case hmem =>
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (pre_frame
        (P.el_pre x _ ?h14 hboot))))
      case h14 => rw [hWofE]; rfl
      rw [hA, hWofE, hZr]
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
        (sepConj_mono_right (sepConj_mono_left hg2)))))
      simp only [ArgCells, exitCells_def, Junk, wS]
      xnormt
      xent
    case hd => lia
    case hal =>
      show (_ + 2097152#64 : BitVec 64).toNat % 16 = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      lia
    case hdf => exact hdf
    case hargs =>
      exact P.el_args x _ (by rw [hWofE]; rfl) hboot hsW (by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt) hwl
    case hacc => exact P.el_acc x _ (by rw [hWofE]; rfl) hboot hwL
    case hstk =>
      have hw := wr_at hwF 2097112 40 (by lia) (addr_boot32 _)
      exact ⟨RdOK.of_wr hw, hw⟩
    case hend =>
      intro ra' a' s' hends hm'
      have hg := P.el_ends _ _ _ _ hends
      exact exit_contL X (s' := s') (w := wS) (S := Wof x) (A := P.ElF x) (Y := P.ZRest x ∗ (RO3 code' ro k0 k1 x ∗ Junk)) hg
        (by rw [hWofE]; rfl) hr56 hrR hwS hkept (by rw [hWofE]; exact hm')
    case hret =>
      intro s1 hres1
      obtain ⟨hok, hpost⟩ := P.el_post x _ _ (by rw [hWofE] <;> rfl) hres1
      have hhole := P.hole x hboot hok
      rw [hWofE, hLz] at hhole
      rw [hWofE] at hpost
      refine wpS_conseq (M' := SepProp.Satisfies ((((s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) + 1216#64) ↦₆₄ P.top x) ∗
          (((s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) + 2144#64) ↦₆₄ P.B x) ∗ (P.ElOut x ∗
          (memRegion (P.top x - 8#64) 8 ∗ (P.Hole x ∗ (RO3 code' ro k0 k1 x ∗ (ExitCells (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) wS ∗
          ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ (Junk ∗ R))))))))))
        (fun m hm => Satisfies.mono ?_ hm) ?_
      · refine entails_trans drop_two ?_
        refine entails_trans (sepConj_mono_right (pre_frame2 hpost)) ?_
        refine entails_trans (sepConj_mono_right (sepConj_mono_right ConLecheX86.F2.Prove.F9.ClCheckCap.rejoin)) ?_
        rw [← hZr]
        refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
          (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left hhole))))))) ?_
        xent
      xrun hk
      obtain ⟨hSA, hroom, htal, hw8t⟩ := P.stk x hboot hok hsW hwW
      xcallHe P.fr with (P.frx x) (frame := F2)
      case F2 => exact P.FrF x ∗ (ExitCells (s.regs.r8.toBitVec + BitVec.setWidth 64 (BitVec.setWidth 32 (-s.regs.r8.toBitVec) &&& 2097151#32)) wS ∗ ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((anyHeap ∗ Junk2) ∗ R)))
      case hmem =>
        refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_right
          (pre_frame (P.fr_pre x _ ?h14 ?h15 ?hsp hok hboot hsW hPA))))
        case h14 => rw [hWofE] <;> rfl
        case h15 => rfl
        case hsp => rfl
        rw [hWofE]
        simp only [Junk, Junk2]
        xnormt
        xent
      case hd => exact Nat.zero_le _
      case hal => exact htal
      case hdf => rfl
      case hargs =>
        exact P.fr_args x _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsI hsP hsW
          (by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt) hPA
      case hacc =>
        exact P.fr_acc x _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsW ⟨hrI, hrP, hrW, hwW, hrImg⟩ hPA
      case hstk =>
        have h0 : WrOK (P.top x - 8#64 - 0#64) (0 + 8) := by simpa using hw8t
        exact ⟨RdOK.of_wr h0, h0⟩
      case hend =>
        intro ra' a' s' hends hm'
        have hg := P.fr_ends _ _ _ _ hends
        exact exit_contOff X (s' := s') (w := wS) (S := Wof x) (A := P.FrF x) (Y := anyHeap ∗ Junk2) hg
          (by rw [hWofE] <;> rfl) hr56 (RdOK.of_wr (hwL.sub 57741312 8 (P.again_in x hok))) hrR hwS hkept (P.fr_off x) (by rw [hWofE]; simpa only [sepConj_assoc] using hm')
      case hret =>
        intro s2 hres2
        have hfo := P.fr_post2 x _ _ (by rw [hWofE] <;> rfl) rfl rfl hok hboot hsI hsP hsW
          (by rw [← hsi]; exact s.regs.rsi.toBitVec.isLt)
          (by rw [hcx]; exact ConLecheX86.Hand.Own.PinConst.pnLen_lt)
          ⟨hrI, hrP, hrW, hwW, hrImg⟩ hres2 hPA
        refine wpS_conseq (M' := SepProp.Satisfies _)
          (fun m hm => Satisfies.mono (sepConj_mono_right (sepConj_mono_right (pre_frame2 hfo))) hm) ?_
        have hWofP : Wof x = s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec := hWofE
        have hKC : KeepCells x (P.top x) (P.B x) ⊢
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
            memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) 8 ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
            ConLecheX86.F2.Compose.Again0 (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) := by
          unfold KeepCells
          rw [← memRegion_eight, hWofP]
          try exact entails_refl _
        have hECback :
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
            (memRegion (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) 8 ∗
              memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) 8) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
            memRegion (P.top x - 8#64) 8 ⊢ ExtraCells x (P.top x) (P.B x) := by
          unfold ExtraCells
          rw [hWofP]
          exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (region56_back _)))
        have hAg : ConLecheX86.F2.Compose.Again0 (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) ⊢ ConLecheX86.F2.Compose.Again0 (Wof x) := by
          rw [hWofP]; exact entails_refl _
        have HJ := entails_trans (sepConj_mono_right (sepConj_mono hECback hAg)) (ConLecheX86.F2.Compose.FrPost.AreasJunction.ja_supportedIn P x hboot hsW hok)
        refine wpS_conseq (M' := SepProp.Satisfies (anyHeap ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) ↦₆₄ s.regs.rsp.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 8#64) ↦₆₄ s.regs.rbx.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 40#64) ↦₆₄ s.regs.r14.toBitVec) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 48#64) ↦₆₄ s.regs.r15.toBitVec) ∗
            ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
            (((((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1216#64) ↦₆₄ P.top x) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 2144#64) ↦₆₄ P.B x) ∗
            memRegion ((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 4088#64) 8 ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 512#64) ↦₆₄ (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 1408#64) ↦₆₄ x.inp) ∗
            (((s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec) + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
            ConLecheX86.F2.Compose.Again0 (s.regs.r8.toBitVec + padOf s.regs.r8.toBitVec)) ∗
            (SupportedIn (RegionCell code' ro k0 k1 x)
              (ConLecheX86.F2.Compose.FrPost.AreasZero.meet
                ((FrontOutRQ (P.M x).I (P.Q x) x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ P.TierIn x) ∗ anyHeap)
                (ConLecheX86.F2.Compose.FrPost.AreasZero.AreasZ x ∗ anyHeap)) ∗
            (memRegion (P.top x - 8#64) 8 ∗ R)))))))
          (fun m hm => ?_) ?_
        · rw [memRegion_zero, emp_sepConj] at hm
          refine Satisfies.mono ?_ hm
          refine entails_trans (sepConj_mono_right (sepConj_mono
            (ConLecheX86.F2.Compose.FrPost.AreasJunction.supportedIn_frontOutE_areas P x _ (by rfl))
            (sepConj_mono_left (sepConj_mono_left hKC)))) ?_
          refine entails_trans ?_ (sepConj_mono_left (entails_anyHeap (anyHeap ∗ (anyHeap ∗ Junk2))))
          simp only [exitCells_def, wS]
          xnormt
          xent
        xrun hk
        xend
        refine Or.inl ⟨rfl, ⟨?_, rfl, hsaved, ?_⟩, hkept,
          (show 1 ≤ (4#64 : BitVec 64).toNat ∧ (4#64 : BitVec 64).toNat ≤ 4 by decide)⟩
        · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
          rw [hsp]
        · apply sysv_ret_mem (by lia)
          rw [memRegion_zero, emp_sepConj, ← hsp]
          refine Satisfies.mono ?_ hm
          refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (Entails.of_eq (post_eq4 _ ?h4).symm)))
          case h4 => rfl
          refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left HJ)))
          xnormt
          xent
  ·
    xend
    refine Or.inl ⟨rfl, ⟨?_, hdf, hsaved, ?_⟩, hkept,
      (show 1 ≤ (3#64 : BitVec 64).toNat ∧ (3#64 : BitVec 64).toNat ≤ 4 by decide)⟩
    · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]
    · apply sysv_ret_mem (by lia)
      rw [memRegion_zero, emp_sepConj, ← hsp]
      refine Satisfies.mono ?_ hm
      refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (Entails.of_eq (post_ne4 _ ?h3).symm)))
      case h3 => show (3#64 : BitVec 64) ≠ ANS_PARSED; decide
      exact sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (entails_anyHeap _) (entails_refl _))

/-- **`cl_parse` meets `clParseC (JPar P)`** relative to its callees' contracts and the junction facts
(`PartsF2`) and the exits' placement (`X`), on the code typed above. -/
theorem parse_meets_code {k : Nat} (hk : XInfixAt codeP k) {code' ro : Program} {k0 k1 : Nat}
    (P : PartsF2 code' ro k0 k1) (X : ConLecheX86.F2.Again.ExitsAt) : GoalParse code' ro k0 k1 (JPar P) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cutsP code' ro k0 k1 (JPar P) x R ra t).runs_label
    (fun | .entry => r_parse hk P X x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hal⟩ hmem

end ConLecheX86.F2.Walk.Parse

namespace ConLecheX86.F2.Walk.Parse

theorem parseWalkF2 : ConLecheX86.F2.Compose.C.ParseWalkF2 := by
  intro _ _ _ k hk k0 k1 _ _ P X
  exact parse_meets_code (ConLecheX86.F2.Walk.infixP_of_tail hk) P X

end ConLecheX86.F2.Walk.Parse
