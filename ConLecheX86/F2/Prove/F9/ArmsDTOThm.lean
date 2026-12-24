import ConLecheX86.F2.Prove.F9.ArmsDTO
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Model2.CopyR
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsReadR
import ConLecheX86.Hand.Model.ResolveMark

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of kindC KArgs RecArgs room Cells StackCells AccD DeclShape)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt DeclAt CVAt LpsAt declTag)

namespace ConLecheX86.F2.Prove.F9.Arms.DTO
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.Arms

/-- The THM arm's model, step by step. -/
theorem thmMF2_of {C : CoreI} {K : ColdI C} {cv : CValH} {v : Handle} {σ σ1 σ2 σ3 σ4 : DS C}
    (h1 : checkConstantValMR C K cv false false false σ = .ok ((), σ1))
    (h2 : propMF2 C cv σ1 = .ok ((), σ2))
    (h3 : valueMR C K cv v σ2 = .ok ((), σ3))
    (h4 : installH C (.thmInfo cv) σ3 = .ok ((), σ4)) :
    thmMRF2 C K cv v σ = .ok ((), σ4) := by
  unfold thmMRF2
  simp only [h1, h2, h3, h4]

variable [XHost] (A : ArmsIR)

/-! ## `check_thm_val` -/

namespace Thm

def code : Program := ConLecheX86.F2.Prove.F9.Arms.Code.b_check_thm_val

inductive Cut | entry

def cuts (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "check_thm_val"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (armCR A 3).args x s ∧ (armCR A 3).acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((armCR A 3).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hP : (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check"))
    (hI : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (x : KArgs A.toIface) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts A x R ra t).Region ((armCR A 3).Outcome 0 x R ra t) .entry := by
  rcases x with ⟨S, B, d, σ, g, kk, r, lo⟩
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hdi, hkn, hk32, hshape, ⟨hrec, hown⟩, hRL, hlo, hneed, hcurOK⟩, htag⟩,
    ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  have hlive := rl_liveR A hRL
  have htg : declTag r = 3 := htag 3 rfl
  cases r <;> simp only [declTag] at htg <;> (try lia)
  rename_i cv v
  have hdn : ((A.C.store σ.core).decNs cv.lps).isSome :=
    decD_lps (A.rl_dec hRL) (Or.inr (Or.inr (Or.inl ⟨v, rfl⟩)))
  dsimp only at hdi hkn hk32 hshape hneed hsa hdacc hacc hrec hlive hlo
  subst h14 h15
  change RecAt d.dw d.bw d.top kk (.thmDecl cv v) at hrec
  change RecLiveR A σ (.thmDecl cv v) at hlive
  change A.LoOK g lo at hlo
  change A.Acc _ _ at hacc
  have hrec0 := hrec
  obtain ⟨hw0, ⟨hname, hlps, hty⟩, hval, hw3⟩ := hrec
  obtain ⟨⟨hlvn, hlvt⟩, hlvv, hdv⟩ := hlive
  rw [pre_eq]
  simp only [DeclCells] at ⊢
  change lo.toNat + 4096 ≤ s.regs.rsp.toBitVec.toNat at hneed
  rw [← hsp]
  rw [stack_split lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have hshape0 := hshape
  obtain ⟨hncap, hdwl, hcap⟩ := hshape
  obtain ⟨hwS, hwD, hwB⟩ := hdacc
  have hst : StackAt 48 s.regs.rsp.toBitVec := hsa.guard (by lia)
  obtain ⟨hrd48, hwr48⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw40 : WrOK (s.regs.rsp.toBitVec - 40#64) 8 := hwr48.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hnm := A.live_lt hlvn.1
  have hvl := A.live_lt hlvv
  have htl := A.live_lt hlvt.1
  have hz : BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = BitVec.ofNat 64 kk := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
  have hsh : BitVec.ofNat 64 kk <<< 5 = BitVec.ofNat 64 (32 * kk) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; lia
  xrun hk
  rw [hz, hsh]
  xrun hk
  have hk4 : 4 * kk + 3 < d.dw.length := by lia
  have e0w : (BitVec.ofNat 64 (32 * kk)).toNat / 8 = 4 * kk := by
    simp only [BitVec.toNat_ofNat]; lia
  have e8 : (BitVec.ofNat 64 (32 * kk) + 8#64).toNat / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e16 : (BitVec.ofNat 64 (32 * kk) + 16#64).toNat / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e12a : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) / 8 = 4 * kk + 1 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e12b : ((BitVec.ofNat 64 (32 * kk)).toNat + 12) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20a : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) / 8 = 4 * kk + 2 := by
    simp only [BitVec.toNat_ofNat]; lia
  have e20b : ((BitVec.ofNat 64 (32 * kk)).toNat + 20) % 8 = 4 := by
    simp only [BitVec.toNat_ofNat]; lia
  simp only [e0w, e8, e16, e12a, e12b, e20a, e20b]
  have hL : d.bb + BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4))) <<< 3 =
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    have h1 := hi32_toNat (d.dw.getD (4 * kk + 1) 0#64)
    have h2 := (d.dw.getD (4 * kk + 1) 0#64).isLt
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at h1 ⊢
    rw [Nat.mod_eq_of_lt (a := (d.dw.getD (4 * kk + 1) 0#64 >>> (8 * 4)).toNat % 2 ^ 32) (by lia), h1]
    lia
  rw [hL]
  have hnameW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 1) 0#64))).toNat = cv.name := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hname
  have htyW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64))).toNat = cv.type := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia)]; exact hty
  have hvalW : (BitVec.setWidth 64 (BitVec.setWidth 32 (d.dw.getD (4 * kk + 2) 0#64 >>> (8 * 4)))).toNat = v := by
    have := hi32_toNat (d.dw.getD (4 * kk + 2) 0#64)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by lia), this]; exact hval
  have hlpsL := A.lps_at s.regs.r14.toBitVec s.regs.r15.toBitVec d _ cv.lps ⟨hncap, hdwl, hcap⟩ hlps
  have h48 : s.regs.rsp.toBitVec - 40#64 - 8 = s.regs.rsp.toBitVec - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hsa48 : StackArea lo (s.regs.rsp.toBitVec - 48#64) := hsa.below (n := 48) (by lia)
  have hn48 : lo.toNat + 4048 ≤ (s.regs.rsp.toBitVec - 48#64).toNat := by
    have := s.regs.rsp.toBitVec.isLt; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hstk48 : StackAt 0 (s.regs.rsp.toBitVec - 48#64) := hsa48.guard (by lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  have hcurL : σ.cur < 2 ^ 32 := A.cur_lt hcurOK
  have hcurW : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.rdi.toBitVec >>> 32))).toNat = σ.cur := rdi_high hdi hk32 hcurL
  have hbitW := ownB_word hw0 (by decide)
  refine wpS_mem (fun mb hmb => ?_)
  have hinvb : A.Inv σ g := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmb)
  have hbitD : ownB (d.dw.getD (4 * kk) 0#64) = true → A.K.allLPDefinedH (stOR A σ) cv.lps cv.type = some true ∧ A.K.allLPDefinedH (stOR A σ) cv.lps v = some true :=
    fun e => A.own_lp hinvb hRL (hown (of_decide_eq_true e)) (Or.inr (Or.inl rfl))
  xcallHe hN with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, lo, ⟨ownB (d.dw.getD (4 * kk) 0#64), .thmDecl cv v, cv, v, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32))⟩⟩ :
      AArgsR A PassA) (frame := F9)
  case hd => decide
  case hmem =>
    simp only [namesPassCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨trivial, hcurW, htyW, hvalW, hlpsL, Or.inr (Or.inl rfl), hRL, hcurOK, hbitW, hbitD⟩, hlo,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [namesPassCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s0 _
  simp only [namesPassCR]
  refine wpS_open1c (fun p0 hp => ?_)
  obtain ⟨hp0, hr0, hg0, hcur0⟩ := hp
  obtain ⟨σ0, g0⟩ := p0
  dsimp only at hp0 hr0 hg0 hcur0
  obtain ⟨kn, hr0, hkt, hkv⟩ : ∃ kn : Bool, s0.regs.rax.toBitVec = BitVec.ofNat 64 (8 * kn.toNat) ∧
      (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps cv.type = some true) ∧ (kn = true → A.K.allLPDefinedH (stOR A σ0) cv.lps v = some true) := by
    rcases hr0 with ⟨h, h1, h2⟩ | h
    · exact ⟨true, h, fun _ => h1, fun _ => h2⟩
    · exact ⟨false, h, (fun e => by cases e), (fun e => by cases e)⟩
  have hkind : A.P.kind (.thmDecl cv v) σ = thmMRF2 A.C A.K cv v σ0 := by rw [hp0]; rfl
  refine wpS_mem (fun mi hmi => ?_)
  have hinv0 : A.Inv σ0 g0 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by simp only [ACellsR]; xent) hmi)
  have hlo0 := A.lo_grows _ _ _ _ _ hg0 hlo
  have hlvt0 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg0 hlvt
  have hlvv0 := A.live_grows hg0 hlvv
  have hdv0 := A.dec_grows hg0 hdv
  have hlvn0 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg0 hlvn
  have hdn0 := A.ns_grows hg0 hdn
  simp only [ACellsR, DeclCells]
  xrun hk
  xcallHe hC with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ0, g0, lo,
    ⟨cv, d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), false, false, false⟩⟩ :
      AArgsR A CcvArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ccvCK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48, e16]
    exact ⟨trivial, trivial, ⟨hnameW, trivial, htyW, ⟨kn, by rw [hr0]; cases kn <;> rfl, hkt⟩, hlpsL, ⟨hlvn0, hlvt0⟩, hdn0⟩, hlo0,
      by simp only [ccvNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [ccvCK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [ccvCK, amCR]
  refine wpS_open2 (fun u1 p1 hp => ?_)
  obtain ⟨hm1, -, hg1⟩ := hp
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo0
  have hlvt1 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg1 hlvt0
  have hlvv1 := A.live_grows hg1 hlvv0
  have hdv1 := A.dec_grows hg1 hdv0
  have hlvn1 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg1 hlvn0
  obtain ⟨⟩ := u1
  have hm1' : checkConstantValMR A.C A.K cv false false false σ0 = .ok ((), p1.1) := by
    show liftC A.C (checkConstantValAtR A.C A.K (view σ0) cv false false false) σ0 = _
    rw [← hfv σ0 g0]; exact hm1
  simp only [ACellsR, DeclCells]
  xrun hk
  xcallHe hP with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p1.1, p1.2, lo, cv⟩ : AArgsR A CValH) (frame := F2)
  case hd => decide
  case hmem =>
    simp only [pcCR, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [pcCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48, e16]
    exact ⟨trivial, trivial, ⟨htyW, hlvt1⟩, hlo1, by simp only [pcNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [pcCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s2 _
  simp only [pcCR, amCR]
  refine wpS_open2 (fun u2 p2 hp => ?_)
  obtain ⟨hm2, -, hg2⟩ := hp
  obtain ⟨⟩ := u2
  have hlo2 := A.lo_grows _ _ _ _ _ hg2 hlo1
  have hlvt2 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg2 hlvt1
  have hlvv2 := A.live_grows hg2 hlvv1
  have hdv2 := A.dec_grows hg2 hdv1
  have hlvn2 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg2 hlvn1
  simp only [ACellsR, DeclCells]
  xrun hk
  refine wpS_mem (fun mi hmi => ?_)
  have hinvP : A.Inv p2.1 p2.2 := A.inv_of _ _ _ _ _ _ (Satisfies.mono (by xent) hmi)
  xcallHe hV with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p2.1, p2.2, lo, ⟨cv,
      d.bb + BitVec.ofNat 64 (8 * ((d.dw.getD (4 * kk + 1) 0#64).toNat / 2 ^ 32)), v⟩⟩ :
        AArgsR A VcArgs) (frame := F3)
  case hd => decide
  case hmem =>
    simp only [vcK, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    rw [e16, e20a, e20b]
    exact ⟨trivial, trivial, ⟨trivial, htyW, hvalW, ⟨kn, by rw [hr0]; cases kn <;> rfl, fun e => A.lp_grows hinv0 hinvP (A.grows_trans hg1 hg2) hdn0 hdv0 (hkv e)⟩, hlpsL, hlvt2, ⟨hlvv2, hdv2⟩⟩, hlo2,
      by simp only [vcKNeed, calleeNeed]; lia⟩
  case hacc =>
    simp only [vcK, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s3 _
  simp only [vcK, amCR]
  refine wpS_open2 (fun u3 p3 hp => ?_)
  obtain ⟨hm3, -, hg3⟩ := hp
  obtain ⟨⟩ := u3
  have hlo3 := A.lo_grows _ _ _ _ _ hg3 hlo2
  have hlvt3 := ConLecheX86.F2.Prove.F9.Arms.LiveER.grows A hg3 hlvt2
  have hlvv3 := A.live_grows hg3 hlvv2
  have hdv3 := A.dec_grows hg3 hdv2
  have hlvn3 := ConLecheX86.F2.Prove.F9.Arms.LiveNR.grows A hg3 hlvn2
  xrun hk
  xcallHe hI with (⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, p3.1, p3.2, lo, ⟨kk, .thmDecl cv v⟩⟩ :
      AArgsR A RecK) (frame := F4)
  case hd => decide
  case hmem =>
    simp only [installCR, amCR, ACellsR, DeclCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [h48, memRegion_zero]; xnormt; xent
  case hal => dsimp only; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => rfl
  case hargs =>
    simp only [installCR, amCR, regsDR, RecOKR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨trivial, trivial, ⟨⟨trivial, hk32, hkn, hshape0, hrec0, ⟨⟨hlvn3, hlvt3⟩, hlvv3, hdv3⟩⟩, rfl,
      installFresh_of_ccvR hm1' rfl
        ((hkd.2.1 _ _ _ _ _ hm3).2.trans ((hkd.2.2.1 _ _ _ _ hm2).2.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').2))
        ((hkd.2.1 _ _ _ _ _ hm3).1.trans ((hkd.2.2.1 _ _ _ _ hm2).1.trans (hkd.1 _ _ _ _ _ _ _ _ hm1').1))
        (fun c hci => by simp only [installCI] at hci; cases hci; rfl),
      A.decD_grows (A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 hg3))) (A.rl_dec hRL)⟩, hlo3,
      by simp only [calleeNeed]; lia⟩
  case hacc =>
    simp only [installCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h48]
    exact ⟨⟨hacc, hwS, hwD, hwB⟩, hsa48⟩
  case hstk => simp only [Reg64s.get64, h48]; exact hstk48
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s4 _
  simp only [installCR, amCR]
  refine wpS_open2 (fun u4 p4 hp => ?_)
  obtain ⟨hm4, -, hg4⟩ := hp
  obtain ⟨⟩ := u4
  xrun hk
  xend
  refine kind_ret A (x := ⟨s.regs.r14.toBitVec, s.regs.r15.toBitVec, d, σ, g, kk, .thmDecl cv v, lo⟩)
    (σ' := p4.1) (g' := p4.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
  · rfl
  · exact hsaved
  · exact hkept
  · exact hkind.trans (thmMF2_of hm1' hm2 hm3 hm4)
  · exact A.grows_trans hg0 (A.grows_trans hg1 (A.grows_trans hg2 (A.grows_trans hg3 hg4)))
  rw [← hsp, stack_split lo s.regs.rsp.toBitVec 48 (by lia), region48]
  have h1 := Satisfies.mono (sepConj_mono_left (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))))
        (show m ⊨ (((s.regs.rsp.toBitVec - 40#64) ↦₆₄ s0.regs.rax.toBitVec) ∗ ((s.regs.rsp.toBitVec - 32#64) ↦₆₄ s.regs.r13.toBitVec) ∗
          ((s.regs.rsp.toBitVec - 24#64) ↦₆₄ s.regs.r12.toBitVec) ∗ ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbx.toBitVec)) ∗
          (memRegion (s.regs.rsp.toBitVec - 48#64) 8 ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ACellsR A s.regs.r14.toBitVec s.regs.r15.toBitVec d p4.1 p4.2 ∗
            memRegion lo ((s.regs.rsp.toBitVec - 48#64).toNat - lo.toNat)) ∗ R) from by (try simp only [ACellsR, DeclCells] at hm); simp only [ACellsR, DeclCells]; xsep hm)
  simp only [ACellsR, DeclCells] at h1 ⊢
  xsep h1

end Thm

theorem checkThmVal_meets_code {k : Nat} (hk : XInfixAt Thm.code k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hP : (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check"))
    (hI : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm")) :
    (armCR A 3).Meets 0 (Kraken.Labels.label! "check_thm_val") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (Thm.cuts A x R ra t).runs_label (fun | .entry => Thm.r_entry A hk hfv hkd hN hC hV hP hI x R ra t) .entry
    rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

theorem check_thm_val_meets_f2 {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F9.Arms.Code.declArms k) (hfv : AtDeclR A) (hkd : KeepsDeclR A)
    (hN : (namesPassCR A).Meets 0 (Kraken.Labels.label! "names_pass"))
    (hC : (ccvCK A).Meets 0 (Kraken.Labels.label! "check_constant_val"))
    (hV : (vcK A).Meets 0 (Kraken.Labels.label! "value_check"))
    (hP : (pcCR A).Meets 0 (Kraken.Labels.label! "prop_check"))
    (hI : (installCR A 3).Meets 0 (Kraken.Labels.label! "env_install_thm")) :
    (armCR A 3).Meets 0 (Kraken.Labels.label! "check_thm_val") :=
  let ⟨_, hk'⟩ := ConLecheX86.F2.Prove.F9.Arms.Code.fnThm_infix hk
  checkThmVal_meets_code A hk' hfv hkd hN hC hV hP hI

end ConLecheX86.F2.Prove.F9.Arms.DTO
