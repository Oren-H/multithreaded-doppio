import ConLecheX86.F2.Prove.F11.HoleBLib
import ConLecheX86.Prove.F11.HoleMOut
import ConLecheX86.F2.Prove.F11.RfvGoCuts

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.Prove.F11.Rfv (optH)
open ConLecheX86.Prove.F11.Rfv.HoleM (P3 grant3 P3_region stack_top)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

/-- The post of the contract from the ghost state `ls` and the answer `o`. -/
theorem post_of {V : Tables2} {dm dd : Nat} {x : RA V} {t st : MachineData} {ctx : NestCtx} {prog : List NestHole}
    {N : Nat} (hF : x.F = .holeImg ctx prog N) (ls : LS V) (o : Option Handle)
    (hmod : holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st = some (o, ls.st))
    (hrax : st.regs.rax.toBitVec.toNat = optH o) (hok : LS.OK x t.regs.r14.toBitVec ls) :
    RC x t ls ⊢ (holeC V dm dd).post x t.noMem st.noMem := by
  refine Entails.sepExists_right o (Entails.sepExists_right ls.st (Entails.sepExists_right ls.img
    (Entails.sepExists_right ls.vi (Entails.sepExists_right ls.ws (pure_intro ?_)))))
  refine ⟨fun ctx' prog' N' hF' => ?_, hrax, hok.img, hok.vok, hok.vacc, hok.grow, hok.len, hok.memo, hok.stamps,
    hok.live⟩
  rw [hF] at hF'
  cases hF'
  exact hmod

/-- **A return of `ib_nest_hole_img`**. -/
theorem out_ret {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    {ctx : NestCtx} {prog : List NestHole} {N : Nat} (hF : x.F = .holeImg ctx prog N) (ls : LS V)
    (o : Option Handle)
    (hmod : holeS ctx prog t.regs.r12.toBitVec.toNat t.regs.rdi.toBitVec.toNat x.st = some (o, ls.st))
    (hrax : st.regs.rax.toBitVec.toNat = optH o) (hok : LS.OK x t.regs.r14.toBitVec ls)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (h24 : 24 ≤ dd) (hdd : dd < 2 ^ 64)
    (hm : st.dmem ⊨ MemO dd x R ra t ls) :
    (holeC V dm dd).Outcome dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by lia)
  simp only [MemO] at hm
  rw [← sepConj_assoc (P3 t)] at hm
  exact Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (P3_region t h24 hdd)
    (sepConj_mono (post_of hF ls o hmod hrax hok) (entails_refl _)))) hm

set_option maxHeartbeats 4000000 in
theorem r_out {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat) (mw cw : List (BitVec 64))
    (nvs pvs : List (BitVec 32)) (hF : x.F = .holeImg ctx prog N) (he : EF V dm dd x t) (o : Option Handle)
    (ls : LS V) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t) (.out o ls) := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, hrax, hmod, hok⟩ := hpre
  have hdd := he.dd64
  have hstk := he.stk
  have h24 : 24 ≤ dd := by
    obtain ⟨⟨-, -, -, -, -, -, -, -, -, hlim48, hroom⟩, -, -⟩ := he.args
    dsimp only [MachineData.noMem] at hroom
    have := hroom hge
    lia
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hrd := (stack_top hstk (n := 24) h24).1
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, ← hsp] at hrd
  simp only [MemO, P3]
  rw [ht]
  xnormt
  xrun hk
  xend
  refine out_ret hF ls o hmod hrax hok ?_ hdf ⟨hbx, rfl, rfl, rfl, h14, h15⟩ hkept h24 hdd ?_
  · show s.regs.rsp.toBitVec + 32#64 = _
    rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · simp only [MemO, P3]
    rw [ht]
    xnormt
    exact hm

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
