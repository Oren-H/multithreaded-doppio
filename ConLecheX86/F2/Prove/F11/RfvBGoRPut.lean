import ConLecheX86.F2.Prove.F11.RfvBGoArm
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoArm
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvPolicy

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Replace (Stable)
open ConLecheX86.F2.Prove.F11.Rfv.GoM (split40 stack_top)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

/-- **The ghost state after the put.** -/
theorem GS.OK.put {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} {g : GS V} (hE : EF V dm dd x t)
    (hg : GS.OK x t.regs.r14.toBitVec g) {r : Nat} (hrun : ConLecheX86.F2.Prove.F11.Replace.rfv (fOf x t) (ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf t) x.st = some (r, g.st))
    (hr32 : r < 2 ^ 32) :
    GS.OK x t.regs.r14.toBitVec ⟨g.st, g.img, g.vi, wPut g.ws (slotIx t) (keyOf t) x.gen (BitVec.ofNat 32 r)⟩ := by
  have hP : RfvP x.F g.st (keyOf t) (BitVec.ofNat 32 r) := by
    intro h n hh hn hkey
    obtain ⟨e1, e2⟩ := rfvKey_inj hE.h32 hE.r12 hh hn hkey
    subst e1
    subst e2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr32]
    exact ConLecheX86.F2.Prove.F11.Replace.Stable.self hE.iok.wf2 (hE.fok_at (Ext.refl _)) hrun
  have hj : 2 * slotIx t + 1 < g.ws.length := by rw [hg.len]; exact slotIx_lt t
  exact ⟨hg.img, hg.vok, hg.vacc, hg.grow, hg.ext, (length_wPut _ _ _ _ _).trans hg.len,
    memo_put hg.memo hg.len (by decide) (slotOf_lt (keyOf t)) hP, stamps_put hg.stamps _ hj _ _,
    fun k hk hne => LiveFrom.put_ne (hg.live k hk hne) hne (slotOf_lt (keyOf t)) _ _ _⟩

set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (g : GS V) :
    (cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) (.put r g) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbx, h12, h14, h15, hdf, hkept⟩, hE, hge⟩, hrun, hrax, hr32, hg⟩ := hpre
  have hd64 := hE.dd64
  have hroom := hE.room hge
  have hl48 := hE.lim48
  obtain ⟨hJ16, hJdiv, hJlt⟩ := slotJ_facts t
  have hlen2 : g.ws.length = 2097152 := hg.len
  have hJ : 16 * slotIx t / 8 + 1 < g.ws.length := by rw [hlen2]; simp only [aWords, kWords] at hJlt; lia
  have hj2 := slotIx_lt t
  have hwA2 : WrOK x.wbase 16777216 := hE.wA
  have h532 := hE.w532
  rw [← h14] at h532
  obtain ⟨hrs, hws⟩ := stack_top hE.stk (n := 40) (by lia)
  rw [← hsp] at hrs hws
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  simp only [Mem5, Pushed5, GCells, RCells, StoreCells, HotCells, WalkCells, slotAddr]
  rw [slot_split x.wbase g.ws hJ16 hJ]
  have ho0 : (x.wbase + BitVec.ofNat 64 (16 * slotIx t) - x.wbase).toNat = 16 * slotIx t := by
    have e : x.wbase + BitVec.ofNat 64 (16 * slotIx t) - x.wbase = BitVec.ofNat 64 (16 * slotIx t) := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e, BitVec.toNat_ofNat]; simp only [aWords, kWords] at hj2; lia
  generalize hrc : x.wbase + BitVec.ofNat 64 (16 * slotIx t) = rc at ho0 ⊢
  have hwr16 : WrOK rc 16 := hwA2.within (by simp only [aWords, kWords] at hj2; lia)
  have hrcB : True ∧ x.wbase + BitVec.ofNat 64 (16 * slotIx t) = rc := ⟨trivial, hrc⟩
  clear hrc ho0
  rw [ht, ← h14, ← h15, ← hbx]
  xnormt
  have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
  have hG := GS.OK.put hE hg hrun hr32
  as_aux_lemma =>
    xrun hk
    xend
    rw [hres] at hm
    refine go_ret' ⟨g.st, g.img, g.vi, wPut g.ws (slotIx t) (keyOf t) x.gen (BitVec.ofNat 32 r)⟩
      (by dsimp only; rw [ht]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨hbx, rfl, h12, rfl, h14, h15⟩ hkept (by lia)
      (by dsimp only; rw [hrax]; exact hrun) hG ?_
    simp only [GCells, RCells, StoreCells, HotCells, WalkCells]
    rw [← hJdiv, ← slot_join x.wbase g.ws hJ16 hJ (keyOf t) x.gen (BitVec.ofNat 32 r), hrcB.2,
      split40 _ (by lia) hd64, ht, ← h14, ← h15, ← hbx]
    xnormt
    xsep hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
