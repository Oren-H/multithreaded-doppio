import ConLecheX86.Hand.Flush.ZeroSidePW
import ConLecheX86.F2.Prove.Kept.ZeroRules

open Kraken.X64

open Kraken.X64.Parser
open Std Std.ExtHashMap
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop
open ConLecheX86.Prove.Cap16.ZeroSide
open ConLecheX86.Hand.Flush.ZeroSidePW ConLecheX86.Hand.Flush.ZeroSidePW.Side
open ConLecheX86.F2.Prove.Kept.SecondX

namespace ConLecheX86.Hand.Flush.ZeroSideX2

variable [XHost]

structure ZsArgsX2 extends ZsArgsPW where
  x2b : BitVec 64
  spWs : List (BitVec 64)

abbrev ZsCellsX2 (x : ZsArgsX2) (S : BitVec 64) : SepProp := (X2Any S x.x2b ∗ ((S + 56098816#64) ↦₆₄* x.spWs)) ∗ ZsCellsPW x.toZsArgsPW S

abbrev X2Clear (x : ZsArgsX2) (S : BitVec 64) : SepProp := X2Held S x.x2b ∅ ∗ ((S + 56098816#64) ↦₆₄* List.replicate spareLen 0#64)

def ZsArgsOKX2 (x : ZsArgsX2) (S : BitVec 64) : Prop := ZsArgsOKPW x.toZsArgsPW S ∧ x.spWs.length = spareLen ∧ (S + 56098816#64).toNat + 524288 ≤ 2 ^ 64

def ZsArgsAccX2 (x : ZsArgsX2) (S : BitVec 64) : Prop := ZsArgsAccPW x.toZsArgsPW S ∧ WrOK S 4096 ∧ WrOK (S + 56098816#64) 524288 ∧ WrOK x.x2b ConLecheX86.Hand.Prove.F0.X2Layout.C_X2_BYTES

def zsReserveX2 : Nat := 48

def zsCX2 : Contract ZsArgsX2 where
  pre x t := ZsCellsX2 x t.regs.r14.toBitVec
  args x t := ZsArgsOKX2 x t.regs.r14.toBitVec
  acc x t := ZsArgsAccX2 x t.regs.r14.toBitVec
  post x t s := X2Clear x t.regs.r14.toBitVec ∗ zsCPW.post x.toZsArgsPW t s
  res x t s := zsCPW.res x.toZsArgsPW t s

abbrev Beside (x : ZsArgsX2) (R : SepProp) (t : MachineData) : SepProp := XOut t.regs.r14.toBitVec t.regs.rsp.toBitVec x.x2b ∗ R

theorem outcome_of {x : ZsArgsX2} {R : SepProp} {ra : Int64} {t : MachineData} {st : MachineState} (h : zsCPW.Outcome zsReserve x.toZsArgsPW (Beside x R t) ra t st) :
    zsCX2.Outcome zsReserveX2 x R ra t st := by
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsaved, hm⟩, hkept, hres⟩ | ⟨h, -⟩
  · refine Or.inl ⟨hpc, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 h2 => ?_) hm
    rw [reserve_split_low (d := zsReserve) (d' := zsReserveX2) (by decide) (by decide), sep_assoc]
    have h2' : (Kraken.X64.Stack.Reserve zsReserve t.regs.rsp.toBitVec ⋆ (Kraken.Stack.Owned (zsReserveX2 - zsReserve) (t.regs.rsp.toBitVec - BitVec.ofNat 64 zsReserveX2) ⋆
        Satisfies (zsCX2.post x t.noMem st.data.noMem ∗ R))) m2 := by
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m3 h3 => ?_) h2
      refine sat_split_region (by decide) (SepProp.Satisfies.mono (Entails.of_eq ?_) h3)
      show zsCPW.post x.toZsArgsPW t.noMem st.data.noMem ∗ ((memRegion (t.regs.rsp.toBitVec - 48#64) 32 ∗ (((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* List.replicate spareLen 0#64) ∗
          X2Held t.regs.r14.toBitVec x.x2b ∅)) ∗ R) =
        memRegion (t.regs.rsp.toBitVec - 48#64) 32 ∗ (((X2Held t.regs.r14.toBitVec x.x2b ∅ ∗ ((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* List.replicate spareLen 0#64)) ∗
          zsCPW.post x.toZsArgsPW t.noMem st.data.noMem) ∗ R)
      generalize zsCPW.post x.toZsArgsPW t.noMem st.data.noMem = P, memRegion (t.regs.rsp.toBitVec - 48#64) 32 = M, X2Held t.regs.r14.toBitVec x.x2b ∅ = X,
        ((t.regs.r14.toBitVec + 56098816#64) ↦₆₄* List.replicate spareLen 0#64) = Y
      ac_rfl
    rw [sep_comm_l] at h2'
    exact h2'
  · exact h.elim

theorem zsX2_meets_code {k : Nat} (hk : XInfixAt codePW k) (hz : zwC.Meets 0 (Kraken.Labels.label! "cap_zero_seen"))
    (hw : ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap")) (hc : zrC.Meets 32 (Kraken.Labels.label! "cap_zero_rules")) :
    zsCX2.Meets zsReserveX2 (Kraken.Labels.label! "cap_zero_side") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by simp only [zsReserveX2]; lia) hcall
  obtain ⟨hal, hdf, -⟩ := hcall
  obtain ⟨hargP, hspl, hspw⟩ := hargs
  obtain ⟨haccP, hwS, hwSp, hw2⟩ := hacc
  have hstk16 : StackAt zsReserve t.regs.rsp.toBitVec := ⟨hstk.1.within (by simp only [zsReserve, zsReserveX2, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
    hstk.2.within (by simp only [zsReserve, zsReserveX2, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
  refine runs_trans ((cutsPW x.toZsArgsPW (XIn t.regs.r14.toBitVec t.regs.rsp.toBitVec x.x2b x.spWs ∗ R) (Beside x R t) ra t).runs_label
    (fun | .entry => r_entryPW hk hz hc x.toZsArgsPW x.x2b x.spWs R ra t hspl hspw hwSp hwS hw2 hstk
         | .pins => r_pinsPW hk x.toZsArgsPW _ _ ra t
         | .wrap => r_wrapPW hk hw x.toZsArgsPW _ _ ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hargP, haccP, hal, hstk16⟩ ?_) fun st hst => Runs.done (outcome_of hst)
  refine SepProp.Satisfies.mono (Entails.of_eq ?_) hmem
  show _ ∗ (memRegion (t.regs.rsp.toBitVec - 48#64) 48 ∗ (((X2Any _ _ ∗ _) ∗ ZsCellsPW x.toZsArgsPW t.regs.r14.toBitVec) ∗ R)) = _
  rw [memRegion_split_top (d := 48) (n := 16) (by lia) (by lia)]
  show _ = _ ∗ (memRegion (t.regs.rsp.toBitVec - 16#64) 16 ∗ (ZsCellsPW x.toZsArgsPW t.regs.r14.toBitVec ∗ _))
  unfold XIn
  ac_rfl

end ConLecheX86.Hand.Flush.ZeroSideX2
