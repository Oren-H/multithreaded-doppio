import ConLecheX86.Prove.F9.PinsC.SubstAllPutMissLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllPutMissLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllCode
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllDefs
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA

open ConLecheX86.Prove.F9.PinsC.SCA.PM
open_if_ns ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.SCA.PM

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem r_put {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) (x' : QX T) (e' : Nat) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) (.put x' e') := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hcomp⟩, hrax, he'32, hms, hq', hacc', hgen, hmo,
    hmod⟩ := hpre
  obtain ⟨hal, ⟨⟨h14x, h15x, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent0
  obtain ⟨e0, e8, e16, e24, e32, e36, e40, e48, e56⟩ := fr_addr hsp
  have hms0 := hms
  obtain ⟨hS', hB', hstep, hV, henv, he, hhs, hf, hlim', hwb', hlo', hacc⟩ := hms0
  have hsl : x.x.lo.toNat + 331776 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  have e56' : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e56'] at hfR hfW
  have h14s : s.regs.r14.toBitVec = x.x.S := by rw [h14]; exact h14x
  rw [← h14s] at hsa
  have hS4 := hsa.state
  simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
  rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, hS', ← h14s]
  xrun hk
  have hi := ConLecheX86.Prove.Walk.slotOf_lt s.regs.r12.toBitVec
  have hi' : slotOf s.regs.r12.toBitVec < 65536 := hi
  have hwlen := hq'.wlen
  have hj : 2 * kslot kSall (slotOf s.regs.r12.toBitVec) + 1 < x'.ws.length := by
    rw [hwlen, kslot15]; show _ < 2097152; lia
  have hA := slot_addr15 x'.wb s.regs.r12.toBitVec
  have hwa' : WrOK x'.wb (8 * aWords) := by rw [hwb']; exact hwa.1
  have hwA : WrOK (x'.wb + ((11400714819323198485#64 * s.regs.r12.toBitVec) >>> 44 &&& 18446744073709551600#64) +
      15728640#64) 16 := by
    rw [hA]; refine hwa'.sub _ _ ?_; rw [kslot15]; show _ ≤ 8 * 2097152; lia
  generalize hAg : (x'.wb + ((11400714819323198485#64 * s.regs.r12.toBitVec) >>> 44 &&& 18446744073709551600#64) +
      15728640#64) = Ag at hwA hA ⊢
  rw [slot64 x'.wb Ag x'.ws _ hA hj]
  generalize hjd : kslot kSall (slotOf s.regs.r12.toBitVec) = j at hA hj ⊢
  xrun hk
  xend
  have hwf := hq.img.wf
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hwf hent
  have hw32 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) <<< 32 |||
      BitVec.setWidth 64 x'.gen).setWidth 32 = x'.gen := lo_or_shl _ _
  have hwr : ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) <<< 32 |||
      BitVec.setWidth 64 x'.gen) >>> 32).setWidth 32 = BitVec.ofNat 32 e' := by
    rw [hi_or_shl]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rw [hrax]; lia
  generalize hW : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec) <<< 32 |||
      BitVec.setWidth 64 x'.gen) = W at hm hw32 hwr ⊢
  obtain ⟨Nn, hNn⟩ := Option.isSome_iff_exists.mp hnd
  obtain ⟨Rr, hRr⟩ := Option.isSome_iff_exists.mp hrd
  have hF := scaM_find hwf hNn hRr hen hmod
  have hkey : s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.e := by
    apply BitVec.eq_of_toNat_eq; rw [h12, BitVec.toNat_ofNat]; lia
  have hdec : (x'.st.decodeE (s.regs.r12.toBitVec).toNat).isSome := by
    obtain ⟨v, hv, -⟩ := hcomp
    obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp (decodeE_isSome_of_view hwf hv)
    rw [h12, decodeE_ext hstep.1 hE]; rfl
  have hP : ScaP x.a.n x.a.r x'.st s.regs.r12.toBitVec (BitVec.ofNat 32 e') := ⟨hdec, by rw [hkey]; exact hF⟩
  have hmo2 := memo_put64 hmo hwlen (by decide) hi (key := s.regs.r12.toBitVec) (w := W) (by rw [hwr]; exact hP)
  rw [hjd] at hmo2
  have hst2 := stamps_put64 hq'.stamps j hj s.regs.r12.toBitVec W hw32
  have hq2 : QRep ({ x' with ws := wSet2 x'.ws j s.regs.r12.toBitVec W } : QX T) :=
    ⟨hq'.img, hq'.tab, hq'.env, hq'.okv, hq'.pins, hq'.fuel, hq'.slack,
      by show (wSet2 x'.ws j s.regs.r12.toBitVec W).length = _; rw [length_wSet2]; exact hwlen, hq'.wfit, hst2, hq'.lit, hq'.closed, hq'.res⟩
  refine sc_ret ({ x' with ws := wSet2 x'.ws j s.regs.r12.toBitVec W } : QX T) ?_ hdf
    ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept hms hq2 hacc' hgen hmo2 ?_ ?_
  · show s.regs.rsp.toBitVec + 64#64 = t.regs.rsp.toBitVec + 8#64
    rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat, x'.st)
    rw [zext32_toNat hrax he'32]; exact hmod
  · simp only [QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
    rw [stack_r56 h56, e8, e16, e24, e32, e36, e40, e48, e56, e0, hS', ← h14s,
      ← slot64_set x'.wb Ag x'.ws j hA hj s.regs.r12.toBitVec W]
    xsep hm

end ConLecheX86.F2.Prove.F9.PinsC.SCA
