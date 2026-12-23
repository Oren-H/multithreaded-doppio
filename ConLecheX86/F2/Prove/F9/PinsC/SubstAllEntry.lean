import ConLecheX86.Prove.F9.PinsC.SubstAllEntry
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLemmas
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.HideBV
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

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

variable [XHost]

omit [XHost] in
/-- A 32-bit unit `ofNat 32 u` zero-extended to 64 bits. -/
private theorem sw64_ofNat32 {u : Nat} (hu : u < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 u) = BitVec.ofNat 64 u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hsaved, hdf, hkept, hal, hargs, hacc⟩ := hpre
  subst hst
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩ := hargs
  obtain ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩ := hacc
  have hlo' : x.x.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := hlo
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [pre_eq]
  simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
    MachineData.noMem]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  obtain ⟨ent, hent⟩ := hen
  have hwf := hq.img.wf
  have hwf2 := hq.img.wf2
  have hspan := hwf2.span _ _ hent
  have hlen := hq.img.arena.len
  have htop := hwf2.top_le
  have hcap := hwf2.cap_le
  have hwp := Node.units_pos ent.node
  have hsp2 : (x.a.e : Nat) + ent.node.units ≤ x.x.st.top := hspan.2
  have hex : s.regs.rdx.toBitVec.toNat < x.x.img.us.length := by omega
  have he32 : x.a.e < 2 ^ 32 := lt32_of_ent hwf hent
  have hv := node_of_ent hent
  have hst0 : StackAt 0 s.regs.rsp.toBitVec := harea.guard (slack := 0) (by omega)
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by simpa using hst0.1
  xrunH hk
  ·
    xend
    exact sc_give GiveUp.exhausted h14' h15' hdf hkept (any2 hm)
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [hdx, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [hdx, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [hdx, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [hdx, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i hc
    have hg : s.regs.rsp.toBitVec.ult x.x.lim = false := by assumption
    have hlim : x.x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hg; omega
    rw [hdx, tag_rd hq.img.arena hv] at hc
    have htc := tag_eq' hc (by decide)
    xcut .comp
    · exact ⟨rfl, hsaved, hdf, hkept, rfl, rfl, rfl, ⟨hal, hargs0, hacc0, hlim⟩,
        isComp_of_tag hv (by omega)⟩
    · rw [pre_eq]
      simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        MachineData.noMem]
      rw [emp_sepConj, ← h14, ← h15]
      xsep hm
  ·
    rename_i _ h4 h5 h6 h7 h8 h11
    rw [hdx, tag_rd hq.img.arena hv] at h4 h5 h6 h7 h8 h11
    xend
    refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
    · rw [scaM_leaf hv (tag_ne' h4) (tag_ne' h5) (tag_ne' h6) (tag_ne' h7) (tag_ne' h8) (tag_ne' h11)]
      show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
      rw [zext32_toNat hdx he32]
    · simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
      rw [← h14, ← h15]
      exact hm
  ·
    rename_i _ h4
    rw [hdx, tag_rd hq.img.arena hv] at h4
    have ht4 := tag_eq' h4 (by decide)
    obtain ⟨c, us, hnode⟩ : ∃ c us : Nat, ent.node = .e (.const c us) := by
      revert ht4; rcases ent.node with ((_|_|_|_|_|_|_|_|_|_|_)|(_|_|_|_|_)|_|(_|_|_)|_) <;> simp [tagOf]
    rw [hnode] at hv hsp2
    obtain ⟨hc, hus, l, hl⟩ := const_facts hwf hv
    have hf2 : u64At x.x.img.us (x.a.e + 2) = pack c us := by
      obtain ⟨ent', hent', he'⟩ := node?_eq_some hv
      have := (hq.img.arena.node _ ent' hent').2
      rw [he'] at this; exact this
    have hw8 : Node.units (.e (.const c us)) = 8 := rfl
    have hex3 : s.regs.rdx.toBitVec.toNat + 3 < x.x.img.us.length := by omega
    have hc32 : c < 2 ^ 32 := by omega
    have hu32 : us < 2 ^ 32 := by omega
    obtain ⟨hu2, hu3⟩ := u64At_pack hf2 hc32 hu32
    have hc2 : x.x.img.us.getD (x.a.e + 2) 0#32 = BitVec.ofNat 32 c := hu2
    have hu3' : x.x.img.us.getD (x.a.e + 3) 0#32 = BitVec.ofNat 32 us := hu3
    xrunH hk
    ·
      obtain ⟨entu, hentu, heu⟩ := node?_eq_some hl
      have hspu := hwf2.span _ _ hentu
      rw [heu] at hspu
      have hspu2 : us + Node.units (.ls l) ≤ x.x.st.top := hspu.2
      have hwl0 : 2 ≤ Node.words (.ls l) := by simp [Node.words]
      have hwl : Node.units (.ls l) = 2 * Node.words (.ls l) := rfl
      have hul : (BitVec.ofNat 64 us).toNat < x.x.img.us.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have hul3 : (BitVec.ofNat 64 us).toNat + 3 < x.x.img.us.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hdx, hu3', sw64_ofNat32 hu32]
      rename_i hcn
      rw [hdx, hc2, sw32_of hdi hn32] at hcn
      have hcn' := ofNat32_eq hn32 hc32 hcn
      obtain ⟨hcnt, hl32⟩ := ls_count hwf hq.img.arena hl
      have hu64 := ofNat64_toNat hu32
      xrunH hk
      ·
        rename_i _ hz
        rw [hu64, hcnt] at hz
        have hl0 : l.length = 0 := by
          have := congrArg BitVec.toNat hz
          simp only [BitVec.toNat_ofNat] at this; omega
        xend
        refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
        · rw [scaM_const' hv, isNil_of hl, List.length_eq_zero_iff.1 hl0]
          simp only [hcn', beq_self_eq_true, List.isEmpty_nil, Bool.and_self, if_true]
          show some (x.a.r, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rsi.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hsi hr32]
        · simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← h14, ← h15]
          exact hm
      ·
        rename_i h21
        rw [hu64, tag_rd hq.img.arena hl] at h21
        exact absurd h21 (by simp [tagOf])
      ·
        rename_i _ hz
        rw [hu64, hcnt] at hz
        have hl0 : l.length ≠ 0 := by
          intro h0; rw [h0] at hz; simp at hz
        xend
        refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
        · rw [scaM_const' hv, isNil_of hl]
          have : l.isEmpty = false := by
            cases l with
            | nil => exact absurd rfl hl0
            | cons _ _ => rfl
          simp only [this, Bool.and_false]
          show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
          rw [zext32_toNat hdx he32]
        · simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
          rw [← h14, ← h15]
          exact hm
    ·
      rename_i hne
      rw [hdx, hc2, sw32_of hdi hn32] at hne
      have hcn := ofNat32_ne hne
      xend
      refine sc_ret x.x rfl hdf hsaved hkept (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
      · rw [scaM_const' hv]
        have : (c == x.a.n) = false := by simpa using Ne.symm hcn
        simp only [this, Bool.false_and]
        show some (x.a.e, x.x.st) = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat, x.x.st)
        rw [zext32_toNat hdx he32]
      · simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
        rw [← h14, ← h15]
        exact hm

theorem r_comp {k : Nat} (hk : XInfixAt code k) (T : Tables2) {dm : Nat} (hH : Hyps T dm) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .comp := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hrdi, hrsi, hrdx, hent0, hcomp⟩ := hpre
  have hent1 := hent0
  obtain ⟨hal, ⟨⟨h14, h15, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent0
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  rw [← hrdi] at hdi
  rw [← hrsi] at hsi
  rw [← hrdx] at hdx
  rw [← h14'] at h14
  rw [← h15'] at h15
  rw [← hsp] at harea hlim hal
  have hsl : x.x.lo.toNat + 1048576 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  rw [pre_eq]
  simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
    MachineData.noMem, WalkArea]
  rw [← hsp, stack56 h56, ← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hS4 := hsa.state
  have hwlen := hq.wlen
  have hwfit := hq.wfit
  xrunH hk
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hq.img.wf hent
  have hKe : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = x.a.e := zext32_toNat hdx he32
  have hi := ConLecheX86.Prove.Walk.slotOf_lt (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
  have hi' : slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) < 65536 := hi
  have hj : 2 * kslot kSall (slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) + 1 < x.x.ws.length := by
    rw [hwlen, kslot15]; show _ < 2097152; omega
  have hA := slot_addr15 x.x.wb (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))
  have hrA : WrOK (x.x.wb + ((11400714819323198485#64 * BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 15728640#64) 16 := by
    rw [hA]; refine hwa.sub _ _ ?_; rw [kslot15]; show _ ≤ 8 * 2097152; omega
  have hrA' := RdOK.of_wr hrA
  generalize hAg : (x.x.wb + ((11400714819323198485#64 * BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)) >>> 44 &&&
      18446744073709551600#64) + 15728640#64) = Ag at hrA hrA' hA ⊢
  rw [slot_cells x.x.wb Ag x.x.ws _ hA hj]
  generalize hjd : kslot kSall (slotOf (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec))) = j at hA hj ⊢
  xrunH hk
  ·
    xcut .miss
    · refine ⟨by show s.regs.rsp.toBitVec - 56#64 = _; rw [hsp], lit_r14 h14', lit_r15 h15', hdf, hkept,
        zext32_toNat hdi hn32,
        zext32_toNat hsi hr32, hKe, hent1, hcomp⟩
    · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell,
        ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [← hsp, ← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
        slot_cells x.x.wb Ag x.x.ws j hA hj]
      xsep hm
  ·
    xcut .miss
    · refine ⟨by show s.regs.rsp.toBitVec - 56#64 = _; rw [hsp], lit_r14 h14', lit_r15 h15', hdf, hkept,
        zext32_toNat hdi hn32,
        zext32_toNat hsi hr32, hKe, hent1, hcomp⟩
    · simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell,
        ConLecheX86.Prove.F9.PinsB.LimitCell, WalkArea]
      rw [← hsp, ← h14, ← h15, ← hsaved.1, ← hsaved.2.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1,
        slot_cells x.x.wb Ag x.x.ws j hA hj]
      xsep hm
  ·
    rename_i hkey0 hgen0
    have hkey : wKey x.x.ws j = BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec) := hkey0
    have hgen : wGen x.x.ws j = x.x.gen := hgen0
    rw [← hjd] at hkey hgen
    have hslot := ConLecheX86.Prove.Walk.memo_hit hmemo hi hkey hgen
    rw [hjd] at hslot
    xend
    refine sc_ret x.x (lit_rsp (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp])) hdf
      (lit_saved hsaved.1 hsaved.2.1 hsaved.2.2.1 hsaved.2.2.2.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2) hkept
      (MakeStep.refl _) hq hta rfl hmemo ?_ ?_
    · show scaM x.a.n x.a.r x.x.st x.a.e = some ((BitVec.setWidth 64 (wRes x.x.ws j)).toNat, x.x.st)
      rw [toNat_setWidth32]; exact scaM_of_hit hKe hslot
    · simp only [QCells, StoreCells2, ConLecheX86.Prove.F9.PinsC.LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell,
        WalkArea]
      rw [← hsp, stack56 h56, ← h14, ← h15, slot_cells x.x.wb Ag x.x.ws j hA hj]
      have hm2 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
        (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (entails_refl _))))) hm
      xsep hm2

end ConLecheX86.F2.Prove.F9.PinsC.SCA
