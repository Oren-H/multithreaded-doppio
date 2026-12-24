import ConLecheX86.Hand.Memo.DoorBase

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Kept.DoorMeets
open ConLecheX86.F2.Prove.Walk ConLecheX86.F2.Prove.Walk.Range
open ConLecheX86.Prove.Walk (StampsLe aWords)
open ConLecheX86.F2.Prove.Kept.MemoTable ConLecheX86.F2.Prove.Walk.InstMemo
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumK NumOK NumAcc NumCells NumCellsW numW wnWords oWn oldW rangeShC ShutAt Shut0)
open ConLecheX86.F2.Prove.Kept.RangeMF3 (range_lbr range_load range_known lbr_above)

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The look at one value**, `j` places before the end: its header is put into the sum of bits; behind the last one the sum says whether all of them are closed. -/
theorem r_vt {k : Nat} (hk : XInfixAt DoorCode.code_inst_rev_range_m k) {V1 : Tables2} {dm dd : Nat}
    (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) (x : Args V1) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) :
    (cuts V1 dm dd x R ra t).Region ((rangeC V1 dm dd).Outcome dd x R ra t) (.vt j) := by
  xenter hk
  obtain ⟨hS, hF, ⟨h1, hj, hn, hs⟩, hr8, hsum⟩ := hpre
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ := id hS
  obtain ⟨-, -, -, -, h14, h15⟩ := id hsaved
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  rw [← hsi] at htop hracc
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hacc'
  have hws : x.img.us.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  have hjn : j ≤ x.vs.length := by omega
  simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
  rw [← hsp, ← hsi, ← h14, ← h15]
  xstep 1
  refine wpS_mov (OpRdM.of_rm (RdM.mem AddrEq.base_idx_disp (rd_neg (T := s.regs.rsi.toBitVec) (r := s.regs.r8.toBitVec) (by xent) htop hr8 h1 hjn)
    (acc_neg hracc htop hr8 h1 hjn))) WrM.reg32 ?_
  xnorm
  obtain ⟨v, hv⟩ : ∃ v, v = x.vs.getD (x.vs.length - j) 0#32 := ⟨_, rfl⟩
  rw [← hv]
  have hvd : ∃ E, x.st.decodeE v.toNat = some E := by
    have h2 : x.vs.length - j < x.args.size := by rw [x.size_args]; omega
    refine ⟨x.As[x.vs.length - j]'(hargs.1 ▸ h2), ?_⟩
    have h3 : x.vs.length - j < x.vs.length := by omega
    have h4 : x.args[x.vs.length - j]'h2 = v.toNat := by
      rw [hv]
      simp only [Args.args, List.getElem_toArray, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, Option.getD_some]
    rw [← h4]; exact hargs.2 _ h2 _
  obtain ⟨Ev, hEv⟩ := hvd
  have hvw : v.toNat < x.img.us.length := by
    have := (MkApp.kid_facts2 hok (by rw [hEv]; rfl)).2.1; omega
  have hvw' : (BitVec.setWidth 64 v).toNat < x.img.us.length := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact hvw
  have hvn : (BitVec.setWidth 64 v).toNat = v.toNat := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨O, hO⟩ : ∃ O : BitVec 32, O = BitVec.setWidth 32 s.regs.r10.toBitVec ||| x.img.us.getD (BitVec.setWidth 64 v).toNat 0#32 := ⟨_, rfl⟩
  have hsum' : ∀ i, j ≤ i → i ≤ named x t → (x.img.us.getD (x.vs.getD (x.vs.length - i) 0#32).toNat 0#32).toNat ≤ O.toNat := by
    intro i h2 h3
    rw [hO, BitVec.toNat_or]
    rcases Nat.lt_or_eq_of_le h2 with h4 | h4
    · exact Nat.le_trans (hsum i h4 h3) Nat.left_le_or
    · subst h4
      rw [← hv, hvn]; exact Nat.right_le_or
  xrun hk
  ·
    rename_i hne
    rw [← hO]
    have hj1 : j ≠ 1 := fun h => by
      have h2 : s.regs.r8.toBitVec + 1#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hr8, h]; rfl
      rw [h2] at hne; exact absurd hne (by decide)
    xcut (.vt (j - 1))
    · refine ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, ⟨by omega, by omega, hn, hs⟩, ?_, fun i h2 h3 => ?_⟩
      · show (s.regs.r8.toBitVec + 1#64).toNat = _
        have : j < 2 ^ 64 := by have := s.regs.r8.toBitVec.isLt; have := htop; have := s.regs.rsi.toBitVec.isLt; omega
        rw [BitVec.toNat_add, hr8]; simp only [BitVec.toNat_ofNat]; omega
      · exact hsum' i (by omega) h3
    · rw [hsp, hsi, h14, h15] at hm
      simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 1 + (j - 1) < 1 + j
      omega
  ·
    rename_i hz hle
    rw [← hO] at hle ⊢
    have hj1 : j = 1 := by
      have h2 := congrArg BitVec.toNat hz
      have : j < 2 ^ 64 := by have := htop; have := s.regs.rsi.toBitVec.isLt; omega
      rw [BitVec.toNat_add, hr8] at h2
      simp only [BitVec.toNat_ofNat] at h2
      omega
    have hO1 : O.toNat ≤ 65535 := by
      have h2 := hle
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h2
      exact h2
    refine exit_door hc ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ hF (shutAt_of_look hok hargs hs hn fun i h2 h3 => Nat.le_trans (hsum' i (by omega) h3) hO1) fun m hm => ?_
    rw [hsp, hsi, h14, h15] at hm
    simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
    exact hm
  ·
    rw [← hO]
    xcut .opn
    · have h2 : 1 ≤ x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat := Nat.le_trans h1 hj
      exact ⟨⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩, hF, not_cut (.inr (by omega))⟩
    · rw [hsp, hsi, h14, h15] at hm
      simp only [DoorMem, Cells, StoreCells2, HotCellsApp2, HotCells]
      xsep hm
    · show 0 < 1 + j
      omega

end ConLecheX86.F2.Prove.Kept.DoorMeets
