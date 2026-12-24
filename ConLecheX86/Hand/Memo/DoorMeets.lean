import ConLecheX86.Hand.Memo.DoorLook
import ConLecheX86.Hand.Memo.RangeGo
import ConLecheX86.F2.Prove.Walk.PinCall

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

/-- The older walk's ghost values. -/
def gh {V1 V : Tables2} (D : DoorView V1 V) (x : Args V1) (t : MachineData) : GoMArgs V :=
  ⟨⟨x.st, x.img, D.f x.vi, x.As, x.vs, t.regs.rsi.toBitVec, x.vs.length, x.E, x.ws, x.wbase, x.gen, x.lim, true⟩, x.c0, ConLecheX86.F2.Prove.Walk.Rest.none⟩

omit [XHost] in
/-- The door's reservation: the two pushed words, a pad word, the rest. -/
theorem grant_open (r : BitVec 64) {dd : Nat} (h : 32 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd = memRegion (r - 8#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 24#64) 8 ∗
      memRegion (r - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) := by
  rw [region_top_split (r := r) (d := dd) (n := 8) (by lia) hd, region_top_split (r := r - 8#64) (d := dd - 8) (n := 8) (by lia) (by lia),
    region_top_split (r := r - 8#64 - 8#64) (d := dd - 8 - 8) (n := 8) (by lia) (by lia)]
  rw [show r - 8#64 - 8#64 = r - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show r - 16#64 - 8#64 = r - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show dd - 8 - 8 - 8 = dd - 24 by lia]

set_option maxHeartbeats 4000000 in
/-- **The older way**: no value, or a depth of 65,535 and more: the closed door; else the look at the stack, a new generation (`inst_rev_n_old`) and `inst_rev_go_m`. -/
theorem r_opn {k : Nat} (hk : XInfixAt DoorCode.code_inst_rev_range_m k) {V1 V : Tables2} (D : DoorView V1 V) {dm dd : Nat}
    (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) (hold : Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m")) (x : Args V1) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts V1 dm dd x R ra t).Region ((rangeC V1 dm dd).Outcome dd x R ra t) .opn := by
  xenter hk
  obtain ⟨hS, hF, hcut⟩ := hpre
  obtain ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ := id hS
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  obtain ⟨hdft, ⟨hok, hvok, hargs, hrdx, htop, hrdi, hdec, hlen, hwb, hsl, hlim48, hdd32, hrsp32, hlimr⟩,
    ⟨hacc, hvacc, hwacc, hracc⟩, hstk, hrS, hal, hdd⟩ := id hF
  have hacc' := hacc
  rw [← h14, ← h15] at hacc'
  have hS4 : WrOK s.regs.r14.toBitVec 4096 := hacc'.1
  have hle : x.st.lbr t.regs.rdi.toBitVec.toNat ≤ satLbr := (lbr_spec hok.wf hdec).1
  have hsw : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.2
  have hsr : RdOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) (dd + 8) := by rw [hsp]; exact hstk.1
  simp only [DoorMem, Cells]
  rw [D.cells1]
  simp only [NumCells]
  rw [← hsp, ← hsi, ← h14, ← h15]
  rw [grant_open _ hdd32 hdd]
  xrun hk
  ·
    have h0 : x.vs.length = 0 := by rw [← hrdx, ← hdx]; exact congrArg BitVec.toNat (by assumption : s.regs.rdx.toBitVec = 0#64)
    refine exit_door hc ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ hF (shutAt_none (by rw [h0]; exact Nat.min_zero _) fun h => absurd h0 h) fun m hm => ?_
    simp only [DoorMem, Cells]
    rw [D.cells1, ← hsp, ← hsi, ← h14, ← h15, grant_open _ hdd32 hdd]
    simp only [NumCells]
    exact hm
  ·
    have h1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = false)
    simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reduceMod, Nat.not_lt] at h1
    rw [hcx] at h1
    refine exit_door hc ⟨hsp, hdi, hsi, hdx, hcx, hsaved, hdf, hkept⟩ hF (shutAt_none ?_ fun _ h => absurd h (by unfold satLbr; lia)) fun m hm => ?_
    · unfold satLbr at hle
      rw [show x.st.lbr t.regs.rdi.toBitVec.toNat - t.regs.rcx.toBitVec.toNat = 0 by lia]; exact Nat.zero_min _
    · simp only [DoorMem, Cells]
      rw [D.cells1, ← hsp, ← hsi, ← h14, ← h15, grant_open _ hdd32 hdd]
      simp only [NumCells]
      exact hm
  ·
    xend
    exact rng_exh h14 h15 hdf hkept (any_absorb (any_absorb (any_frame hm)))
  ·
    have hcx1 := ult_eq (by assumption : s.regs.rcx.toBitVec.ult 65535#64 = true)
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.reduceMod] at hcx1
    have hdt : t.regs.rcx.toBitVec.toNat < satLbr := by rw [hcx] at hcx1; exact hcx1
    have hk0 : x.vs.length ≠ 0 := fun h => by
      have h2 : (s.regs.rdx.toBitVec == 0#64) = false := by assumption
      have h3 : s.regs.rdx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by rw [hdx, hrdx, h]; rfl)
      rw [h3] at h2; exact absurd h2 (by decide)
    have hlook : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
      have h2 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h2
      rw [← hsp]; exact h2
    have hroom : 720 + dm ≤ dd := by have := hlimr (by lia); lia
    have hrsp720 : 720 + dm ≤ t.regs.rsp.toBitVec.toNat := by lia
    have hr' : (s.regs.rsp.toBitVec - 24#64 - 8).toNat = t.regs.rsp.toBitVec.toNat - 32 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have hvacc' : V.acc s.regs.r14.toBitVec (D.f x.vi) := by rw [h14]; exact D.acc1 hvacc
    refine Door.door_call (V := V) (dm := dm) (dd' := dd - 32) (g := gh D x t) (nst := (D.num x.vi).1) (D := dd - 24)
      (F := ((s.regs.rsp.toBitVec - 16#64) ↦₆₄ s.regs.r13.toBitVec) ∗ ((s.regs.rsp.toBitVec - 8#64) ↦₆₄ s.regs.rbp.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 24#64) 8 ∗ D.T s.regs.r14.toBitVec x.vi ∗ R)
      hold (hgm _) (by xtgt) (fun _ => by xtgt) (by lia) (by lia) (by lia) ?_ ?_ hdf hlen hwb hsl (D.num x.vi).2.num ?_ ?_ ?_ hacc' hvacc' hwacc hracc ?_ ?_ ?_
    · have hdxn : s.regs.rdx.toBitVec = BitVec.ofNat 64 x.vs.length := rdx_eq (by rw [hdx]; exact hrdx)
      simp only [gh, WalkCellsM, WalkCells, StateCells, NumCellsW]
      rw [← hdxn, ← hsi]
      xent
    · show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · show s.regs.rdx.toBitVec.toNat = x.vs.length
      rw [hdx]; exact hrdx
    · show s.regs.rcx.toBitVec.toNat < 2 ^ 16
      lia
    · intro r gen ws e1 e2 e3 h13' hl hsl' hm'
      refine ⟨hok, D.ok1 hvok, hargs, Nat.le_refl _, fun _ => ⟨Nat.pos_of_ne_zero hk0, Or.inr rfl⟩, fun _ => by rw [e2], htop, by rw [e1]; show s.regs.rdi.toBitVec.toNat < _; rw [hdi]; exact hrdi,
        by rw [e1]; show x.st.decodeE s.regs.rdi.toBitVec.toNat = _; rw [hdi]; exact hdec, by rw [e2]; show s.regs.rcx.toBitVec.toNat < _; rw [hcx]; exact hdt,
        by rw [e1, e2]; show lbrCut x.st s.regs.rdi.toBitVec.toNat s.regs.rcx.toBitVec.toNat = false; rw [hdi, hcx]; exact hcut, hl, hwb, fun _ => rfl, fun _ => hm', hsl', by show 48 + dm ≤ x.lim.toNat; lia, ?_, fun _ => h13',
        RestOK.none _ _ _ _⟩
      intro hl2
      rw [e3] at hl2 ⊢
      replace hl2 : x.lim.toNat ≤ (s.regs.rsp.toBitVec - 24#64 - 8).toNat := hl2
      show (s.regs.rsp.toBitVec - 24#64 - 8).toNat + 48 + dm ≤ dd - 32 + x.lim.toNat
      rw [hr'] at hl2 ⊢
      have := hlimr (by lia)
      lia
    · show StackAt (dd - 24 - 8) (s.regs.rsp.toBitVec - 24#64 - 8)
      rw [show dd - 24 - 8 = dd - 32 by lia, hsp]
      exact stk_call32 hstk (by lia) hdd (Nat.le_refl _)
    · intro a' s' ha h14' h15' hdf' hm'
      subst ha
      exact Runs.done (Or.inl (rng_exh (h14'.trans h14) (h15'.trans h15) hdf' Kept.intro (any_absorb (any_absorb (any_absorb (any_absorb (any_absorb hm')))))))
    · intro s' r13 st' img' vi' gen' ws' c' hrun hok' hvok' hva' hgr hwl' hsl'
      have hrun' : instRevGoF2 memoNever x.args x.vs.length x.vs.length t.regs.rdi.toBitVec.toNat t.regs.rcx.toBitVec.toNat { st := x.st } =
          some (s'.regs.rax.toBitVec.toNat, { st := st' }) := by rw [← hdi, ← hcx]; exact hrun
      have hq := range_go x.size_args hk0 hcut hdt hrun'
      have hx := ConLecheX86.F2.Prove.Walk.InstMemo.range_ext hok.wf hdec hargs hq
      have hva2 : V.acc t.regs.r14.toBitVec vi' := by rw [← h14]; exact hva'
      have hnum := (D.num x.vi).2
      simp only [gh, WalkCellsM, WalkCells, StateCells, NumCells]
      have hrR : RdOK s.regs.rsp.toBitVec 8 := by rw [hsp]; exact hrS
      have hrP : RdOK (s.regs.rsp.toBitVec - 8#64) 8 := by rw [hsp]; exact hstk.rd hdd (j := 8) (by lia) (by lia)
      have hrQ : RdOK (s.regs.rsp.toBitVec - 16#64) 8 := by rw [hsp]; exact hstk.rd hdd (j := 16) (by lia) (by lia)
      xrun hk
      xend
      refine rng_ret st' img' (D.g x.vi vi' ⟨{ (D.num x.vi).1 with old := (D.num x.vi).1.num }, ⟨hnum.num, Nat.le_refl _, hnum.len, hnum.fresh, hnum.wk⟩⟩) t.regs.rsi.toBitVec
        (BitVec.ofNat 64 x.vs.length) gen' ws' c' hdd ?_ rfl ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨hq, hok', D.ok2 _ hvok hok.wf hx hvok', D.acc2 _ hvacc hva2, hgr, hwl', hsl'⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = _
        rw [hsp]
      · rw [D.cells2, ← hsp, grant_open _ hdd32 hdd, ← h14, ← h15]
        simp only [Cells, NumCells]
        xsep hm

/-- **`inst_rev_range_m` meets the contract of the range doors**, at the whole view: from the closed door's, `inst_rev_n_old`'s and the older walk's. -/
theorem rangeDoor_meets {k : Nat} (hk : XInfixAt DoorCode.code_inst_rev_range_m k) {V1 V : Tables2} (D : DoorView V1 V) {dm dd : Nat}
    (hc : (rangeShC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) (hold : Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m")) :
    (rangeC V1 dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_m") := by
  rcases Nat.lt_or_ge dd (2 ^ 64) with hdd | hdd
  · intro x R ra t hcall hargs hacc hstk
    have hmem := sysv_call_heap (by lia) hcall
    have hrS : RdOK t.regs.rsp.toBitVec 8 := StackOK.ret hstk hdd
    obtain ⟨hal, hdf, _⟩ := hcall
    exact (cuts V1 dm dd x R ra t).runs_label (fun c => match c with
      | .entry => r_entry hk hc x R ra t
      | .vt j => r_vt hk hc x R ra t j
      | .opn => r_opn hk D hc hold hgm x R ra t) .entry rfl ⟨rfl, hdf, hargs, hacc, hstk, hrS, hal, hdd⟩ hmem
  · exact Contract.Meets.of_large hdd _

/-- The same at `imT V G`. -/
theorem rangeDoor_meets_code {k : Nat} (hk : XInfixAt DoorCode.code_inst_rev_range_m k) {V : Tables2} {G : TblImg} {dm : Nat}
    (hc : ∀ dd, (rangeShC (imT V G) dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_c")) (hold : Pin.MeetsPin oldW 16 (Kraken.Labels.label! "inst_rev_n_old"))
    (hgm : ∀ dd', (goMC V dm true dd').Meets dd' (Kraken.Labels.label! "inst_rev_go_m")) (dd : Nat) :
    (rangeC (imT V G) dm dd).Meets dd (Kraken.Labels.label! "inst_rev_range_m") := rangeDoor_meets hk (doorView V G) (hc dd) hold hgm

end ConLecheX86.F2.Prove.Kept.DoorMeets
