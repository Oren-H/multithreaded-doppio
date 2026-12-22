import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.F2.Prove.F1.PsLinesPi
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.Hand.Prove.F1.PsLinesCarryStep
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesSite
import ConLecheX86.Hand.Prove.F1.PsLinesP2Open

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.Hand.Prove.F1.PsLinesLamSite
open ConLecheX86.Prove ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt Win ieHead lamPre win_app win_app' win_lend win_line
  win_prefix win_cmp win_cmp' win_join win_head win_sub nat_text nlf_bytesU bytesU_take_length rd_at_off rd_sub
  in_bytes nat_in_line lineInv_in wpS_rd ofNat_add3 adr win_ovl_ie win_cmp_ie lamPre_length_ie stk_call drop7 lend_split bytesU_drop wob_eq)
open ConLecheX86.Prove.F1.PsNat (NatRes)
open ConLecheX86.Prove.F1.PfNat (NilRes nilAddr)
open ConLecheX86.F2.Prove.F1.PsLines (LoopRegs LoopMem D rd_cur rdok_cur)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict hiding Pred PredW Pred.none PredW.msb PredW.succ PredW.hit
  PredW.hitPrev PredW.next PredW.miss
open ConLecheX86.Hand.Prove.F1.PsLinesPred627 (Pred Pred.none Pred.init Pred.pos PredW PredW.hit PredW.next PredW.miss
  PredW.carryIn CarryIn CarryIn.miss CarryIn.carry)
open ConLecheX86.Hand.Prove.F1.PsLinesCarry (carryW)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (Pred2 Pred2V P2Cells none_no_hit hit_bytes Pred2V.next Pred2V.reset
  Pred2V.set set_len)
open ConLecheX86.Hand.Prove.F1.PsLinesP2Open (LoopMemV wpS_open_p2 sat_of_V addr_off)
open ConLecheX86.Prove.F1 (take1_of_lt wob8_toNat)

variable {V : Tables2} {W : RestView} [XHost]

/-! ## The index's field and what holds at the join -/

/-- The index's field: from byte 6 of line `j` on. -/
def fld (x : LsArgs V W) (j : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + 6), x.L.drop (off x.ls j + 6)⟩

/-- The index at the join: `n` bytes of the field read as the value `v` (con-leche's reading, or the digits of a hit,
`NumOrHit`), `rdx` after them and `rax = v`; or `pf_nat`'s nil return. -/
def NumJ (A : LineArgs) (s : MachineData) : Prop :=
  (∃ n v, s.regs.rdx.toBitVec = A.p + BitVec.ofNat 64 n ∧ s.regs.rax.toBitVec = BitVec.ofNat 64 v ∧
    v < 10 ^ 19 ∧ n ≤ A.L.length ∧ 0x0A#8 ∉ A.L.take n ∧ NumOrHit A.L n v) ∨
  NilRes A s.regs.rax.toBitVec s.regs.rdx.toBitVec

/-! ## The cut table of the path -/

inductive LCut where
  | head
  | miss
  | pf
  | join

/-- The cut table of the head of the `lam` line `j` (parse state `p`, image `q`): the head `ps_lines__ie`, the
miss `ps_lines__t6m_lam` and the call `ps_lines__t6p_lam` (`rdi` at the index's field at both) and the join
`ps_lines__t6j_lam`. Every cut's memory is the loop's: the path writes only the second prediction's cells. -/
def lcuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts LCut where
  lab
    | .head => "ps_lines__ie"
    | .miss => "ps_lines__t6m_lam"
    | .pf => "ps_lines__t6p_lam"
    | .join => "ps_lines__t6j_lam"
  pre
    | .head => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ (D x j).take 4 = ieHead
    | .miss => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0 ∧
        s.regs.rdi.toBitVec = (fld x j).p
    | .pf => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0 ∧
        s.regs.rdi.toBitVec = (fld x j).p
    | .join => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ Win (bytesU x.L) (off x.ls j) kLam0 ∧
        NumJ (fld x j) s
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .head => fun _ => 4
    | .miss => fun _ => 3
    | .pf => fun _ => 2
    | .join => fun _ => 1

/-! ## Where the path ends: the hypotheses of its regions -/

/-- A run from `ps_lines__gen` (line `j` handed to the general reader) reaches `T`. -/
def GenH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ s : MachineData, LoopRegs room dc x t j p q s →
    Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__gen") s T

/-- A give-up (`r14`, `r15`, DF and `Kept` as at the entry `t`, the caller's frame `R` in memory) is in `T`. -/
def EndH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), ConLecheX86.Prove.Exit.GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

/-- A run from `ps_lines__lbody` with the facts of the loop's cut `lbody` (the line starts with `lamPre sI bi`,
`sI` the index's text, `r10` its value, `rdx` after the head) reaches `T`. -/
def LbodyH (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) (T : MachineState → Prop) : Prop :=
  ∀ (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (s : MachineData), LoopRegs room dc x t j p q s →
    (D x j).take (lamPre sI bi).length = lamPre sI bi → ConLeche.Json.NumberText sI (i : Int) → i < 10 ^ 19 →
    s.regs.r10.toBitVec = BitVec.ofNat 64 i →
    s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (lamPre sI bi).length →
    Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
    Runs (Kraken.Labels.label! "ps_lines__lbody") s T

/-! ## Facts the regions use -/

/-- The first six bytes `{"ie":` of line `j`, from its first four and the compare of the bytes 4 and 5. -/
theorem wK_of {x : LsArgs V W} {j : Nat} (hhead : (D x j).take 4 = ieHead)
    (hc0 : wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + 4) x.L)) = 14882#16)
    (ho : off x.ls j + 14 ≤ x.L.length) : Win (bytesU x.L) (off x.ls j) kLam0 := by
  have w0 : Win (bytesU x.L) (off x.ls j) (kLam0.take 4) := win_head hhead
  have w4 : Win (bytesU x.L) (off x.ls j + 4) (kLam0.drop 4) :=
    win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc0 (by decide)
  exact win_join kLam0 4 (by decide) w0 w4

omit [XHost] in
/-- The cursor of a hit: eight bytes after the field's first. -/
theorem fld_p8 {x : LsArgs V W} {j : Nat} {r : BitVec 64} (hbx : r = x.base + BitVec.ofNat 64 (off x.ls j)) :
    r + 14#64 = (fld x j).p + BitVec.ofNat 64 8 := by
  show r + BitVec.ofNat 64 14 = x.base + BitVec.ofNat 64 (off x.ls j + 6) + BitVec.ofNat 64 8
  rw [hbx, ofNat_add3, ofNat_add3]

omit [XHost] in
/-- The miss's range test: `v - 10^7 < 9·10^7` (unsigned) for a value below `10^19` is `10^7 ≤ v < 10^8`. -/
theorem range8 {v : Nat} (hv : v < 10 ^ 19) (h : (BitVec.ofNat 64 v - 10000000#64).ult 90000000#64 = true) :
    10 ^ 7 ≤ v ∧ v < 10 ^ 8 := by
  have hv' : v < 10000000000000000000 := hv
  simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_ofNat, decide_eq_true_eq] at h
  show 10000000 ≤ v ∧ v < 100000000
  omega

omit [XHost] in
/-- A window at the cursor of line `j` is a prefix of the line's bytes `D x j`. -/
theorem D_of_win {x : LsArgs V W} {j : Nat} {c : List UInt8} (h : Win (bytesU x.L) (off x.ls j) c) :
    (D x j).take c.length = c := by
  unfold Win at h; rw [← bytesU_drop] at h; exact h

/-- What `lbody` needs, from the head `{"ie":` (6 bytes), the index's text (`n1` bytes at 6), the three loads of
`,"lam":{"binderInfo":"` after it, and the window of the binder info with its quote after that. -/
theorem lam_win {x : LsArgs V W} {j n1 : Nat} {bi : BinderInfoRec}
    (wK : Win (bytesU x.L) (off x.ls j) kLam0) (hn1 : n1 ≤ (x.L.drop (off x.ls j + 6)).length)
    (hb : off x.ls j + (6 + n1) + 37 ≤ x.L.length)
    (hA : wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 6 + n1) x.L)) = 8879447468495610412#64)
    (hB : wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 6 + n1 + 6) x.L)) = 7306085894398835514#64)
    (hC : wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 6 + n1 + 14) x.L)) = 2466321607793985906#64)
    (wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText bi ++ [0x22])) :
    (D x j).take (lamPre (bytesU ((x.L.drop (off x.ls j + 6)).take n1)) bi).length =
      lamPre (bytesU ((x.L.drop (off x.ls j + 6)).take n1)) bi := by
  have a : Win (bytesU x.L) (off x.ls j + 6 + n1) (kLam1.take 8) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hA (by decide)
  have b : Win (bytesU x.L) (off x.ls j + 6 + n1 + 6) ((kLam1.drop 6).take 8) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hB (by decide)
  have c : Win (bytesU x.L) (off x.ls j + 6 + n1 + 14) (kLam1.drop 14) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hC (by decide)
  have ab : Win (bytesU x.L) (off x.ls j + 6 + n1) (kLam1.take 14) :=
    win_ovl_ie a b (i := 6) (by decide) (by omega) (by decide)
  have wL1 : Win (bytesU x.L) (off x.ls j + 6 + n1) kLam1 :=
    win_ovl_ie ab c (i := 14) (by decide) (by omega) (by decide)
  have wA := win_lend hn1
  have hlA := bytesU_take_length hn1
  have w1 := win_app' wK wA (by rw [show kLam0.length = 6 from rfl])
  have w2 := win_app' w1 wL1 (by rw [List.length_append, hlA, show kLam0.length = 6 from rfl]; omega)
  have w3 := win_app' w2 wB (by
    rw [List.length_append, List.length_append, hlA, show kLam0.length = 6 from rfl,
      show kLam1.length = 22 from rfl]; omega)
  apply D_of_win
  simpa only [lamPre, List.append_assoc] using w3

omit [XHost] in
/-- The compare after the index sees `,"lam":{`: its first byte, `,`, is no digit and no LF, so the index is a
number con-leche reads at the field (`NumOrHit.resolve`). -/
theorem resolve_comma {L : List (BitVec 8)} {o n v : Nat} (h : NumOrHit (L.drop o) n v) (hl : o + n + 8 ≤ L.length)
    (hA : wordOfBytes .W64 (List.take 8 (List.drop (o + n) L)) = 8879447468495610412#64) :
    ConLeche.Json.parseNumber (line (L.drop o)) = some ((v : Int), (line (L.drop o)).drop n) := by
  have hlt : o + n < L.length := by omega
  have hb : UInt8.ofBitVec (L[o + n]'hlt) = 0x2C := by
    have e : bytesU ((L.drop (o + n)).take 8) = [0x2C, 0x22, 0x6C, 0x61, 0x6D, 0x22, 0x3A, 0x7B] :=
      wob_eq (w := .W64) (by simp only [List.length_take, List.length_drop, Width.bytes]; omega) rfl
        (hA.trans (by decide))
    have hsplit : (L.drop (o + n)).take 8 = L[o + n] :: (L.drop (o + n + 1)).take 7 := by
      rw [List.drop_eq_getElem_cons hlt]; rfl
    rw [hsplit] at e
    simp only [bytesU, List.map_cons, List.cons.injEq] at e
    exact e.1
  have hlen : n < (L.drop o).length := by simp only [List.length_drop]; omega
  have hget : (L.drop o)[n]'hlen = L[o + n]'hlt := by simp only [List.getElem_drop]
  refine NumOrHit.resolve h hlen ?_ ?_
  · rw [hget, hb]; decide
  · rw [hget]; intro e; rw [e] at hb; exact absurd hb (by decide)

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- The head: `":` at byte 4, then the hit (to the join) or the miss. -/
theorem r_head {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) :
    (lcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .head := by
  xenter hk
  obtain ⟨hL, hj, hhead⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have r4 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 4 .W16
    (by decide) (adr hbx 4)
  have k4 := rdok_cur hLA hj hrL 4 2 (by decide) (adr hbx 4)
  have r6 := rd_cur (dc := dc) (R := R) (ra := ra) (t := t) (q := q) (r := s.regs.rsp.toBitVec) hLA hj 6 .W64
    (by decide) (adr hbx 6)
  have k6 := rdok_cur hLA hj hrL 6 8 (by decide) (adr hbx 6)
  have ho14 : off x.ls j + 14 ≤ x.L.length := by
    have := in_bytes hLA hj (Nat.zero_le _) (show 14 ≤ 64 by omega); omega
  xrun hk stops ["ps_lines__gen"]
  ·
    exact exit_end fun m hm =>
      hgen _ (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
  ·
    rename_i hc0 _
    xcut .miss
    · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK_of hhead hc0 ho14,
        adr hbx 6⟩
    · exact hm
  ·
    rename_i hc0 _ _ _
    xcut .miss
    · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK_of hhead hc0 ho14,
        adr hbx 6⟩
    · exact hm
  ·
    rename_i hc0 heq _ hpos h9
    have hW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hpos
    have h9' : BitVec.setWidth 8 s.regs.r13.toBitVec ≠ 57#8 := by
      intro e; rw [e] at h9; exact absurd h9 (by decide)
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := PredW.hit hW (bs := List.take 8 (List.drop (off x.ls j + 6) x.L))
      (by simp only [List.length_take, List.length_drop]; omega) heq
    xcut .join
    · refine ⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (Or.inr (PredW.next hW h9')), hj,
        wK_of hhead hc0 ho14, Or.inl ⟨8, w, ?_, hw12, by omega, ?_, lf_not_mem_take8 hbw,
          Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (Nat.le_of_lt hw1) hw2)⟩⟩
      · exact fld_p8 hbx
      · show 8 ≤ (x.L.drop (off x.ls j + 6)).length
        simp only [List.length_drop]; omega
    · exact hm
  ·
    have hc0 : wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + 4) x.L)) = 14882#16 := by assumption
    have heq : bswap64 (wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + 6) x.L))) =
        s.regs.r13.toBitVec := by assumption
    have hpos : s.regs.r12.toBitVec.msb = false := by assumption
    have ht : (s.regs.r13.toBitVec == 4123389851770370361#64) = false := by assumption
    have hW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hpos
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := PredW.hit hW (bs := List.take 8 (List.drop (off x.ls j + 6) x.L))
      (by simp only [List.length_take, List.length_drop]; omega) heq
    xcut .join
    · refine ⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryHit hP hpos ht), hj,
        wK_of hhead hc0 ho14, Or.inl ⟨8, w, ?_, hw12, by omega, ?_, lf_not_mem_take8 hbw,
          Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (Nat.le_of_lt hw1) hw2)⟩⟩
      · exact fld_p8 hbx
      · show 8 ≤ (x.L.drop (off x.ls j + 6)).length
        simp only [List.length_drop]; omega
    · exact hm
  ·
    have hc0 : wordOfBytes Width.W16 (List.take 2 (List.drop (off x.ls j + 4) x.L)) = 14882#16 := by assumption
    have heq : bswap64 (wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + 6) x.L))) =
        s.regs.r13.toBitVec := by assumption
    have hpos : s.regs.r12.toBitVec.msb = false := by assumption
    have hW : PredW s.regs.r12.toBitVec s.regs.r13.toBitVec := Pred.pos hP hpos
    obtain ⟨w, hw1, hw2, hw12, hbw⟩ := PredW.hit hW (bs := List.take 8 (List.drop (off x.ls j + 6) x.L))
      (by simp only [List.length_take, List.length_drop]; omega) heq
    xcut .join
    · refine ⟨LoopRegs.setP hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl Pred.init, hj,
        wK_of hhead hc0 ho14, Or.inl ⟨8, w, ?_, hw12, by omega, ?_, lf_not_mem_take8 hbw,
          Or.inr (ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN.of8 hbw (Nat.le_of_lt hw1) hw2)⟩⟩
      · exact fld_p8 hbx
      · show 8 ≤ (x.L.drop (off x.ls j + 6)).length
        simp only [List.length_drop]; omega
    · exact hm

set_option maxHeartbeats 4000000 in
theorem r_miss {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} :
    (lcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .miss := by
  xenter hk
  obtain ⟨hL, hj, wK, hdi⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have h6le : 6 ≤ x.ls[j].length := win_prefix hLA hj (P := kLam0) (by decide) wK
  have hoA : off x.ls j + 6 + 64 ≤ x.L.length := in_bytes hLA hj h6le (show 64 ≤ 64 by omega)
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hdi' : s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6) := hdi
  have hrd1 : X86WP.RdOK s.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi'
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6) .W8 (addr := s.regs.rdi.toBitVec)
    (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi' (fun r1 => ?_)
  have hOL : off x.ls j + 6 < x.L.length := by omega
  have hb0 : ∀ {c : BitVec 8}, wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) = c →
      x.L[off x.ls j + 6]'hOL = c := by
    intro c hc
    rw [take1_of_lt hOL] at hc
    exact BitVec.eq_of_toNat_eq (by rw [← wob8_toNat, hc])
  have hP2' := hP2
  rcases hP2' with ⟨rfl, rfl, hfb⟩ | hV
  ·
    have hrd8 : X86WP.RdOK s.regs.rdi.toBitVec 8 := rd_at_off hrL (by omega) hLlt hdi'
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6) .W64
      (addr := s.regs.rdi.toBitVec) (by simp only [LoopMemV]; xent) (by simp only [Width.bytes]; omega) hdi'
      (fun r0 => ?_)
    simp only [LoopMemV]
    xrun hk
    ·
      xcut .pf
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      xcut .pf
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      exfalso
      have h0 : bswap64 (wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + 6) x.L))) = 0#64 := by
        assumption
      have h1 : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) = fb := by
        assumption
      exact none_no_hit (by simp only [List.length_take, List.length_drop]; omega) hfb h0
        (by simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact hb0 h1)
  ·
    have hV' := hV
    obtain ⟨v, n, pre, hn1, hn2, hn8, hv1, hv2, hpre, hval, hofs, hfbv, himg⟩ := hV'
    have hO8 : 8 ≤ off x.ls j + 6 + n := by omega
    have hA : s.regs.rdi.toBitVec + ofs = x.base + BitVec.ofNat 64 (off x.ls j + 6 + n - 8) := by
      rw [hofs, hdi']; exact addr_off hO8 (by omega)
    have hrd8 : X86WP.RdOK (s.regs.rdi.toBitVec + ofs) 8 := rd_at_off hrL (by omega) hLlt hA
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6 + n - 8) .W64
      (addr := s.regs.rdi.toBitVec + ofs) (by simp only [LoopMemV]; xent)
      (by simp only [Width.bytes]; omega) hA (fun r0 => ?_)
    have h10 : 10 ^ n ≤ 10 ^ 9 := Nat.pow_le_pow_right (by omega) hn2
    have hnr : ∀ (_ : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 6 + n - 8) x.L))) = img)
        (_ : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) = fb)
        (s' : MachineData), s'.regs.rdx.toBitVec = s.regs.rdi.toBitVec + ofs + 8#64 →
        s'.regs.rax.toBitVec = BitVec.setWidth 64 val → NumJ (fld x j) s' := by
      intro hw hb s' hdx hax
      have hby : bytesU ((x.L.drop (off x.ls j + 6)).take n) = digitsN n v :=
        hit_bytes hn1 hn2 hn8 hpre hO8 (by omega) (hw.trans himg) ((hb0 hb).trans hfbv)
      have hH : HitN (fld x j).L n v := ⟨hn1, hn2, hby, hv1, hv2⟩
      refine Or.inl ⟨n, v, ?_, ?_, by omega, ?_, HitN.no_lf hH, Or.inr hH⟩
      · rw [hdx, hofs, hdi, BitVec.add_assoc, BitVec.sub_add_cancel]
      · rw [hax, hval]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      · simp only [fld, List.length_drop]; omega
    simp only [LoopMemV]
    xrun hk
    ·
      xcut .pf
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      xcut .pf
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hdi⟩
      · exact sat_of_V hP2 hm
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 6 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) = fb := by
        assumption
      have h9 : BitVec.setWidth 8 img ≠ 57#8 := by
        have h := (by assumption : (BitVec.setWidth 8 img == 57#8) = false)
        intro e; rw [e] at h; exact absurd h (by decide)
      xcut .join
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hnr hw hb _ rfl rfl⟩
      · exact sat_of_V (Or.inr (Pred2V.next hV h9)) (by simp only [LoopMemV]; xsep hm)
    ·
      have hw : bswap64 (wordOfBytes Width.W64
          (List.take 8 (List.drop (off x.ls j + 6 + n - 8) x.L))) = img := by assumption
      have hb : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) = fb := by
        assumption
      xcut .join
      · exact ⟨LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl, hj, wK, hnr hw hb _ rfl rfl⟩
      · exact sat_of_V (Pred2V.reset hV) (by simp only [LoopMemV]; xsep hm)

set_option maxHeartbeats 4000000 in
/-- The call: `pf_nat` reads the index at the field; the next predictions from its value: the first (`r12`, `r13`)
from the eight bytes there, one up, when it has eight digits and its last digit is not `9`, else none; the second
from the bytes that end at the number's last digit, one up, when `100 ≤ v < 10^9` is not of eight digits and its
last digit is not `9`, else the cells as they were. -/
theorem r_pf {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hend : EndH R t T) :
    (lcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .pf := by
  xenter hk
  obtain ⟨hL, hj, wK, hdi⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have h6le : 6 ≤ x.ls[j].length := win_prefix hLA hj (P := kLam0) (by decide) wK
  have hoA : off x.ls j + 6 + 64 ≤ x.L.length := in_bytes hLA hj h6le (show 64 ≤ 64 by omega)
  have ho1 : off x.ls j + 6 ≤ x.L.length := by omega
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  refine wpS_open_p2 (fun img val fb ofs hP2 => ?_)
  xrun hk
  simp only [LoopMemV]
  rw [lend_split x.base x.L ho1, ← h14, ← h15]
  xcallHe hpf with (⟨x.base + BitVec.ofNat 64 (off x.ls j + 6), x.L.drop (off x.ls j + 6)⟩ :
    ConLecheX86.Prove.F1.LineArgs) (frame := F1)
  case hd => omega
  case hmem =>
    simp only [PfNat.pfNatC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hargs => exact ⟨hdi, lineInv_in hLA hj h6le⟩
  case hacc => exact rd_sub hrL ho1 hLlt
  case hstk => exact stk_call hsp hstk hdc
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (hend a' s' ⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1,
      Kept.trans' hkept hends.2.2.2.2⟩ (drop7 hm')))
  case hret =>
    intro s1 hres1
    obtain ⟨hres1, -, hdi1, -, -, -, -⟩ := hres1
    simp only [PfNat.pfNatC]
    have hdi1' : s1.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6) := by
      have e : s1.regs.rdi = s.regs.rdi := hdi1
      rw [e]; exact hdi
    refine X86WP.wpS_conseq (M' := Satisfies (LoopMemV dc x R ra t q s.regs.rsp.toBitVec img val fb ofs))
      (fun m hm => by xnorm_at hm; simp only [LoopMemV]; rw [lend_split x.base x.L ho1, ← h14, ← h15]; xsep hm) ?_
    simp only [LoopMemV]
    refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6) .W64 (addr := s1.regs.rdi.toBitVec)
      (by xent) (by simp only [Width.bytes]; omega) hdi1' (fun r0 => ?_)
    have k0 : X86WP.RdOK s1.regs.rdi.toBitVec 8 := rd_at_off hrL (by omega) hLlt hdi1'
    rcases hres1 with ⟨n1, v1, hdx1, hax1, hv1, hn1, hno1, hp1⟩ | ⟨hdx1, hax1, hnil⟩
    · have hdx1' : s1.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6) + BitVec.ofNat 64 n1 := hdx1
      have hax1' : s1.regs.rax.toBitVec = BitVec.ofNat 64 v1 := hax1
      xrun hk
      ·
        have hult : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
        have hd9 : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 6) x.L)))) == 57#8) = false := by assumption
        have hn9 : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 6) x.L)))) ≠ 57#8 := by
          intro e; rw [e] at hd9; exact absurd hd9 (by decide)
        obtain ⟨h1, h2⟩ := range8 hv1 (by rw [← hax1']; exact hult)
        obtain ⟨-, hb⟩ := take8_of_parse hn1 hno1 hp1 h1 h2
        xcut .join
        · refine ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ?_, hj, wK,
            Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
          show Pred (s1.regs.rax.toBitVec + 1#64) _
          rw [hax1']
          exact Or.inr (PredW.miss h1 h2 hb hn9)
        · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
      ·
        xcut .join
        · exact ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
            hP, hj, wK,
            Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
        · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
      ·
        have hr1 : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = false := by assumption
        have hr2 : (s1.regs.rax.toBitVec - 100#64).ult 999999900#64 = true := by assumption
        have hvr : 100 ≤ v1 ∧ v1 < 10 ^ 9 ∧ ¬ (10 ^ 7 ≤ v1 ∧ v1 < 10 ^ 8) := by
          rw [hax1'] at hr1 hr2
          simp only [BitVec.ult, decide_eq_true_eq, decide_eq_false_iff_not, BitVec.toNat_sub,
            BitVec.toNat_ofNat] at hr1 hr2
          omega
        obtain ⟨hn3, hn9⟩ := set_len hp1 hn1 hno1 hvr.1 hvr.2.1
        have hdx' : s1.regs.rdx.toBitVec = s1.regs.rdi.toBitVec + BitVec.ofNat 64 n1 := by
          rw [hdx1', hdi1']
        rw [hdx', X86WP.bv_add_sub_cancel_left]
        generalize hc : BitVec.ofNat 64 n1 - 8#64 = c
        have hA : s1.regs.rdi.toBitVec + c = x.base + BitVec.ofNat 64 (off x.ls j + 6 + n1 - 8) := by
          rw [← hc, hdi1']; exact addr_off (by omega) (by omega)
        refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6 + n1 - 8) .W64
          (addr := s1.regs.rdi.toBitVec + c) (by xent) (by simp only [Width.bytes]; omega) hA (fun r2 => ?_)
        have hrd2 : X86WP.RdOK (s1.regs.rdi.toBitVec + c) 8 := rd_at_off hrL (by omega) hLlt hA
        have hrdb : X86WP.RdOK s1.regs.rdi.toBitVec 1 := rd_at_off hrL (by omega) hLlt hdi1'
        have hOL : off x.ls j + 6 < x.L.length := by omega
        xrun hk
        ·
          xcut .join
          · exact ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
              hP, hj, wK,
              Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
          · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
        ·
          have hd9 := (by assumption : (BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 6 + n1 - 8) x.L)))) == 57#8) = false)
          have h9 : BitVec.setWidth 8 (bswap64 (wordOfBytes Width.W64
              ((x.L.drop (off x.ls j + 6 + n1 - 8)).take 8))) ≠ 57#8 := by
            intro e; rw [e] at hd9; exact absurd hd9 (by decide)
          have hset := Pred2V.set (L := x.L) (o := off x.ls j + 6) hp1 hn1 hno1 hvr.1 hvr.2.1
            hvr.2.2 (by omega) (by omega) h9
          have hval : BitVec.setWidth 32 (s1.regs.rax.toBitVec + 1#64) = BitVec.ofNat 32 (v1 + 1) := by
            rw [hax1']; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hbyte : wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L)) =
              x.L[off x.ls j + 6]'hOL := by
            rw [take1_of_lt hOL]
            exact BitVec.eq_of_toNat_eq (by rw [wob8_toNat])
          refine wpS_rd (a := x.base) (L := x.L) (off x.ls j + 6) .W8
            (addr := s1.regs.rdi.toBitVec) (by xent) (by simp only [Width.bytes]; omega) hdi1' (fun r3 => ?_)
          xrun hk
          have hP2n : Pred2 (bswap64 (wordOfBytes Width.W64
                (List.take 8 (List.drop (off x.ls j + 6 + n1 - 8) x.L))) + 1#64)
              (BitVec.setWidth 32 (s1.regs.rax.toBitVec + 1#64))
              (wordOfBytes Width.W8 (List.take 1 (List.drop (off x.ls j + 6) x.L))) c := by
            rw [hval, hbyte, ← hc]; exact Or.inr hset
          xcut .join
          · exact ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
              hP, hj, wK,
              Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
          · exact sat_of_V hP2n (by simp only [LoopMemV]; xsep hm)
      ·
        have hult : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true := by assumption
        have ht : (bswap64 (wordOfBytes Width.W64
            (List.take 8 (List.drop (off x.ls j + 6) x.L))) == 4123389851770370361#64) = false := by assumption
        obtain ⟨h1, h2⟩ := range8 hv1 (by rw [← hax1']; exact hult)
        obtain ⟨-, hb⟩ := take8_of_parse hn1 hno1 hp1 h1 h2
        xcut .join
        · refine ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl ?_, hj, wK,
            Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
          show Pred (s1.regs.rax.toBitVec + 1#64) _
          rw [hax1']
          exact ConLecheX86.Hand.Prove.F1.PsLinesCarryStep.Pred.carryMiss h1 h2 hb ht
        · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
      ·
        xcut .join
        · exact ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl Pred.init, hj, wK,
            Or.inl ⟨n1, v1, hdx1', hax1', hv1, hn1, hno1, Or.inl hp1⟩⟩
        · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm)
    ·
      have hdx1' : s1.regs.rdx.toBitVec = nilAddr := hdx1
      have hax1' : s1.regs.rax.toBitVec = 0#64 := hax1
      xrun hk
      all_goals first
        | (exfalso
           have hr := (by assumption : (s1.regs.rax.toBitVec - 10000000#64).ult 90000000#64 = true)
           rw [hax1'] at hr; exact absurd hr (by decide))
        | (exfalso
           have hr := (by assumption : (s1.regs.rax.toBitVec - 100#64).ult 999999900#64 = true)
           rw [hax1'] at hr; exact absurd hr (by decide))
        | (xcut .join
           · exact ⟨LoopRegs.setP hL0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
               hP, hj, wK,
               Or.inr ⟨hdx1', hax1', hnil⟩⟩
           · exact sat_of_V hP2 (by simp only [LoopMemV]; xsep hm))

set_option maxHeartbeats 4000000 in
/-- The join: the index moves to `r10`; `,"lam":{"binderInfo":"` (three loads) and the binder info with its
closing quote; then `ps_lines__lbody` with `r11d` the binder info's code and `rdx` after the quote. -/
theorem r_join {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hlb : LbodyH room dc x R ra t j p q T) :
    (lcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) .join := by
  xenter hk
  obtain ⟨hL, hj, wK, hN⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have h6le : 6 ≤ x.ls[j].length := win_prefix hLA hj (P := kLam0) (by decide) wK
  rcases hN with ⟨n1, v1, hdx1, hax1, hv1, hn1, hno1, hnh⟩ | ⟨hdx1, hax1, -⟩
  ·
    have hdx1' : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6) + BitVec.ofNat 64 n1 := hdx1
    have hax1' : s.regs.rax.toBitVec = BitVec.ofNat 64 v1 := hax1
    have hn1' : n1 ≤ (x.L.drop (off x.ls j + 6)).length := hn1
    have hno1' : 0x0A#8 ∉ (x.L.drop (off x.ls j + 6)).take n1 := hno1
    have hJ1 := nat_in_line hLA hj (J := 6) h6le hn1' hno1'
    have hb1 := in_bytes hLA hj hJ1 (show 37 ≤ 64 by omega)
    have hlA := bytesU_take_length hn1'
    have h0 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + 6 + n1) := by
      rw [hdx1', ofNat_add3]
    have hQ : ∀ c : Nat, s.regs.rdx.toBitVec + BitVec.ofNat 64 c =
        x.base + BitVec.ofNat 64 (off x.ls j + 6 + n1 + c) := by
      intro c; rw [hdx1']; simp only [BitVec.ofNat_add]; ac_rfl
    have hR : ∀ (bi : BinderInfoRec) (c : Nat), c = (biText bi).length + 23 →
        s.regs.rdx.toBitVec + BitVec.ofNat 64 c = s.regs.rbx.toBitVec +
          BitVec.ofNat 64 (lamPre (bytesU ((x.L.drop (off x.ls j + 6)).take n1)) bi).length := by
      intro bi c hc
      rw [lamPre_length_ie, hlA, hdx1', hbx, show n1 + (biText bi).length + 29 = 6 + n1 + c by omega]
      simp only [BitVec.ofNat_add]; ac_rfl
    have hT : wordOfBytes .W64 (List.take 8 (List.drop (off x.ls j + 6 + n1) x.L)) = 8879447468495610412#64 →
        ConLeche.Json.NumberText (bytesU ((x.L.drop (off x.ls j + 6)).take n1)) (v1 : Int) :=
      fun hA => nat_text hn1' hno1' (resolve_comma hnh (by omega) hA)
    have r0 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + 6 + n1) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) h0
    have r6 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 6#64)
      (off x.ls j + 6 + n1 + 6) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 6)
    have r14 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 14#64)
      (off x.ls j + 6 + n1 + 14) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 14)
    have r22 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 22#64)
      (off x.ls j + 6 + n1 + 22) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 22)
    have r30b := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 30#64)
      (off x.ls j + 6 + n1 + 30) .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 30)
    have r30 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 30#64)
      (off x.ls j + 6 + n1 + 30) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 30)
    have r34b := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 34#64)
      (off x.ls j + 6 + n1 + 34) .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 34)
    have r33 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec + 33#64)
      (off x.ls j + 6 + n1 + 33) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (hQ 33)
    have k0 : X86WP.RdOK s.regs.rdx.toBitVec 8 := rd_at_off hrL (o := off x.ls j + 6 + n1) (by omega) hLlt h0
    have k6 : X86WP.RdOK (s.regs.rdx.toBitVec + 6#64) 8 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 6) (by omega) hLlt (hQ 6)
    have k14 : X86WP.RdOK (s.regs.rdx.toBitVec + 14#64) 8 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 14) (by omega) hLlt (hQ 14)
    have k22 : X86WP.RdOK (s.regs.rdx.toBitVec + 22#64) 8 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 22) (by omega) hLlt (hQ 22)
    have k30b : X86WP.RdOK (s.regs.rdx.toBitVec + 30#64) 1 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 30) (by omega) hLlt (hQ 30)
    have k30 : X86WP.RdOK (s.regs.rdx.toBitVec + 30#64) 4 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 30) (by omega) hLlt (hQ 30)
    have k34b : X86WP.RdOK (s.regs.rdx.toBitVec + 34#64) 1 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 34) (by omega) hLlt (hQ 34)
    have k33 : X86WP.RdOK (s.regs.rdx.toBitVec + 33#64) 4 :=
      rd_at_off hrL (o := off x.ls j + 6 + n1 + 33) (by omega) hLlt (hQ 33)
    xrun hk stops ["ps_lines__gen", "ps_lines__lbody"]
    all_goals first
      | (exact exit_end fun m hm =>
          hgen _ (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm)
      | skip
    ·
      rename_i hA hB hC hD _
      have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .default ++ [0x22]) :=
        win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
      exact exit_end fun m hm => hlb _ v1 .default _
        (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl)
        (lam_win wK hn1' hb1 hA hB hC wB) (hT hA) hv1 hax1' (hR .default 30 rfl) hm
    ·
      rename_i hA hB hC _ hD hE
      have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .implicit) :=
        win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
      have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) [0x22] :=
        win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hE (by decide)
      have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .implicit ++ [0x22]) :=
        win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
      exact exit_end fun m hm => hlb _ v1 .implicit _
        (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl)
        (lam_win wK hn1' hb1 hA hB hC wB) (hT hA) hv1 hax1' (hR .implicit 31 rfl) hm
    ·
      rename_i hA hB hC _ _ hD hE hF
      have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .instImplicit).take 8) :=
        win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
      have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) ((biText .instImplicit).drop 8) :=
        win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
      have e3 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 34) [0x22] :=
        win_cmp (w := .W8) (n := 1) (by omega) rfl rfl hF (by decide)
      have e12 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .instImplicit) :=
        win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
      have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .instImplicit ++ [0x22]) :=
        win_ovl_ie e12 e3 (i := 12) (by decide) (by omega) (by decide)
      exact exit_end fun m hm => hlb _ v1 .instImplicit _
        (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl)
        (lam_win wK hn1' hb1 hA hB hC wB) (hT hA) hv1 hax1' (hR .instImplicit 35 rfl) hm
    ·
      rename_i hA hB hC _ _ _ hD hE hF
      have e1 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .strictImplicit).take 8) :=
        win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hD (by decide)
      have e2 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 30) (((biText .strictImplicit).drop 8).take 4) :=
        win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hE (by decide)
      have e3 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 33) ((biText .strictImplicit).drop 11 ++ [0x22]) :=
        win_cmp (w := .W32) (n := 4) (by omega) rfl rfl hF (by decide)
      have e12 : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) ((biText .strictImplicit).take 12) :=
        win_ovl_ie e1 e2 (i := 8) (by decide) (by omega) (by decide)
      have wB : Win (bytesU x.L) (off x.ls j + 6 + n1 + 22) (biText .strictImplicit ++ [0x22]) :=
        win_ovl_ie e12 e3 (i := 11) (by decide) (by omega) (by decide)
      exact exit_end fun m hm => hlb _ v1 .strictImplicit _
        (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl)
        (lam_win wK hn1' hb1 hA hB hC wB) (hT hA) hv1 hax1' (hR .strictImplicit 37 rfl) hm
  ·
    have hdx1' : s.regs.rdx.toBitVec = nilAddr := hdx1
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (a := nilAddr) (L := nilBytes) 0 .W64 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx1']; simp)
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx1']; simp)
    have hne : wordOfBytes Width.W64 (List.take 8 (List.drop 0 nilBytes)) ≠ 8879447468495610412#64 := by decide
    xrun hk stops ["ps_lines__gen", "ps_lines__lbody"]
    exact exit_end fun m hm =>
      hgen _ (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm

/-- Every region of the path's cut table. -/
theorem regions {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hend : EndH R t T)
    (hlb : LbodyH room dc x R ra t j p q T) :
    ∀ i, (lcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) i
  | .head => r_head hk room dc x R ra t j p q hgen
  | .miss => r_miss hk room dc x R ra t j p q
  | .pf => r_pf hk room dc hpf x R ra t j p q hend
  | .join => r_join hk room dc x R ra t j p q hgen hlb

/-- **From the head of a `lam` line every run reaches `T`.** -/
theorem ie_runs {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F1.PsLines.code k) (room : Room) (dc : Nat)
    (hpf : PfNat.pfNatC.Meets dc (Kraken.Labels.label! "pf_nat"))
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (hend : EndH R t T)
    (hlb : LbodyH room dc x R ra t j p q T) {s : MachineData} (hL : LoopRegs room dc x t j p q s)
    (hj : j < x.ls.length) (hh : (D x j).take 4 = ieHead)
    (hm : Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem) :
    Runs (Kraken.Labels.label! "ps_lines__ie") s T :=
  runs_trans ((lcuts room dc x R ra t j p q).runs_label
    (regions hk room dc hpf x R ra t j p q hgen hend hlb) .head rfl ⟨hL, hj, hh⟩ hm) fun _ h => h

end ConLecheX86.Hand.Prove.F1.PsLinesLamSite
