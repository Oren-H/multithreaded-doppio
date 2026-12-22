import ConLecheX86.Prove.F1.PsLinesLbody
import ConLecheX86.F2.Prove.F1.PsLinesCuts
import ConLecheX86.F2.Prove.F1.PsLinesFast
import ConLecheX86.F2.Prove.F1.PsLinesBytes
import ConLecheX86.F2.Prove.F1.PaLam
import ConLecheX86.F2.Prove.F1.Apply
import ConLecheX86.F2.Prove.F1.Lines
import ConLecheX86.F2.Prove.F1.PsView
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.Prove.F1.PsLinesPiSite
import ConLecheX86.Hand.Prove.F1.PsLinesCopy
import ConLecheX86.Hand.Prove.F1.PsLinesBodyHit
import ConLecheX86.Hand.Prove.F1.PsLinesMkInline

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding lineStep headStep linesM streamM
open ConLecheX86.F2.Prove.F1.Lines (lineStep headStep linesM streamM)
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines
open ConLecheX86.Hand.Prove.F1.PsLinesPiSite (GenH EndH NextH aI endH_at exit_gen exit_next)
open ConLecheX86.Hand.Prove.F1.PsLinesCopy (CLabs outT tailQ8 tailQ9 tailW CopyH Fr NF RetP copy_runs r_long_Q8
  r_long_Q9 r_long_W head_wpS)
open ConLecheX86.Hand.Prove.F1.PsLinesBodyHit (RetH RetH.of_ret RetH.hit headL headL_wpS win_drop resolve_win)
open ConLecheX86.Prove.F1.PsNat (NatRes)
open ConLecheX86.Prove.F1.PfNat (NilRes)
variable {V : Tables2} {W : RestView} [XHost]

/-! ## The labels of the three copies and their place in the code -/

/-- The labels of the copy at the body field. -/
def lbL2 : CLabs := ⟨"ps_lines__m2_zero", "ps_lines__m2_nodigit", "ps_lines__m2_long", "ps_lines__m2_l8",
  "ps_lines__m2_body", "ps_lines__m2_test", "ps_lines__m2_none", "ps_lines__m2_ret", "ps_lines__m2_sep"⟩

/-- The labels of the copy at the name field. -/
def lbL3 : CLabs := ⟨"ps_lines__m3_zero", "ps_lines__m3_nodigit", "ps_lines__m3_long", "ps_lines__m3_l8",
  "ps_lines__m3_body", "ps_lines__m3_test", "ps_lines__m3_none", "ps_lines__m3_ret", "ps_lines__m3_sep"⟩

/-- The labels of the copy at the type field. -/
def lbL4 : CLabs := ⟨"ps_lines__m4_zero", "ps_lines__m4_nodigit", "ps_lines__m4_long", "ps_lines__m4_l8",
  "ps_lines__m4_body", "ps_lines__m4_test", "ps_lines__m4_none", "ps_lines__m4_ret", "ps_lines__m4_sep"⟩

/-- The blocks of `ps_lines` before the out-of-line blocks of the `lam` path's copies. -/
def preLb : Program :=
  c_entry ++ ConLecheX86.Prove.F1.PsLines.b1 ++ ConLecheX86.Prove.F1.PsLines.b2 ++
  ConLecheX86.Prove.F1.PsLines.b3 ++ c_app ++ c_n1_ret ++ c_n1_sep ++ c_t6j_fn ++ c_m1_sep ++ c_t6j_app ++
  c_n1_zero ++ c_n1_nodigit ++ c_n1_long ++ c_n1_l8 ++ c_n1_body ++ c_n1_test ++ c_n1_none ++ c_ie ++ c_t6j_lam ++
  c_lbi1 ++ c_lbi2 ++ c_lbi3 ++ c_lbody ++ c_lbm ++ c_m2_ret ++ c_m2_sep ++ c_m3_ret ++ c_m3_sep ++ c_m4_ret ++ c_m4_sep ++ c_lam_mk ++
  c_pi ++ c_pbi1 ++ c_pbi2 ++ c_pbi3 ++ c_pbody ++ c_pbm ++ c_m5_ret ++ c_m5_sep ++ c_m6_ret ++ c_m6_sep ++ c_m7_ret ++
  c_m7_sep ++ c_t6j_pi ++ c_pi_mk ++ c_t6m_fn ++ c_m1_ret ++ c_t6m_app ++ c_t6z_app ++ c_t6p_app ++ c_t6n_app ++ c_t6i_app ++ c_t6m_lam ++ c_t6z_lam ++ c_t6p_lam ++ c_t6n_lam ++ c_t6i_lam ++ c_t6m_pi ++ c_t6z_pi ++ c_t6p_pi ++ c_t6n_pi ++
  c_t6i_pi ++ c_t6c_app ++ c_t6c_lam ++ c_t6c_pi ++ c_m1_zero ++ c_m1_nodigit ++ c_m1_long ++ c_m1_l8 ++ c_m1_body ++ c_m1_test ++ c_m1_none

/-- The blocks of `ps_lines` after the out-of-line blocks of the `lam` path's copies. -/
def sufLb : Program :=
  c_m5_zero ++ c_m5_nodigit ++ c_m5_long ++ c_m5_l8 ++ c_m5_body ++ c_m5_test ++ c_m5_none ++ c_m6_zero ++
  c_m6_nodigit ++ c_m6_long ++ c_m6_l8 ++ c_m6_body ++ c_m6_test ++ c_m6_none ++ c_m7_zero ++ c_m7_nodigit ++
  c_m7_long ++ c_m7_l8 ++ c_m7_body ++ c_m7_test ++ c_m7_none

omit [XHost] in
/-- The out-of-line blocks of the body's copy: the copy's second part, separator `,"name":`, save to `r8`. -/
theorem m2_out : c_m2_zero ++ c_m2_nodigit ++ c_m2_long ++ c_m2_l8 ++ c_m2_body ++ c_m2_test ++ c_m2_none =
    outT lbL2 (tailQ8 lbL2) := rfl

omit [XHost] in
/-- The out-of-line blocks of the name's copy: the copy's second part, separator `,"type":`, save to `r9`. -/
theorem m3_out : c_m3_zero ++ c_m3_nodigit ++ c_m3_long ++ c_m3_l8 ++ c_m3_body ++ c_m3_test ++ c_m3_none =
    outT lbL3 (tailQ9 lbL3) := rfl

omit [XHost] in
/-- The out-of-line blocks of the type's copy: the copy's second part, separator `}}`, no save. -/
theorem m4_out : c_m4_zero ++ c_m4_nodigit ++ c_m4_long ++ c_m4_l8 ++ c_m4_body ++ c_m4_test ++ c_m4_none =
    outT lbL4 (tailW lbL4) := rfl

omit [XHost] in
/-- The code around the out-of-line blocks of the three copies. -/
theorem lb_split : code = preLb ++
    (c_m2_zero ++ c_m2_nodigit ++ c_m2_long ++ c_m2_l8 ++ c_m2_body ++ c_m2_test ++ c_m2_none) ++
    (c_m3_zero ++ c_m3_nodigit ++ c_m3_long ++ c_m3_l8 ++ c_m3_body ++ c_m3_test ++ c_m3_none) ++
    (c_m4_zero ++ c_m4_nodigit ++ c_m4_long ++ c_m4_l8 ++ c_m4_body ++ c_m4_test ++ c_m4_none) ++ sufLb := by
  simp only [code, preLb, sufLb, List.append_assoc]

/-- The places of the three copies' second parts. -/
theorem lb_at {k : Nat} (hk : XInfixAt code k) :
    (∃ k', XInfixAt (outT lbL2 (tailQ8 lbL2)) k') ∧ (∃ k', XInfixAt (outT lbL3 (tailQ9 lbL3)) k') ∧
      (∃ k', XInfixAt (outT lbL4 (tailW lbL4)) k') := by
  rw [lb_split] at hk
  rw [← m2_out, ← m3_out, ← m4_out]
  exact ⟨⟨_, hk.append_left.append_left.append_left.append_right⟩, ⟨_, hk.append_left.append_left.append_right⟩,
    ⟨_, hk.append_left.append_right⟩⟩

/-! ## What holds along the path -/

/-- Along the `lam` path of line `j`: the loop invariant, the index text `sI` with its value `i`, in `r10`. -/
def LbF (room : Room) (dc : Nat) (x : LsArgs V W) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    (sI : List UInt8) (i : Nat) (s : MachineData) : Prop :=
  LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧ ConLeche.Json.NumberText sI (i : Int) ∧ i < 10 ^ 19 ∧
    s.regs.r10.toBitVec = BitVec.ofNat 64 i

/-- A number field that was read: its text `sX` has no LF and is the JSON number `v`. -/
def NumT (sX : List UInt8) (v : Nat) : Prop :=
  (10 : UInt8) ∉ sX ∧ ConLeche.Json.NumberText sX (v : Int) ∧ v < 10 ^ 19

theorem LbF.same {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {sI : List UInt8} {i : Nat} {s s' : MachineData} (h : LbF room dc x t j p q sI i s)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15)
    (hdf : s'.df = false) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) (hbx : s'.regs.rbx = s.regs.rbx)
    (hr12 : s'.regs.r12 = s.regs.r12) (hr13 : s'.regs.r13 = s.regs.r13) (h10 : s'.regs.r10 = s.regs.r10) :
    LbF room dc x t j p q sI i s' :=
  ⟨LoopRegs.same h.1 hrsp h14 h15 hdf hk hbp hbx hr12 hr13, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h10]; exact h.2.2.2.2⟩

/-- `LbF` at a state whose registers of `Fr` are those of a state with `LbF`. -/
theorem LbF.fr {room : Room} {dc : Nat} {x : LsArgs V W} {t : MachineData} {j : Nat} {p : PState}
    {q : PImg V W} {sI : List UInt8} {i : Nat} {s s' : MachineData} (h : LbF room dc x t j p q sI i s)
    (hfr : Fr s s') : LbF room dc x t j p q sI i s' := by
  obtain ⟨hbx', hsp', hbp', -, -, -, -, h10', -, h12', h13', h14', h15', hdf', -⟩ := hfr
  exact LbF.same h hsp' h14' h15' (hdf'.trans h.1.2.2.2.2.1) ⟨rfl, rfl, rfl, rfl⟩ hbp' hbx' h12' h13' h10'

/-! ## The cut table of the path -/

inductive LbCut where
  | head (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
  | lbm (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
  | ret2 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
  | sep2 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat)
  | ret3 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat)
  | sep3 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat)
  | ret4 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat)
  | sep4 (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat)
      (sT : List UInt8) (v3 : Nat)

/-- The cut table of the `lam` path of line `j` (parse state `p`, image `q`). At `lbm` the body's first eight bytes
are in `rax` (the body's copy after its first load); at `ret2` the body's copy has returned or the body's test
has hit (`RetH` of the field); at `ret3`, `ret4` the copy has returned (`RetP` of the field); at `sep<k>` the separator after the field has been compared (`rdx` at it) and the value
saved. Every cut's memory is the loop's. -/
def lbcuts (room : Room) (dc : Nat) (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat)
    (p : PState) (q : PImg V W) : Cuts LbCut where
  lab
    | .head .. => "ps_lines__lbody"
    | .lbm .. => "ps_lines__lbm"
    | .ret2 .. => "ps_lines__m2_ret"
    | .sep2 .. => "ps_lines__m2_sep"
    | .ret3 .. => "ps_lines__m3_ret"
    | .sep3 .. => "ps_lines__m3_sep"
    | .ret4 .. => "ps_lines__m4_ret"
    | .sep4 .. => "ps_lines__m4_sep"
  pre
    | .head sI i bi => fun s => LoopRegs room dc x t j p q s ∧ j < x.ls.length ∧
        (D x j).take (lamPre sI bi).length = lamPre sI bi ∧ ConLeche.Json.NumberText sI (i : Int) ∧ i < 10 ^ 19 ∧
        s.regs.r10.toBitVec = BitVec.ofNat 64 i ∧
        s.regs.rdx.toBitVec = s.regs.rbx.toBitVec + BitVec.ofNat 64 (lamPre sI bi).length
    | .lbm sI i bi => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1) ∧
        s.regs.rdi.toBitVec = (aI x j ((lamPre sI bi).length + 8)).p ∧
        s.regs.rax.toBitVec = wordOfBytes .W64 ((aI x j ((lamPre sI bi).length + 8)).L.take 8)
    | .ret2 sI i bi => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1) ∧
        RetH (aI x j ((lamPre sI bi).length + 8)) s
    | .sep2 sI i bi sB v1 => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName) ∧ NumT sB v1 ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8) + sB.length)
    | .ret3 sI i bi sB v1 => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName) ∧ NumT sB v1 ∧
        s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        RetP (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)) s
    | .sep3 sI i bi sB v1 sN v2 => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType) ∧ NumT sB v1 ∧
        NumT sN v2 ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        s.regs.rdx.toBitVec =
          x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) + sN.length)
    | .ret4 sI i bi sB v1 sN v2 => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType) ∧ NumT sB v1 ∧
        NumT sN v2 ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        RetP (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)) s
    | .sep4 sI i bi sB v1 sN v2 sT v3 => fun s => LbF room dc x t j p q sI i s ∧
        Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kEnd2) ∧
        NumT sB v1 ∧ NumT sN v2 ∧ NumT sT v3 ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 v3 ∧
        s.regs.rdx.toBitVec = x.base +
          BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + sT.length)
  mem _ := fun s => Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec)
  meas
    | .head .. => fun _ => 8
    | .lbm .. => fun _ => 7
    | .ret2 .. => fun _ => 6
    | .sep2 .. => fun _ => 5
    | .ret3 .. => fun _ => 4
    | .sep3 .. => fun _ => 3
    | .ret4 .. => fun _ => 2
    | .sep4 .. => fun _ => 1

/-! ## Facts the regions use -/

/-- A run that is at a cut of a table, with the cut's facts and a smaller measure, is in the table's target. -/
theorem lb_runs_cut {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (i : ι) {l : String}
    (hl : C.lab i = l) {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) (hμ : C.meas i s < n) :
    Runs (Kraken.Labels.label! l) s (C.Tgt post n) :=
  Runs.done (Or.inr ⟨i, by simp only [Cuts.addr, hl], ⟨hpre, hmem⟩, hμ⟩)

/-- The loop's memory holds the caller's frame, the rest dropped into `anyHeap`. -/
theorem lb_loopMem_any {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    {r : BitVec 64} {m : DataMem} (hm : m ⊨ LoopMem dc x R ra t q r) : m ⊨ anyHeap ∗ R := by
  simp only [LoopMem, ← sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A load of `w` bytes at offset `i` of the field at offset `o` of the lines, inside the loop's memory. -/
theorem lb_rd {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V W}
    (r : BitVec 64) {o : Nat} (i : Nat) (w : Width) (hoff : i + w.bytes ≤ (x.L.drop o).length) {addr : BitVec 64}
    (haddr : addr = x.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :
    X86WP.MemRd (SepProp.Satisfies (LoopMem dc x R ra t q r)) addr w
      (wordOfBytes w (((x.L.drop o).drop i).take w.bytes)) := by
  have hl : o + i + w.bytes ≤ x.L.length := by
    rw [List.length_drop] at hoff
    cases w <;> simp only [Width.bytes] at hoff ⊢ <;> omega
  rw [List.drop_drop]
  exact rd_at (o + i) w (by simp only [LoopMem]; xent) hl (by rw [haddr, ofNat_add3])

/-- What the path gives a copy at the field at offset `J` of line `j`: the facts `B` (with the loop invariant),
the field's bytes in the loop's memory, the join's runs `hret`, and the give-ups through `EndH`. -/
theorem lb_copyH {room : Room} {dc : Nat} {x : LsArgs V W} {R : SepProp} {ra : Int64} {t : MachineData} {j : Nat}
    {p : PState} {q : PImg V W} {T : MachineState → Prop} {ι : Type} {C : Cuts ι} {n : Nat} (ℓ : CLabs) (J : Nat)
    {B : MachineData → Prop} (hBL : ∀ s, B s → LoopRegs room dc x t j p q s) (hfr : ∀ s s', B s → Fr s s' → B s')
    (hE : EndH R t T)
    (hret : ∀ s, B s → RetP (aI x j J) s → SepProp.Satisfies (LoopMem dc x R ra t q s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! ℓ.ret) s (C.Tgt (fun st => Runs st.pc st.data T) n)) :
    CopyH ℓ (aI x j J) B (LoopMem dc x R ra t q) (C.Tgt (fun st => Runs st.pc st.data T) n) where
  fr := hfr
  rd := fun r i w addr hoff haddr => lb_rd r i w hoff haddr
  ret := hret
  fin := fun a s0 s' ha hB hF hm' => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h14', h15', hdf', -⟩ := hF
    have hL := hBL s0 hB
    exact Runs.done (Or.inl (hE a s' ⟨ha, h14'.trans hL.2.2.1, h15'.trans hL.2.2.2.1, hdf'.trans hL.2.2.2.2.1,
      ⟨rfl, rfl, rfl, rfl⟩⟩ (lb_loopMem_any hm')))

omit [XHost] in
/-- A window over the bytes of a field at offset `o` is a window over the lines at `o + i`. -/
theorem lb_win_shift {L : List (BitVec 8)} {o i : Nat} {c : List UInt8} (h : Win (bytesU (L.drop o)) i c) :
    Win (bytesU L) (o + i) c := by
  unfold Win at h ⊢
  rw [bytesU_drop, List.drop_drop] at h
  exact h

/-- A number of `n` bytes read at offset `J` of line `j` after the window `P`, followed by the window `c`: the
longer window, the number's text facts and its length. -/
theorem lb_num {x : LsArgs V W} {j : Nat} {P c : List UInt8} {J n v : Nat}
    (hW : Win (bytesU x.L) (off x.ls j) P) (hl : P.length = J) (hN : NF (aI x j J) n v)
    (hc : Win (bytesU x.L) (off x.ls j + J + n) c) :
    Win (bytesU x.L) (off x.ls j) (P ++ bytesU ((x.L.drop (off x.ls j + J)).take n) ++ c) ∧
      NumT (bytesU ((x.L.drop (off x.ls j + J)).take n)) v ∧
      (bytesU ((x.L.drop (off x.ls j + J)).take n)).length = n := by
  obtain ⟨hv, hn, hno, hp⟩ := hN
  have hn' : n ≤ (x.L.drop (off x.ls j + J)).length := hn
  have hlen := bytesU_take_length hn'
  refine ⟨win_app' (win_app' hW (win_lend hn') (by rw [hl])) hc ?_, ⟨nlf_bytesU hno, nat_text hn' hno hp, hv⟩, hlen⟩
  simp only [List.length_append, hl, hlen]; omega

omit [XHost] in
theorem lb_nlf1 {sI : List UInt8} {i : Nat} (hI : ConLeche.Json.NumberText sI (i : Int)) (bi : BinderInfoRec) :
    (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 := by
  simp only [List.mem_append, not_or]; exact ⟨nlf_lamPre_lb hI bi, by decide⟩

omit [XHost] in
theorem lb_nlf2 {sI sB : List UInt8} {i v1 : Nat} (hI : ConLeche.Json.NumberText sI (i : Int)) (bi : BinderInfoRec)
    (hB : NumT sB v1) : (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName := by
  have := lb_nlf1 hI bi
  simp only [List.mem_append, not_or] at this ⊢; exact ⟨⟨this, hB.1⟩, by decide⟩

omit [XHost] in
theorem lb_nlf3 {sI sB sN : List UInt8} {i v1 v2 : Nat} (hI : ConLeche.Json.NumberText sI (i : Int))
    (bi : BinderInfoRec) (hB : NumT sB v1) (hN : NumT sN v2) :
    (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType := by
  have := lb_nlf2 hI bi hB
  simp only [List.mem_append, not_or] at this ⊢; exact ⟨⟨this, hN.1⟩, by decide⟩

omit [XHost] in
theorem lb_nlf4 {sI sB sN sT : List UInt8} {i v1 v2 v3 : Nat} (hI : ConLeche.Json.NumberText sI (i : Int))
    (bi : BinderInfoRec) (hB : NumT sB v1) (hN : NumT sN v2) (hT : NumT sT v3) :
    (10 : UInt8) ∉ lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType ++ sT ++ kEnd2 := by
  have := lb_nlf3 hI bi hB hN
  simp only [List.mem_append, not_or] at this ⊢; exact ⟨⟨this, hT.1⟩, by decide⟩

omit [XHost] in
/-- An address `b + o` with the offset written another way. -/
theorem lb_adr {b : BitVec 64} {m n : Nat} (h : m = n) : b + BitVec.ofNat 64 m = b + BitVec.ofNat 64 n := by
  rw [h]

/-! ## The regions -/

set_option maxHeartbeats 4000000 in
/-- The head: `,"body":`, then the body's first eight bytes against `r13 - 2`; a hit to the body's join, a miss to
the body's copy after its first load, else to `gen`. -/
theorem r_lb_head {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T)
    (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.head sI i bi) := by
  xenter hk
  obtain ⟨hL, hj, hD, hI, hi, h10, hdx⟩ := hpre
  have hL0 := hL
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ := hL
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have nP : (10 : UInt8) ∉ lamPre sI bi := nlf_lamPre_lb hI bi
  have wP : Win (bytesU x.L) (off x.ls j) (lamPre sI bi) := win_head hD
  have hPl : (lamPre sI bi).length ≤ x.ls[j].length := win_prefix hLA hj nP wP
  have hb0 := in_bytes hLA hj hPl (show 64 ≤ 64 by omega)
  have r0 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
    (off x.ls j + (lamPre sI bi).length) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega)
    (by rw [hdx, hbx, ofNat_add3])
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
    rd_at_off hrL (o := off x.ls j + (lamPre sI bi).length) (by omega) hLlt (by rw [hdx, hbx, ofNat_add3])
  have hB1 : LbF room dc x t j p q sI i s := ⟨hL0, hj, hI, hi, h10⟩
  xstep 5
  · exact exit_end fun m hm =>
      hgen _ (LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) hm
  rename_i hc0
  have wB : Win (bytesU x.L) (off x.ls j + (lamPre sI bi).length) (kBody.drop 1) :=
    win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc0 (by decide)
  have wP1 : Win (bytesU x.L) (off x.ls j) (lamPre sI bi ++ kBody.drop 1) := win_app' wP wB rfl
  have hl1 : (lamPre sI bi ++ kBody.drop 1).length = (lamPre sI bi).length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl]
  have hJ1l : (lamPre sI bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf1 hI bi) wP1; omega
  have hb1 := in_bytes hLA hj hJ1l (show 8 ≤ 64 by omega)
  have ho1 : off x.ls j + ((lamPre sI bi).length + 8) ≤ x.L.length := by omega
  have hdi : s.regs.rdx.toBitVec + 8#64 = (aI x j ((lamPre sI bi).length + 8)).p := by
    show _ = x.base + _
    rw [hdx, hbx, ofNat_add3, ofNat_add3]
  have hinv : LineInv (aI x j ((lamPre sI bi).length + 8)).L := lineInv_in hLA hj hJ1l
  have hrA : X86WP.RdOK (aI x j ((lamPre sI bi).length + 8)).p (aI x j ((lamPre sI bi).length + 8)).L.length :=
    rd_sub hrL ho1 hLlt
  have hinv' := hinv
  obtain ⟨⟨e, he, hlenA⟩, hL64⟩ := hinv'
  have hrd1 : X86WP.RdOK (s.regs.rdx.toBitVec + 8#64) 8 := X86WP.RdOK.within hrA (by rw [hdi]; simp; omega)
  have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (off x.ls j + ((lamPre sI bi).length + 8)) .W64
    (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdi
  xrun hk
  ·
    xcut (.lbm sI i bi)
    · exact ⟨LbF.same hB1 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP1, hdi, rfl⟩
    · exact hm
  ·
    xcut (.lbm sI i bi)
    · exact ⟨LbF.same hB1 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP1, hdi, rfl⟩
    · exact hm
  ·
    rename_i heq hjb
    have hlow : 48 + 2 ≤ (BitVec.setWidth 8 s.regs.r13.toBitVec).toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_ofNat] at hjb
      omega
    xcut (.ret2 sI i bi)
    · exact ⟨LbF.same hB1 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP1,
        RetH.hit hP (d := 2) (by decide) (by decide) hlow (by omega) heq
          (by show s.regs.rdx.toBitVec + 16#64 = _; rw [← hdi]; bv_omega) rfl⟩
    · exact hm
  all_goals omega

set_option maxHeartbeats 4000000 in
/-- The body's copy after its first load (`rax` the field's first eight bytes): to its join, to its separator's end
or to a give-up. -/
theorem r_lb_lbm {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.lbm sI i bi) := by
  obtain ⟨⟨k2, hko⟩, -, -⟩ := lb_at hk
  xenter hk
  obtain ⟨hB1, wP1, hdi, hax⟩ := hpre
  have hL0 := hB1.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hB1.1
  have hj := hB1.2.1
  have hI := hB1.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl1 : (lamPre sI bi ++ kBody.drop 1).length = (lamPre sI bi).length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl]
  have hJ1l : (lamPre sI bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf1 hI bi) wP1; omega
  have hb1 := in_bytes hLA hj hJ1l (show 8 ≤ 64 by omega)
  have ho1 : off x.ls j + ((lamPre sI bi).length + 8) ≤ x.L.length := by omega
  have hinv : LineInv (aI x j ((lamPre sI bi).length + 8)).L := lineInv_in hLA hj hJ1l
  have hrA : X86WP.RdOK (aI x j ((lamPre sI bi).length + 8)).p (aI x j ((lamPre sI bi).length + 8)).L.length :=
    rd_sub hrL ho1 hLlt
  have H := lb_copyH (C := lbcuts room dc x R ra t j p q) (n := 7) (ra := ra) lbL2 ((lamPre sI bi).length + 8)
    (B := LbF room dc x t j p q sI i) (fun _ h => h.1) (fun _ _ h hF => h.fr hF) hE
    (fun s' hB hR hm' => lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.ret2 sI i bi) rfl ⟨hB, wP1, RetH.of_ret hR⟩ hm' (show 6 < 7 by omega))
  have hlong := r_long_Q8 lbL2 hko _ _ _ H (fun s' r0 v hB hdx' h8 hN hw hm' => by
    have hB' : LbF room dc x t j p q sI i s' :=
      LbF.same hB rfl rfl rfl hB.1.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
    obtain ⟨wN, hT, hlB⟩ := lb_num wP1 hl1 hN (lb_win_shift (c := kName) hw)
    exact lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.sep2 sI i bi _ v) rfl
      ⟨hB', wN, hT, h8, by rw [hdx', hlB]; exact ofNat_add3 _ _ _⟩ hm' (show 5 < 7 by omega))
  have hC := copy_runs lbL2 (tailQ8 lbL2) hko _ _ _ H hlong
  xstep 1
  refine headL_wpS (rest := []) lbL2 (aI x j ((lamPre sI bi).length + 8)) hdi hinv hrA hax ?_ ?_ ?_ ?_
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.2 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hres
    xrun hk stops ["ps_lines__gen"]
    xcut (.ret2 sI i bi)
    · exact ⟨H.fr _ s' (by exact hB1) hfr, wP1, RetH.of_ret (Or.inl hres)⟩
    · show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm
    all_goals omega

set_option maxHeartbeats 4000000 in
/-- The body's join: the body (a number or the body's hit) into `r8`, then `,"name":`, which makes a hit a number
con-leche reads; to the separator's end or to `gen`. -/
theorem r_lb_ret2 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (sI : List UInt8) (i : Nat)
    (bi : BinderInfoRec) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ret2 sI i bi) := by
  xenter hk
  obtain ⟨hF, wP1, hR⟩ := hpre
  have hL0 := hF.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl1 : (lamPre sI bi ++ kBody.drop 1).length = (lamPre sI bi).length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl]
  have hJ1l : (lamPre sI bi).length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf1 hI bi) wP1; omega
  rcases hR with ⟨n1, v1, hdx1, hax1, hv1, hn1, hno1, hnh1⟩ | ⟨hdx1, hax1, -⟩
  ·
    have hdx1' : s.regs.rdx.toBitVec =
        x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8) + n1) :=
      (hdx1 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8)) +
        BitVec.ofNat 64 n1).trans (ofNat_add3 _ _ _)
    have hn1' : n1 ≤ (x.L.drop (off x.ls j + ((lamPre sI bi).length + 8))).length := hn1
    have hJ1n := nat_in_line hLA hj hJ1l hn1' hno1
    have hb1 := in_bytes hLA hj hJ1n (show 8 ≤ 64 by omega)
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((lamPre sI bi).length + 8) + n1) .W64 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx1'
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrL (o := off x.ls j + ((lamPre sI bi).length + 8) + n1) (by omega) hLlt hdx1'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc1
    have wN : Win (bytesU x.L) (off x.ls j + ((lamPre sI bi).length + 8) + n1) kName :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc1 (by decide)
    have hlenA : n1 < (aI x j ((lamPre sI bi).length + 8)).L.length := by
      show n1 < (x.L.drop (off x.ls j + ((lamPre sI bi).length + 8))).length
      rw [List.length_drop]; omega
    have hp1 := resolve_win hnh1 hlenA (win_drop wN) (by decide) (by decide) (by decide)
    obtain ⟨wP2, hB, hlB⟩ := lb_num wP1 hl1 ⟨hv1, hn1, hno1, hp1⟩ wN
    xcut (.sep2 sI i bi (bytesU ((x.L.drop (off x.ls j + ((lamPre sI bi).length + 8))).take n1)) v1)
    · refine ⟨LbF.same hF rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP2, hB, ?_, ?_⟩
      · exact hax1
      · rw [hlB]; exact hdx1'
    · exact hm
    all_goals omega
  ·
    have hdx1' : s.regs.rdx.toBitVec = PfNat.nilAddr := hdx1
    have r1 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := PfNat.nilAddr) (L := nilBytes)
      (addr := s.regs.rdx.toBitVec) 0 .W64 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx1']; simp)
    have hrd1 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx1']; simp)
    have hne : wordOfBytes Width.W64 (List.take 8 (List.drop 0 nilBytes)) ≠ 4189022123868430892#64 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

set_option maxHeartbeats 4000000 in
/-- After `,"name":`: the name's copy; to its join, to its separator's end or to a give-up. -/
theorem r_lb_sep2 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
    (sB : List UInt8) (v1 : Nat) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.sep2 sI i bi sB v1) := by
  obtain ⟨-, ⟨k3, hko⟩, -⟩ := lb_at hk
  xenter hk
  obtain ⟨hF, wP2, hB, h8, hdx⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl2 : (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName).length = (lamPre sI bi).length + 8 + sB.length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl]
  have hJ2l : (lamPre sI bi).length + 8 + sB.length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf2 hI bi hB) wP2; omega
  have hb2 := in_bytes hLA hj hJ2l (show 8 ≤ 64 by omega)
  have ho2 : off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) ≤ x.L.length := by omega
  have hdi : s.regs.rdx.toBitVec + 8#64 = (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)).p := by
    show _ = x.base + _
    rw [hdx, ofNat_add3]
    exact lb_adr (by omega)
  have hinv : LineInv (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)).L := lineInv_in hLA hj hJ2l
  have hrA : X86WP.RdOK (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)).p
      (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)).L.length :=
    rd_sub hrL ho2 hLlt
  have hB1 : LbF room dc x t j p q sI i s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 := ⟨hF, h8⟩
  have H := lb_copyH (C := lbcuts room dc x R ra t j p q) (n := 5) (ra := ra) lbL3
    ((lamPre sI bi).length + 8 + sB.length + 8)
    (B := fun s => LbF room dc x t j p q sI i s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1) (fun _ h => h.1.1)
    (fun _ _ h hF => ⟨h.1.fr hF, by rw [hF.2.2.2.2.2.1]; exact h.2⟩) hE
    (fun s' hB' hR hm' => lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.ret3 sI i bi sB v1) rfl
      ⟨hB'.1, wP2, hB, hB'.2, hR⟩ hm' (show 4 < 5 by omega))
  have hlong := r_long_Q9 lbL3 hko _ _ _ H (fun s' r0 v hB' hdx' h9 hN hw hm' => by
    have hF' : LbF room dc x t j p q sI i s' :=
      LbF.same hB'.1 rfl rfl rfl hB'.1.1.2.2.2.2.1 ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl
    obtain ⟨wN, hT, hlN⟩ := lb_num wP2 hl2 hN (lb_win_shift (c := kType) hw)
    exact lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.sep3 sI i bi sB v1 _ v) rfl
      ⟨hF', wN, hB, hT, hB'.2, by rw [hdx', hlN]; exact ofNat_add3 _ _ _⟩ hm' (show 3 < 5 by omega))
  have hC := copy_runs lbL3 (tailQ9 lbL3) hko _ _ _ H hlong
  xstep 2
  refine head_wpS (rest := []) lbL3 (aI x j ((lamPre sI bi).length + 8 + sB.length + 8)) hdi hinv hrA ?_ ?_ ?_ ?_ ?_
  · exact rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec)
      (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8)) .W64
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdi
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.2 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hres
    have hB2 := H.fr _ s' (by exact hB1) hfr
    xrun hk stops ["ps_lines__gen"]
    xcut (.ret3 sI i bi sB v1)
    · exact ⟨hB2.1, wP2, hB, hB2.2, Or.inl hres⟩
    · show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm
    all_goals omega

set_option maxHeartbeats 4000000 in
/-- The name's join: the name into `r9`, then `,"type":`; to the separator's end or to `gen`. -/
theorem r_lb_ret3 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (sI : List UInt8) (i : Nat)
    (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ret3 sI i bi sB v1) := by
  xenter hk
  obtain ⟨hF, wP2, hB, h8, hR⟩ := hpre
  have hL0 := hF.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl2 : (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName).length = (lamPre sI bi).length + 8 + sB.length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl]
  have hJ2l : (lamPre sI bi).length + 8 + sB.length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf2 hI bi hB) wP2; omega
  rcases hR with ⟨n2, v2, hdx2, hax2, hv2, hn2, hno2, hp2⟩ | ⟨hdx2, hax2, -⟩
  ·
    have hdx2' : s.regs.rdx.toBitVec =
        x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) + n2) :=
      (hdx2 : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8)) +
        BitVec.ofNat 64 n2).trans (ofNat_add3 _ _ _)
    have hn2' : n2 ≤ (x.L.drop (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8))).length := hn2
    have hJ2n := nat_in_line hLA hj hJ2l hn2' hno2
    have hb2 := in_bytes hLA hj hJ2n (show 8 ≤ 64 by omega)
    have r2 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) + n2) .W64 (by simp only [LoopMem]; xent)
      (by simp only [Width.bytes]; omega) hdx2'
    have hrd2 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrL (o := off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) + n2) (by omega) hLlt hdx2'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc2
    have wT : Win (bytesU x.L) (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8) + n2) kType :=
      win_cmp (w := .W64) (n := 8) (by omega) rfl rfl hc2 (by decide)
    obtain ⟨wP3, hN, hlN⟩ := lb_num wP2 hl2 ⟨hv2, hn2, hno2, hp2⟩ wT
    xcut (.sep3 sI i bi sB v1
      (bytesU ((x.L.drop (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8))).take n2)) v2)
    · refine ⟨LbF.same hF rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP3, hB, hN, h8, ?_⟩
      rw [hlN]; exact hdx2'
    · exact hm
    all_goals omega
  ·
    have hdx2' : s.regs.rdx.toBitVec = PfNat.nilAddr := hdx2
    have r2 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := PfNat.nilAddr) (L := nilBytes)
      (addr := s.regs.rdx.toBitVec) 0 .W64 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx2']; simp)
    have hrd2 : X86WP.RdOK s.regs.rdx.toBitVec 8 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx2']; simp)
    have hne : wordOfBytes Width.W64 (List.take 8 (List.drop 0 nilBytes)) ≠ 4189022137156379180#64 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

set_option maxHeartbeats 4000000 in
/-- After `,"type":`: the type's copy; to its join, to its separator's end or to a give-up. -/
theorem r_lb_sep3 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hE : EndH R t T) (sI : List UInt8) (i : Nat) (bi : BinderInfoRec)
    (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.sep3 sI i bi sB v1 sN v2) := by
  obtain ⟨-, -, ⟨k4, hko⟩⟩ := lb_at hk
  xenter hk
  obtain ⟨hF, wP3, hB, hN, h8, hdx⟩ := hpre
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl3 : (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType).length =
      (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl]
  have hJ3l : (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf3 hI bi hB hN) wP3; omega
  have hb3 := in_bytes hLA hj hJ3l (show 8 ≤ 64 by omega)
  have ho3 : off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) ≤ x.L.length := by omega
  have hdi : s.regs.rdx.toBitVec + 8#64 = (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)).p := by
    show _ = x.base + _
    rw [hdx, ofNat_add3]
    exact lb_adr (by omega)
  have hinv : LineInv (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)).L := lineInv_in hLA hj hJ3l
  have hrA : X86WP.RdOK (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)).p
      (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)).L.length :=
    rd_sub hrL ho3 hLlt
  have hB1 : LbF room dc x t j p q sI i s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1 := ⟨hF, h8⟩
  have H := lb_copyH (C := lbcuts room dc x R ra t j p q) (n := 3) (ra := ra) lbL4
    ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)
    (B := fun s => LbF room dc x t j p q sI i s ∧ s.regs.r8.toBitVec = BitVec.ofNat 64 v1) (fun _ h => h.1.1)
    (fun _ _ h hF => ⟨h.1.fr hF, by rw [hF.2.2.2.2.2.1]; exact h.2⟩) hE
    (fun s' hB' hR hm' => lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.ret4 sI i bi sB v1 sN v2) rfl
      ⟨hB'.1, wP3, hB, hN, hB'.2, hR⟩ hm' (show 2 < 3 by omega))
  have hlong := r_long_W lbL4 hko _ _ _ H (fun s' v hB' hdx' hax hT hw hm' => by
    obtain ⟨wE, hT', hlT⟩ := lb_num wP3 hl3 hT (lb_win_shift (c := kEnd2) hw)
    exact lb_runs_cut (C := lbcuts room dc x R ra t j p q) (.sep4 sI i bi sB v1 sN v2 _ v) rfl
      ⟨hB'.1, wE, hB, hN, hT', hB'.2, hax, by rw [hdx', hlT]; exact ofNat_add3 _ _ _⟩ hm' (show 1 < 3 by omega))
  have hC := copy_runs lbL4 (tailW lbL4) hko _ _ _ H hlong
  xstep 2
  refine head_wpS (rest := []) lbL4 (aI x j ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)) hdi hinv
    hrA ?_ ?_ ?_ ?_ ?_
  · exact rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec)
      (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)) .W64
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdi
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.2 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.2.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hP
    exact exit_runs fun m hm' => hC.1 _ (H.fr _ s' (by exact hB1) hfr) hP (by
      show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm')
  · intro s' hfr hres
    have hB2 := H.fr _ s' (by exact hB1) hfr
    xrun hk stops ["ps_lines__gen"]
    xcut (.ret4 sI i bi sB v1 sN v2)
    · exact ⟨hB2.1, wP3, hB, hN, hB2.2, Or.inl hres⟩
    · show SepProp.Satisfies (LoopMem dc x R ra t q s'.regs.rsp.toBitVec) m
      rw [hfr.2.1]; exact hm
    all_goals omega

set_option maxHeartbeats 4000000 in
/-- The type's join: `}}`; to the separator's end or to `gen`. -/
theorem r_lb_ret4 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat)
    (x : LsArgs V W) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V W)
    {T : MachineState → Prop} (hgen : GenH room dc x R ra t j p q T) (sI : List UInt8) (i : Nat)
    (bi : BinderInfoRec) (sB : List UInt8) (v1 : Nat) (sN : List UInt8) (v2 : Nat) :
    (lbcuts room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ret4 sI i bi sB v1 sN v2) := by
  xenter hk
  obtain ⟨hF, wP3, hB, hN, h8, hR⟩ := hpre
  have hL0 := hF.1
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hbx, hjl, hlm, hok, hacc, hgr, hkp, hLA, hrL, hrN, hstk, hdc, hP⟩ :=
    hF.1
  have hj := hF.2.1
  have hI := hF.2.2.1
  have hLlt := hLA.2.2.2
  have hlen := off_lt hj
  have hl3 : (lamPre sI bi ++ kBody.drop 1 ++ sB ++ kName ++ sN ++ kType).length =
      (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 := by
    simp only [List.length_append, show (kBody.drop 1).length = 8 from rfl, show kName.length = 8 from rfl,
      show kType.length = 8 from rfl]
  have hJ3l : (lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8 ≤ x.ls[j].length := by
    have := win_prefix hLA hj (lb_nlf3 hI bi hB hN) wP3; omega
  rcases hR with ⟨n3, v3, hdx3, hax3, hv3, hn3, hno3, hp3⟩ | ⟨hdx3, hax3, -⟩
  ·
    have hdx3' : s.regs.rdx.toBitVec =
        x.base + BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + n3) :=
      (hdx3 : s.regs.rdx.toBitVec = x.base +
        BitVec.ofNat 64 (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8)) +
        BitVec.ofNat 64 n3).trans (ofNat_add3 _ _ _)
    have hn3' : n3 ≤ (x.L.drop (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8))).length :=
      hn3
    have hJ3n := nat_in_line hLA hj hJ3l hn3' hno3
    have hb3 := in_bytes hLA hj hJ3n (show 8 ≤ 64 by omega)
    have r3 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (addr := s.regs.rdx.toBitVec)
      (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + n3) .W16
      (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx3'
    have hrd3 : X86WP.RdOK s.regs.rdx.toBitVec 2 :=
      rd_at_off hrL (o := off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + n3) (by omega)
        hLlt hdx3'
    xrun hk stops ["ps_lines__gen"]
    · refine exit_gen hgen ?_ ?_
      · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
      · simp only [LoopMem]; xent
    rename_i hc3
    have wE : Win (bytesU x.L) (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8) + n3) kEnd2 :=
      win_cmp (w := .W16) (n := 2) (by omega) rfl rfl hc3 (by decide)
    obtain ⟨wP4, hT, hlT⟩ := lb_num wP3 hl3 ⟨hv3, hn3, hno3, hp3⟩ wE
    xcut (.sep4 sI i bi sB v1 sN v2
      (bytesU ((x.L.drop (off x.ls j + ((lamPre sI bi).length + 8 + sB.length + 8 + sN.length + 8))).take n3)) v3)
    · refine ⟨LbF.same hF rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, wP4, hB, hN, hT, h8, hax3, ?_⟩
      rw [hlT]; exact hdx3'
    · exact hm
    all_goals omega
  ·
    have hdx3' : s.regs.rdx.toBitVec = PfNat.nilAddr := hdx3
    have r3 := rd_at (Q := LoopMem dc x R ra t q s.regs.rsp.toBitVec) (a := PfNat.nilAddr) (L := nilBytes)
      (addr := s.regs.rdx.toBitVec) 0 .W16 (by simp only [LoopMem]; xent) (by decide) (by rw [hdx3']; simp)
    have hrd3 : X86WP.RdOK s.regs.rdx.toBitVec 2 :=
      rd_at_off hrN (o := 0) (by omega) (by omega) (by rw [hdx3']; simp)
    have hne : wordOfBytes Width.W16 (List.take 2 (List.drop 0 nilBytes)) ≠ 32125#16 := by decide
    xrun hk stops ["ps_lines__gen"]
    refine exit_gen hgen ?_ ?_
    · exact LoopRegs.same hL0 rfl rfl rfl hdf ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
    · simp only [LoopMem]; xent

end ConLecheX86.F2.Prove.F1.PsLines
