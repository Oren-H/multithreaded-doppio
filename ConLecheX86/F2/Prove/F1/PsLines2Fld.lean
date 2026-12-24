import ConLecheX86.F2.Prove.F1.PsLines2Masks
import ConLecheX86.F2.Prove.F1.PsLines2MaskMem
import ConLecheX86.F2.Prove.F1.PsLines2Lam
import ConLecheX86.F2.Prove.F1.PsLines2TabMem

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length isDigit_of_mem_digitsN)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-- The window that ends at a number's last digit is not the word 0. -/
theorem NumAt.win_ne {L : List (BitVec 8)} {o n v : Nat} (h : NumAt (L.drop o) n v) (h8 : 8 ≤ o + n) (hL : o + n ≤ L.length) :
    win L (o + n - 8) ≠ 0#64 := by
  intro h0
  have hb := byteAt_win (L := L) (i := o + n - 8) (k := 7) (by decide) (by omega)
  rw [h0] at hb
  have hp := h.pos
  have hz : L[o + n - 8 + 7]'(by omega) = 0#8 := by
    apply BitVec.eq_of_toNat_eq; rw [← hb]; decide
  have hmem : UInt8.ofBitVec (L[o + n - 8 + 7]'(by omega)) ∈ digitsN n v := by
    rw [← h.bytes, bytesU]
    refine List.mem_map_of_mem ?_
    rw [List.mem_iff_getElem]
    refine ⟨n - 1, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hd := isDigit_of_mem_digitsN hmem
  rw [hz] at hd
  exact absurd hd.1 (by decide)

theorem NumAt.le {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) : n ≤ L.length := by
  have h := congrArg List.length h.bytes
  rw [digitsN_length, bytesU_length, List.length_take] at h; omega

/-- A number's text put into its table. -/
theorem RdSt.putNum {LG : LGT} {p : PState} {m : IdImg} {g : Rd} (h : RdSt LG p m g)
    {w : BitVec 64} {v n k : BitVec 32} (h0 : w ≠ 0#64) (hg : NumMk p m w v n k) (hl : g.lim ≠ 0#64) :
    RdSt LG p m { g with kn := g.kn.set (slot 12 w) w, vn := (g.vn.set (2 * slot 12 w) v).set (2 * slot 12 w + 1) n, mn := g.mn.set (slot 12 w) k } :=
  ⟨h.name, h.pnam, h.num.put (by decide) h0 hg, h.nam, h.lst, h.lim, fun e => absurd e hl⟩

variable {V : Tables2} {W : RestView} [XHost]

/-- The state inside line `j` (between the calls) when its first bytes are `P`. -/
structure Ln (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W))
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (P : List UInt8) (s : MachineData) (tk : Nat := 0) : Prop where
  regs : LoopRegs LG room dc x t j p q g s
  lt : j < x.ls.length
  win : Win (bytesU x.L) (off x.ls j) P
  nlf : (10 : UInt8) ∉ P
  r10 : s.regs.r10.toBitVec = g.off.signExtend 64
  cnt : LoopCnt x j q g tk

section
variable {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
  {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {s : MachineData} {tk : Nat}

theorem Ln.same (h : Ln LG room dc x t j p q g P s tk) {s' : MachineData} (hrsp : s'.regs.rsp = s.regs.rsp := by rfl)
    (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) (hdf : s'.df = s.df := by rfl)
    (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl) (hbx : s'.regs.rbx = s.regs.rbx := by rfl)
    (h11 : s'.regs.r11 = s.regs.r11 := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl) (h13 : s'.regs.r13 = s.regs.r13 := by rfl)
    (h10 : s'.regs.r10 = s.regs.r10 := by rfl) : Ln LG room dc x t j p q g P s' tk :=
  ⟨h.regs.same hrsp h14 h15 hdf hk hbp hbx h11 h12 h13, h.lt, h.win, h.nlf, by rw [h10]; exact h.r10, h.cnt⟩

theorem Ln.fr (h : Ln LG room dc x t j p q g P s tk) {s' : MachineData} (hf : ConLecheX86.Hand.Prove.F1.PsLinesCopy.Fr s s') :
    Ln LG room dc x t j p q g P s' tk :=
  ⟨h.regs.fr hf, h.lt, h.win, h.nlf, by obtain ⟨-, -, -, -, -, -, -, f8, -⟩ := hf; rw [f8]; exact h.r10, h.cnt⟩

theorem Ln.app (h : Ln LG room dc x t j p q g P s tk) {c : List UInt8} (hw : Win (bytesU x.L) (off x.ls j + P.length) c)
    (hc : (10 : UInt8) ∉ c) : Ln LG room dc x t j p q g (P ++ c) s tk :=
  ⟨h.regs, h.lt, win_app' h.win hw rfl, by simp only [List.mem_append, not_or]; exact ⟨h.nlf, hc⟩, h.r10, h.cnt⟩

theorem Ln.lines (h : Ln LG room dc x t j p q g P s tk) : LinesAt x.ls x.L := h.regs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Ln.rdL (h : Ln LG room dc x t j p q g P s tk) : X86WP.RdOK x.base x.L.length := h.regs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ln.le (h : Ln LG room dc x t j p q g P s tk) : P.length ≤ (x.ls[j]'h.lt).length := win_prefix h.lines h.lt h.nlf h.win

theorem Ln.inb (h : Ln LG room dc x t j p q g P s tk) {c : Nat} (hc : c ≤ 64) : off x.ls j + P.length + c ≤ x.L.length :=
  in_bytes h.lines h.lt h.le hc

/-- The bytes behind `P` in the loop's memory. -/
theorem Ln.rd (h : Ln LG room dc x t j p q g P s tk) {R : SepProp} {ra : Int64} {g' : Rd} (r : BitVec 64) (i : Nat) (w : Width)
    (hi : i + w.bytes ≤ 64) {addr : BitVec 64} (ha : addr = x.base + BitVec.ofNat 64 (off x.ls j + P.length + i)) :
    X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g' r)) addr w
      (wordOfBytes w ((x.L.drop (off x.ls j + P.length + i)).take w.bytes)) :=
  rd_at (off x.ls j + P.length + i) w (by simp only [LoopMem]; xent) (by have := h.inb hi; omega) ha

theorem Ln.rdok (h : Ln LG room dc x t j p q g P s tk) (i n : Nat) (hi : i + n ≤ 64) {addr : BitVec 64}
    (ha : addr = x.base + BitVec.ofNat 64 (off x.ls j + P.length + i)) : X86WP.RdOK addr n :=
  rd_at_off h.rdL (o := off x.ls j + P.length + i) (by have := h.inb hi; omega) h.lines.2.2.2 ha

/-- A number read behind `P`: the longer prefix, the number's text. -/
theorem Ln.num (h : Ln LG room dc x t j p q g P s tk) {n v : Nat} (hN : NumAt (x.L.drop (off x.ls j + P.length)) n v) (h19 : n ≤ 19) :
    ∃ sX : List UInt8, sX.length = n ∧ NumTx sX v ∧ Ln LG room dc x t j p q g (P ++ sX) s tk :=
  ⟨_, bytesU_take_length hN.le, hN.text hN.le h19, h.app (win_lend hN.le) (hN.text hN.le h19).1⟩

/-- The reader's own memory may change where the ids' images stay. -/
theorem Ln.setRd (h : Ln LG room dc x t j p q g P s tk) {g' : Rd} (hst : RdSt LG p q.ids g') (hie : g'.ie = g.ie) (hfn : g'.fn = g.fn)
    (hoff : g'.off = g.off) (hc : g'.cnt = g.cnt) : Ln LG room dc x t j p q g' P s tk := by
  obtain ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, -⟩, hb, hr, hP⟩, k2, k3, k4, k5, k6⟩ := h
  exact ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7.trans hie.symm, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hst⟩, hb, hr,
    by rw [hie, hfn, hoff]; exact hP⟩, k2, k3, k4, by rw [hoff]; exact k5, by show CntOK _ _ _ _ _ _ _ g'.cnt tk; rw [hc]; exact k6⟩

/-- The line's word of the level names' masks holds anything for all that is said of the line. -/
theorem Ln.setAcc (h : Ln LG room dc x t j p q g P s tk) (a : BitVec 32) : Ln LG room dc x t j p q { g with macc := a } P s tk :=
  ⟨h.regs.setAcc a, h.lt, h.win, h.nlf, h.r10, h.cnt⟩

/-- The field at `P`'s end, as the number reader takes it. -/
theorem Ln.fld (h : Ln LG room dc x t j p q g P s tk) :
    LineInv (fldA x j P.length).L ∧ X86WP.RdOK (fldA x j P.length).p (fldA x j P.length).L.length :=
  ⟨lineInv_in h.lines h.lt h.le, ConLecheX86.Prove.F1.PsLines.rd_sub h.rdL (by have := h.inb (c := 0) (by omega); omega) h.lines.2.2.2⟩

end

/-! ## The fields of a binder line -/

/-- The head of a lambda line whose own id is the next one. -/
def HdLam (p : PState) (P : List UInt8) (bi : BinderInfoRec) : Prop := ∃ sI, P = lamPre sI bi ∧ NumTx sI p.exprs.size

/-- `P` is the line up to the end of the body's id `v1`. -/
def BodyOK (Hd : List UInt8 → BinderInfoRec → Prop) (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) : Prop :=
  ∃ P0 sB, Hd P0 bi ∧ P = P0 ++ kBody.drop 1 ++ sB ∧ NumTx sB v1

/-- `P` is the line up to `,"type":`. -/
def NameOK (Hd : List UInt8 → BinderInfoRec → Prop) (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) : Prop :=
  ∃ P1 sN v2, BodyOK Hd P1 bi v1 ∧ P = P1 ++ kName ++ sN ++ kType ∧ NumTx sN v2

/-- `P` is the line up to the end of the type's id `v3`. -/
def TypeOK (Hd : List UInt8 → BinderInfoRec → Prop) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) : Prop :=
  ∃ P2 sT, NameOK Hd P2 bi v1 ∧ P = P2 ++ sT ∧ NumTx sT v3

def TyH (l : String) (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (T : MachineState → Prop) : Prop :=
  ∀ (P : List UInt8) (bi : BinderInfoRec) (v1 : Nat) (km : BitVec 32) (s : MachineData), Ln LG room dc x t j p q { g with macc := km } P s tk → NameOK Hd P bi v1 →
    v1 < p.exprs.size → MCov q.ids p.st km (exAt q.ids v1).toNat → s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 →
    s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) →
    Satisfies (LoopMem dc x R ra t q { g with macc := km } s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! l) s T

/-- `}}` and the line's end. -/
abbrev kEndL : List UInt8 := kEnd2 ++ [0x0A]

def LamEndH (Hd : List UInt8 → BinderInfoRec → Prop) (LG : LGT) (room : Room) (dc : Nat)
    (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W))
    (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) (s : MachineData), Ln LG room dc x t j p q g P s tk → TypeOK Hd P bi v1 v3 →
    v1 < p.exprs.size → v3 < p.exprs.size → MCov q.ids p.st g.macc (exAt q.ids v1).toNat → MCov q.ids p.st g.macc (exAt q.ids v3).toNat → s.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 →
    s.regs.rdi.toBitVec = (exAt q.ids v3).setWidth 64 → s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length) →
    Win (bytesU x.L) (off x.ls j + P.length) kEndL →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__lam_end") s T

end ConLecheX86.F2.Prove.F1.PsLines2
