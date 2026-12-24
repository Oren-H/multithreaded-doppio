import ConLecheX86.F2.Prove.F1.PsLines2ListM
import ConLecheX86.F2.Prove.F1.PsLines2Masks
import ConLecheX86.F2.Prove.F1.PsLines2NmTables
import ConLecheX86.F2.Prove.F1.PsLines2Cnt
import ConLecheX86.F2.Prove.F1.PaConst

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_sub adr)
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (HitN)
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)
open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf lmask)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

/-! ## The list's text -/

/-- What stands behind the bracket when the levels `us` are read and one more is due: nothing, or their text and a comma. -/
def UsHead (us : List Nat) (s : List UInt8) : Prop :=
  (us = [] ∧ s = []) ∨ (us ≠ [] ∧ ∃ s0, UsText s0 us ∧ s = s0 ++ [0x2C])

theorem UsHead.nil : UsHead [] [] := .inl ⟨rfl, rfl⟩

/-- One more level. -/
theorem UsHead.num {us : List Nat} {s t : List UInt8} {v : Nat} (h : UsHead us s) (hv : NumberText t (v : Int)) :
    UsText (s ++ t) (us ++ [v]) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, s0, h0, rfl⟩
  · exact .one hv
  · have := h0.snoc hne hv
    simpa using this

theorem UsHead.comma {us : List Nat} {s : List UInt8} (h : UsText s us) (hne : us ≠ []) : UsHead us (s ++ [0x2C]) :=
  .inr ⟨hne, s, h, rfl⟩

/-- No line feed in a list's text. -/
theorem usText_no_lf {s : List UInt8} {us : List Nat} (h : UsText s us) : (10 : UInt8) ∉ s := by
  induction h with
  | nil => simp
  | one hs => exact ConLecheX86.Prove.F1.PsLines.nlf_num_lb hs
  | cons hs _ ih =>
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨ConLecheX86.Prove.F1.PsLines.nlf_num_lb hs, by decide, ih⟩

/-- The handle the map of levels holds at an id. -/
abbrev lvAt (m : IdImg) (i : Nat) : BitVec 32 := m.lv.cells.getD i 0#32

/-- The text up to the list's bracket. -/
abbrev cPre (sN : List UInt8) : List UInt8 := kConst ++ sN ++ kUs

theorem lineStep_expr {room : Room} {p : PState} {l : List UInt8} {i : Nat} {r : ExprRec}
    (h : ConLeche.Frontend.lineRecord l = some (.expr i r)) : lineStep room p l = exprEntryF2 p i r := by
  simp only [lineStep, h]
  rfl

/-! ## The reader's memory with the buffer as a list -/

/-- The reader's own memory without the buffer of levels. -/
def RdB (S : BitVec 64) (g : Rd) : SepProp :=
  ((S + 2097152#64) ↦₆₄* g.kn) ∗ (X86WP.Heap.pointsToWords32 (S + 2129920#64) g.vn) ∗
    ((S + 2162688#64) ↦₆₄* g.km) ∗ (X86WP.Heap.pointsToWords32 (S + 2195456#64) g.vm) ∗
    ((S + 2359296#64) ↦₆₄* g.kl) ∗ (X86WP.Heap.pointsToWords32 (S + 2392064#64) g.vl) ∗
    ((S + 2424832#64) ↦₆₄ g.nimg) ∗ ((S + 2424840#64) ↦₆₄ g.pimg) ∗ ((S + 2424848#64) ↦₃₂ g.noff) ∗
    ((S + 2424852#64) ↦₃₂ g.last) ∗ ((S + 2424856#64) ↦₃₂ g.pnam) ∗ memRegion (S + 2424860#64) 28 ∗
    ((S + 2424888#64) ↦₆₄ g.lim) ∗ MkCells S g.macc g.mn g.ml

theorem rdCells_buf (S : BitVec 64) (g : Rd) : RdCells S g = (memRegion (S + 2424896#64) 128 ∗ RdB S g) := by
  unfold RdCells RdB
  generalize memRegion (S + 2424896#64) 128 = B
  generalize memRegion (S + 2424860#64) 28 = C
  generalize MkCells S g.macc g.mn g.ml = D
  ac_rfl

variable {V : Tables2} {W : RestView} [XHost]

/-- The loop's memory with the buffer of levels holding the words `ws`. -/
def LoopMemB (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W)) (g : Rd)
    (ws : List (BitVec 32)) (r : BitVec 64) : SepProp :=
  X86WP.Heap.pointsToWords32 (t.regs.r14.toBitVec + 2424896#64) ws ∗ RdB t.regs.r14.toBitVec g ∗ LoopF dc x R ra t q g r

theorem loopMem_buf (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W))
    (g : Rd) (r : BitVec 64) : LoopMem dc x R ra t q g r =
      (memRegion (t.regs.r14.toBitVec + 2424896#64) 128 ∗ RdB t.regs.r14.toBitVec g ∗ LoopF dc x R ra t q g r) := by
  rw [loopMem_rd, rdCells_buf, SepProp.sepConj_assoc]

/-- The buffer closed. -/
theorem loopMemB_out {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)}
    {g : Rd} {r : BitVec 64} {ws : List (BitVec 32)} (hl : ws.length = 32) :
    LoopMemB dc x R ra t q g ws r ⊢ LoopMem dc x R ra t q g r := by
  rw [loopMem_buf]
  have h := words32_reg ws (t.regs.r14.toBitVec + 2424896#64) (by omega)
  rw [hl] at h
  exact sepConj_mono_left h

/-! ## The ghost's words that say nothing -/

theorem LoopCore.scr {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (w : BitVec 32) (c : BitVec 64) :
    LoopCore LG room dc x t k p q { g with w20 := w, cnt := c } s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

theorem LoopRegs.scr {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopRegs LG room dc x t k p q g s) (w : BitVec 32) : LoopRegs LG room dc x t k p q { g with w20 := w } s :=
  ⟨h.1.scr w g.cnt, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Another reading of the table of level lists. -/
theorem LoopCore.lg {LG LG' : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (hg : ∀ t v n k, LG p q.ids.tab t v n k → LG' p q.ids.tab t v n k) : LoopCore LG' room dc x t k p q g s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono hg, h20.lim, h20.bare⟩⟩

/-- The table of level lists with one more text. -/
theorem LoopCore.put {LG : LGT} {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (hl : g.lim ≠ 0#64) {kl : List (BitVec 64)} {vl ml : List (BitVec 32)}
    (ht : MTab (LG p q.ids.tab) 10 kl vl ml) : LoopCore LG room dc x t k p q { g with kl := kl, vl := vl, ml := ml } s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, ht, h20.lim, fun h0 => absurd h0 hl⟩⟩

omit [XHost] in
/-- A number of at most 19 digits. -/
theorem numAt_len19 {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hv : v < 10 ^ 19) : n ≤ 19 := by
  rcases h.lead with h1 | h1
  · omega
  · have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 (Nat.lt_of_le_of_lt h1 hv)
    omega

/-! ## The line's own id by its image -/

omit [XHost] in
/-- The text `},"ie":` with the kept first digit, met at `o`. -/
theorem ie_win {L : List (BitVec 8)} {o : Nat} {d1 : BitVec 8} (hL : o + 8 ≤ L.length) (h : win L o = ieW d1) :
    Win (bytesU L) o kIe ∧ L[o + 7]'(by omega) = d1 := by
  have h1 : win L o = wordOfBytes .W64 [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8, d1] := h
  have e : (L.drop o).take 8 = [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8, d1] := wob_inj (by simp; omega) rfl h1
  constructor
  · unfold Win
    have h2 := congrArg (fun l => (bytesU l).take 7) e
    simp only [bytesU, ← List.map_take, List.take_take] at h2 ⊢
    rw [← List.map_drop, ← List.map_take]
    simpa [kIe] using h2
  · have h2 := congrArg (fun l => l[7]?) e
    simp only [List.getElem?_take, List.getElem?_drop] at h2
    rw [List.getElem?_eq_getElem (by omega)] at h2
    simpa using h2

/-- **The three compares at a constant line's end**: `},"ie":` with the due id, a brace and the line feed. `P` is the line up to the list's
closing bracket. -/
theorem own_line {x : LsArgs V (withTab W)} {j J : Nat} {P : List UInt8} (wK : Pre x j J P) (hLA : LinesAt x.ls x.L)
    (hj : j < x.ls.length) {N n : Nat} {r12 r13 : BitVec 64} {ie : BitVec 64} {d1 : BitVec 8} (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hie : ie = ieW d1)
    (hsound : ∀ (L : List (BitVec 8)) (o : Nat) (_ : 5 ≤ o) (hL : o + 9 ≤ L.length),
        L[o - 1]'(by omega) = 0x3A#8 → L[o]'(by omega) = d1 →
          (win L (o + n - 8) = r13 → HitN (L.drop o) n N) ∧ (win L (o + n - 8) = r12 → 1 ≤ N ∧ HitN (L.drop o) n (N - 1)))
    (c1 : win x.L (off x.ls j + J) = ie) (c2 : win x.L (off x.ls j + J + (7 + n - 8)) = r13)
    (c3 : wordOfBytes .W16 ((x.L.drop (off x.ls j + J + (7 + n))).take 2) = 2685#16) :
    ∃ sI : List UInt8, NumberText sI (N : Int) ∧ x.ls[j] = P ++ kIe ++ sI ++ kEnd1 ∧ N < 2 ^ 32 ∧
      off x.ls (j + 1) = off x.ls j + J + (7 + n + 2) := by
  have hrm := wK.room hLA hj
  obtain ⟨w1, hd⟩ := ie_win (by omega) (c1.trans hie)
  have g1 := wK.add w1 (by decide)
  have hcol : x.L[off x.ls j + J + 7 - 1]'(by omega) = 0x3A#8 := win_byte (i := 6) w1 (by decide) (by omega)
  have hhit := (hsound x.L (off x.ls j + J + 7) (by omega) (by omega) hcol hd).1 (by
    rw [show off x.ls j + J + 7 + n - 8 = off x.ls j + J + (7 + n - 8) by omega]; exact c2)
  have hNlt : N < 10 ^ 9 := Nat.lt_of_lt_of_le hhit.2.2.2.2 (Nat.pow_le_pow_right (by decide) hn9)
  obtain ⟨sI, g2, hl, hsI⟩ := Pre.num (J := J + kIe.length) g1 (n := n) (v := N)
    (by rw [show off x.ls j + (J + kIe.length) = off x.ls j + J + 7 by simp only [kIe, List.length_cons, List.length_nil]; omega]; exact hhit.numAt)
    (by simp only [kIe, List.length_cons, List.length_nil]; omega)
  have hk7 : kIe.length = 7 := rfl
  have w3 : Win (bytesU x.L) (off x.ls j + J + (7 + n)) [0x7D, 0x0A] := win_cmp (w := .W16) (n := 2) (by omega) rfl rfl c3 (by decide)
  have w4 := win_sub w3 0 [0x7D] (by decide) (by decide)
  have w5 := win_sub w3 1 [0x0A] (by decide) (by decide)
  have g3 := g2.add (c := kEnd1) (by
    rw [show off x.ls j + (J + kIe.length + n) = off x.ls j + J + (7 + n) + 0 by omega]; exact w4) (by decide)
  obtain ⟨h1, h2⟩ := g3.line hLA hj (by
    rw [show off x.ls j + (J + kIe.length + n + kEnd1.length) = off x.ls j + J + (7 + n) + 1 by
      simp only [kEnd1, List.length_cons, List.length_nil]; omega]; exact w5)
  refine ⟨sI, hsI, h1, by omega, ?_⟩
  rw [h2]; simp only [kEnd1, List.length_cons, List.length_nil]; omega

omit [XHost] in
/-- The address of the window of the due id's last digits, `o` bytes behind `r`. -/
theorem own_adr {b r r10 : BitVec 64} {m n o : Nat} (hr : r = b + BitVec.ofNat 64 m) (h10 : r10 = BitVec.ofNat 64 n - 8#64) (ho : 8 ≤ o + n) :
    r + r10 + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (m + (o + n - 8)) := by
  have h : BitVec.ofNat 64 (m + (o + n - 8)) + 8#64 = BitVec.ofNat 64 m + BitVec.ofNat 64 n + BitVec.ofNat 64 o := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 1; omega
  rw [hr, h10, BitVec.eq_sub_iff_add_eq.2 h]
  simp only [BitVec.sub_eq_add_neg]
  ac_rfl

/-! ## The cut table -/

/-- What is known of line `j` when it is read to its end as `const n us`, and of its level list `l` in the store `st1` with its image. -/
structure CstL (room : Room) (x : LsArgs V (withTab W)) (S : BitVec 64) (j : Nat) (p : PState) (q : PImg V (withTab W)) (n : Nat) (us : List Nat)
    (l : Handle) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) : Prop where
  step : ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.const n us)
  size : p.exprs.size < 2 ^ 32
  name : n < p.names.size
  lvs : ∀ u ∈ us, u < p.levels.size
  list : p.st.internLsC2 (lvHs p us) = some (l, st1)
  ext : Store.Ext p.st st1
  dec : ∃ lus, st1.decodeLs l = some lus
  lt : l < 2 ^ 32
  img : StoreImgOK2 st1 img1
  vok : V.ok st1 img1 vi1
  vacc : V.acc S vi1
  grow : Grow2 q.img img1

/-- What the line counter says while line `j` waits for its constant: as at the line's begin; and while it is positive no list was made and the
line is short. -/
structure CstCnt (x : LsArgs V (withTab W)) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (st1 : Store) (img1 : StoreImg2) :
    Prop where
  cnt : LoopCnt x j q g
  low : ∀ hj : j < x.ls.length, 12 ≤ (x.ls[j]).length + 1
  pos : 0 < g.cnt.toInt → st1 = p.st ∧ img1 = q.img ∧ ∀ hj : j < x.ls.length, (x.ls[j]).length + 1 ≤ 192

inductive CCut (V : Tables2) where
  | cst
  | nval
  | hit (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (l : Handle) (km : BitVec 32)
  | miss (J : Nat) (sN : List UInt8) (n : Nat)
  | next (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32)
  | lval (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32)
  | lacc (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32) (J' : Nat) (sV : List UInt8) (v : Nat) (kv : BitVec 32)
  | lend (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32)
  | mk (g : Rd) (n : Nat) (us : List Nat) (l : Handle) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img)

/-- What holds inside the constant line `j`. -/
def CsIn (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd)
    (s : MachineData) : Prop :=
  LoopRegs lgMask room dc x t j p q g s ∧ j < x.ls.length ∧ s.regs.r10.toBitVec = g.off.signExtend 64

def InList (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd)
    (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (ws : List (BitVec 32)) (km : BitVec 32) (s : MachineData) : Prop :=
  CsIn room dc x t j p q { g0 with w20 := nmAt q.ids n, macc := km } s ∧ Pre x j J (cPre sN ++ sU) ∧ NumberText sN (n : Int) ∧ n < p.names.size ∧
    s.regs.r8.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (cPre sN).length) ∧
    s.regs.r9.toBitVec = BitVec.ofNat 64 (slot 10 (win x.L (off x.ls j + (cPre sN).length))) ∧
    (∀ u ∈ us, u < p.levels.size) ∧ s.regs.rsi.toBitVec = BitVec.ofNat 64 us.length ∧ us.length ≤ 32 ∧ ws.length = 32 ∧
    ws.take us.length = us.map (lvAt q.ids) ∧ ∀ u ∈ us, Covers q.ids.tab km (NamesOf p.st (lvAt q.ids u).toNat)

/-- The cut table of the constant line `j`. -/
def ccuts (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) : Cuts (CCut V) where
  lab
    | .cst => "ps_lines__cst"
    | .nval => "ps_lines__cn_rd_val"
    | .hit .. => "ps_lines__cl_hit"
    | .miss .. => "ps_lines__cl_miss"
    | .next .. => "ps_lines__cl_next"
    | .lval .. => "ps_lines__cl_rd_val"
    | .lacc .. => "ps_lines__lmask13"
    | .lend .. => "ps_lines__cl_end"
    | .mk .. => "ps_lines__cst_mk"
  pre
    | .cst => fun s => LoopRegs lgMask room dc x t j p q g0 s ∧ j < x.ls.length ∧ (D x j).take 8 = cstHead ∧ LoopCnt x j q g0
    | .nval => fun s => CsIn room dc x t j p q g0 s ∧ Pre x j 17 kConst ∧ NumRes (fldA x j 17) s.regs.rax.toBitVec s.regs.rdx.toBitVec ∧
        LoopCnt x j q g0
    | .hit J sN sU n us l km => fun s => CsIn room dc x t j p q { g0 with macc := km } s ∧ Covers q.ids.tab km (NamesOf p.st l) ∧ Pre x j J (cPre sN ++ sU ++ [0x5D]) ∧ NumberText sN (n : Int) ∧
        n < p.names.size ∧ UsText sU us ∧ (∀ u ∈ us, u < p.levels.size) ∧ p.st.internLsC2 (lvHs p us) = some (l, p.st) ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧ s.regs.r8.toBitVec = (nmAt q.ids n).setWidth 64 ∧
        s.regs.rsi.toBitVec.toNat = l ∧ LoopCnt x j q g0 ∧ J ≤ 51
    | .miss J sN n => fun s => CsIn room dc x t j p q g0 s ∧ Pre x j J (cPre sN) ∧ NumberText sN (n : Int) ∧ n < p.names.size ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J) ∧ s.regs.r8.toBitVec = (nmAt q.ids n).setWidth 64 ∧
        s.regs.r9.toBitVec = BitVec.ofNat 64 (slot 10 (win x.L (off x.ls j + J)))
    | .next J sN sU n us ws km => fun s => InList room dc x t j p q g0 J sN sU n us ws km s ∧ UsHead us sU ∧ us.length < 32 ∧
        s.regs.rdi.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J)
    | .lval J sN sU n us ws km => fun s => InList room dc x t j p q g0 J sN sU n us ws km s ∧ UsHead us sU ∧ us.length < 32 ∧
        NumRes (fldA x j J) s.regs.rax.toBitVec s.regs.rdx.toBitVec
    | .lacc J sN sU n us ws km J' sV v kv => fun s => InList room dc x t j p q g0 J sN sU n us ws km s ∧ us.length < 32 ∧
        Pre x j J' (cPre sN ++ (sU ++ sV)) ∧ UsText (sU ++ sV) (us ++ [v]) ∧ s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J') ∧ v < p.levels.size ∧
        s.regs.rax.toBitVec = BitVec.ofNat 64 v ∧ s.regs.rcx.toBitVec = q.ids.lv.base ∧ s.regs.rdi.toBitVec = kv.setWidth 64 ∧
        Covers q.ids.tab kv (NamesOf p.st (lvAt q.ids v).toNat)
    | .lend J sN sU n us ws km => fun s => InList room dc x t j p q g0 J sN (sU ++ [0x5D]) n us ws km s ∧ UsText sU us ∧
        s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + J)
    | .mk g n us l st1 img1 vi1 => fun s => LoopCore (fun _ => lgMask { p with st := st1 }) room dc x t j p q g s ∧ Covers q.ids.tab g.macc (NamesOf st1 l) ∧ j < x.ls.length ∧
        CstL room x t.regs.r14.toBitVec j p q n us l st1 img1 vi1 ∧ MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn ∧
        s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) ∧ s.regs.rdi.toBitVec = (nmAt q.ids n).setWidth 64 ∧
        s.regs.rsi.toBitVec.toNat = l ∧ CstCnt x j p q g st1 img1
  mem
    | .cst | .nval | .miss .. => fun s => Satisfies (LoopMem dc x R ra t q g0 s.regs.rsp.toBitVec)
    | .hit _ _ _ _ _ _ km => fun s => Satisfies (LoopMem dc x R ra t q { g0 with macc := km } s.regs.rsp.toBitVec)
    | .next _ _ _ n _ ws km | .lval _ _ _ n _ ws km | .lacc _ _ _ n _ ws km .. | .lend _ _ _ n _ ws km =>
        fun s => Satisfies (LoopMemB dc x R ra t q { g0 with w20 := nmAt q.ids n, macc := km } ws s.regs.rsp.toBitVec)
    | .mk g _ _ _ _ img1 vi1 => fun s => Satisfies (LoopMem dc x R ra t { q with img := img1, vi := vi1 } g s.regs.rsp.toBitVec)
  meas
    | .cst => fun _ => 270
    | .nval => fun _ => 260
    | .hit .. => fun _ => 10
    | .miss .. => fun _ => 250
    | .next _ _ _ _ us _ _ => fun _ => 100 + 3 * (32 - us.length) + 2
    | .lval _ _ _ _ us _ _ => fun _ => 100 + 3 * (32 - us.length) + 1
    | .lacc _ _ _ _ us .. => fun _ => 100 + 3 * (32 - us.length)
    | .lend .. => fun _ => 20
    | .mk .. => fun _ => 5

/-- A run from `ps_lines__made` reaches `T`; the table of level lists speaks of the state behind the line. -/
def MadeC (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData),
    LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → lgMask p' T t v n k) room dc x t j p q g s →
    MadeOK room x t.regs.r14.toBitVec j p q e h p' q' → MCov q.ids p'.st g.macc h →
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → s.regs.rax.toBitVec.toNat = h →
    MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
    CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (g.cnt - 3#64) →
    Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__made") s T

def EndC (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), GiveUpAt t a s → Satisfies (anyHeap ∗ R) s.dmem → Runs a s T

/-- Inside a constant line at a state whose scratch registers but `r10` changed. -/
theorem CsIn.same {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}
    {g : Rd} {s s' : MachineData} (h : CsIn room dc x t j p q g s) (hrsp : s'.regs.rsp = s.regs.rsp := by rfl)
    (h14 : s'.regs.r14 = s.regs.r14 := by rfl) (h15 : s'.regs.r15 = s.regs.r15 := by rfl) (hdf : s'.df = s.df := by rfl)
    (hk : Kept s s' := by exact ⟨rfl, rfl, rfl, rfl⟩) (hbp : s'.regs.rbp = s.regs.rbp := by rfl)
    (hbx : s'.regs.rbx = s.regs.rbx := by rfl) (h11 : s'.regs.r11 = s.regs.r11 := by rfl) (h12 : s'.regs.r12 = s.regs.r12 := by rfl)
    (h13 : s'.regs.r13 = s.regs.r13 := by rfl) (h10 : s'.regs.r10 = s.regs.r10 := by rfl) : CsIn room dc x t j p q g s' :=
  ⟨h.1.same hrsp h14 h15 hdf hk hbp hbx h11 h12 h13, h.2.1, by rw [h10]; exact h.2.2⟩

theorem CsIn.fr {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}
    {g : Rd} {s s' : MachineData} (h : CsIn room dc x t j p q g s) (hf : ConLecheX86.Hand.Prove.F1.PsLinesCopy.Fr s s') :
    CsIn room dc x t j p q g s' :=
  ⟨h.1.fr hf, h.2.1, by rw [hf.2.2.2.2.2.2.2.1]; exact h.2.2⟩

theorem CsIn.scr {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData} {j : Nat} {p : PState} {q : PImg V (withTab W)}
    {g : Rd} {s : MachineData} (h : CsIn room dc x t j p q g s) (w : BitVec 32) : CsIn room dc x t j p q { g with w20 := w } s :=
  ⟨h.1.scr w, h.2.1, h.2.2⟩

end ConLecheX86.F2.Prove.F1.PsLines2
