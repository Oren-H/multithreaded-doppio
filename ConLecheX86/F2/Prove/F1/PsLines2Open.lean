import ConLecheX86.F2.Prove.F1.PsLines2Cuts
import ConLecheX86.F2.Prove.F1.PsLines2Read
import ConLecheX86.F2.Prove.F1.PsLines2Mem
import ConLecheX86.Prove.F1.PsLinesPi
import ConLecheX86.Prove.F1.PsLinesIe
import ConLecheX86.Prove.F1.PsLinesApp
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView}

theorem unpack64_wob (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    unpack64 (wordOfBytes .W64 [b0, b1, b2, b3, b4, b5, b6, b7]) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hb : ∀ k (hk : k < 8), byteAt (wordOfBytes .W64 [b0, b1, b2, b3, b4, b5, b6, b7]) k =
      ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk)).toNat := fun k hk => byteAt_wob rfl hk
  generalize wordOfBytes .W64 [b0, b1, b2, b3, b4, b5, b6, b7] = w at hb ⊢
  have key : ∀ k (hk : k < 8), w.extractLsb' (8 * k) 8 = [b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simpa using hk) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    rw [← hb k hk, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    rfl
  simp only [unpack64]
  have h0 := key 0 (by decide); have h1 := key 1 (by decide); have h2 := key 2 (by decide); have h3 := key 3 (by decide)
  have h4 := key 4 (by decide); have h5 := key 5 (by decide); have h6 := key 6 (by decide); have h7 := key 7 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- `},"ie":` and the digit behind it. -/
theorem ie_cells (r : BitVec 64) (d1 : BitVec 8) :
    (r ↦₆₄ ieW d1) = (r ↦ₛ [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8]) ∗ ((r + 7#64) ↦₈ d1) := by
  rw [pointsTo64_eq_pointsToBytes, ieW, unpack64_wob, ← pointsToBytes_singleton]
  exact pointsToBytes_append r [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8] [d1]

/-- `,"fn":` and the two digits behind it. -/
theorem fn_cells (r : BitVec 64) (d1 d2 : BitVec 8) :
    (r ↦₆₄ fnW d1 d2) = (r ↦ₛ [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8]) ∗ ((r + 6#64) ↦ₛ [d1, d2]) := by
  rw [pointsTo64_eq_pointsToBytes, fnW, unpack64_wob]
  exact pointsToBytes_append r [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8] [d1, d2]

/-- Two bytes as a word of 16 bits. -/
theorem two_word (a : BitVec 64) (d1 d2 : BitVec 8) : (a ↦ₛ [d1, d2]) = (a ↦₁₆ BitVec.ofNat 16 (d1.toNat + 256 * d2.toNat)) := by
  rw [pointsTo16_eq_pointsToBytes]
  congr 1
  have h1 := d1.isLt
  have h2 := d2.isLt
  simp only [unpack16, List.cons.injEq, and_true]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] <;> lia

/-- `,"fn":` and the two digits behind it as the word the code writes. -/
theorem fn_cells16 (r : BitVec 64) (d1 d2 : BitVec 8) :
    (r ↦₆₄ fnW d1 d2) = (r ↦ₛ [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8]) ∗ ((r + 6#64) ↦₁₆ BitVec.ofNat 16 (d1.toNat + 256 * d2.toNat)) := by
  rw [fn_cells, two_word]

theorem fn_none : (r : BitVec 64) → (r ↦₆₄ fnW 255#8 255#8) =
    (r ↦ₛ [0x2C#8, 0x22#8, 0x66#8, 0x6E#8, 0x22#8, 0x3A#8]) ∗ ((r + 6#64) ↦₁₆ 65535#16) := fun r => fn_cells16 r 255#8 255#8

/-- The reader's own memory does not say what the frame's locals hold. -/
theorem rdCells_loc (S : BitVec 64) (g : Rd) (fn ie : BitVec 64) (off w20 : BitVec 32) (cnt : BitVec 64) :
    RdCells S ⟨fn, ie, off, w20, cnt, g.kn, g.vn, g.km, g.vm, g.kl, g.vl, g.nimg, g.pimg, g.noff, g.last, g.pnam, g.lim, g.macc, g.mn, g.ml⟩ =
      RdCells S g := rfl

variable [XHost]

theorem rd_cur2 {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData}
    {q : PImg V (withTab W)} {g : Rd} {r : BitVec 64} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length) (o : Nat)
    (w : Width) (ho : o + w.bytes ≤ 64) {addr : BitVec 64} (haddr : addr = x.base + BitVec.ofNat 64 (off x.ls j + o)) :
    X86WP.MemRd (LoopMem dc x R ra t q g r).Satisfies addr w (wordOfBytes w ((x.L.drop (off x.ls j + o)).take w.bytes)) :=
  rd_at (off x.ls j + o) w (by simp only [LoopMem]; xent)
    (by have := in_bytes hLA hj (Nat.zero_le _) ho; lia) haddr

theorem rdok_cur2 {x : LsArgs V (withTab W)} {j : Nat} (hLA : LinesAt x.ls x.L) (hj : j < x.ls.length)
    (hrL : X86WP.RdOK x.base x.L.length) (o n : Nat) (ho : o + n ≤ 64) {addr : BitVec 64}
    (haddr : addr = x.base + BitVec.ofNat 64 (off x.ls j + o)) : X86WP.RdOK addr n :=
  X86WP.RdOK.within hrL (by
    have := in_bytes hLA hj (Nat.zero_le _) ho
    rw [haddr, off_toNat (by have := hLA.2.2.2; lia)]; lia)

omit [XHost] in
theorem sext_off {n : Nat} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    BitVec.signExtend 64 (BitVec.ofInt 32 ((n : Int) - 8)) = BitVec.ofNat 64 n - 8#64 := by
  have h : ∀ n : Nat, n < 10 → 3 ≤ n → BitVec.signExtend 64 (BitVec.ofInt 32 ((n : Int) - 8)) = BitVec.ofNat 64 n - 8#64 := by
    decide
  exact h n (by lia) h3

omit [XHost] in
/-- The kept first digit is the cell `15(%rsp)`. -/
theorem ie_cells8 (r : BitVec 64) (d1 : BitVec 8) : ((r + 8#64) ↦₆₄ ieW d1) =
    ((r + 8#64) ↦ₛ [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8]) ∗ ((r + 15#64) ↦₈ d1) := by
  rw [ie_cells, BitVec.add_assoc]; rfl

omit [XHost] in
/-- A window's byte `i` stands at `o + i`. -/
theorem win_byte {L : List (BitVec 8)} {o i : Nat} {c : List UInt8} (h : Win (bytesU L) o c) (hi : i < c.length)
    (hL : o + i < L.length) : L[o + i]'hL = (c[i]'hi).toBitVec := by
  unfold Win at h
  have e := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop, bytesU, List.getElem?_map,
    List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at e
  rw [← e]

omit [XHost] in
/-- One byte loaded is that byte. -/
theorem byte_of_w8 {L : List (BitVec 8)} {o : Nat} (ho : o < L.length) {b : BitVec 8}
    (h : wordOfBytes Width.W8 (List.take 1 (List.drop o L)) = b) : L[o]'ho = b := by
  rw [take1_of_lt ho] at h
  exact BitVec.eq_of_toNat_eq (by rw [← wob8_toNat, h])

/-- The bytes of line `j` from its byte `o` on. -/
def fldA (x : LsArgs V (withTab W)) (j o : Nat) : LineArgs :=
  ⟨x.base + BitVec.ofNat 64 (off x.ls j + o), x.L.drop (off x.ls j + o)⟩

/-- A run that ends at a cut of lower measure. -/
theorem runs_cut {ι : Type} {C : Cuts ι} {post : MachineState → Prop} {n : Nat} (i : ι) {l : String} (hl : C.lab i = l)
    {s : MachineData} (hpre : C.pre i s) (hmem : C.mem i s s.dmem) (hμ : C.meas i s < n) :
    Runs (Kraken.Labels.label! l) s (C.Tgt post n) :=
  Runs.done (Or.inr ⟨i, by simp only [Cuts.addr, hl], ⟨hpre, hmem⟩, hμ⟩)

/-- What `Fr` keeps is enough for the state between two lines. -/
theorem LoopRegs.fr {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (h : LoopRegs LG room dc x t k p q g s) (hf : ConLecheX86.Hand.Prove.F1.PsLinesCopy.Fr s s') :
    LoopRegs LG room dc x t k p q g s' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15⟩ := hf
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, b2, b3, b4⟩ := h
  exact ⟨⟨by rw [f2]; exact a1, by rw [f2]; exact a2, f12.trans a3, f13.trans a4, f14.trans a5, Kept.trans' a6 ⟨rfl, rfl, rfl, rfl⟩,
    by rw [f3]; exact a7, a8⟩, by rw [f1]; exact b2, by rw [f9, f10]; exact b3, by rw [f10, f11]; exact b4⟩

/-- The bytes of a field of the line in the loop's memory. -/
theorem rd_fld {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd}
    {j o : Nat} (r : BitVec 64) (i : Nat) (w : Width) (hi : i + w.bytes ≤ (fldA x j o).L.length) {addr : BitVec 64}
    (ha : addr = (fldA x j o).p + BitVec.ofNat 64 i) :
    X86WP.MemRd (SepProp.Satisfies (LoopMem dc x R ra t q g r)) addr w
      (wordOfBytes w (((fldA x j o).L.drop i).take w.bytes)) := by
  simp only [fldA] at hi ha ⊢
  have hl : off x.ls j + o + i + w.bytes ≤ x.L.length := by
    rw [List.length_drop] at hi
    cases w <;> simp only [Width.bytes] at hi ⊢ <;> lia
  rw [List.drop_drop]
  exact rd_at (off x.ls j + o + i) w (by simp only [LoopMem]; xent) hl
    (by rw [ha, BitVec.add_assoc, BitVec.ofNat_add_ofNat])

/-- A run from `ps_lines__gen` with the line's own state reaches `T`. -/
def GenH (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), LoopRegs LG room dc x t j p q g s →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__gen") s T

def DoneH (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (s : MachineData), LoopCore LG room dc x t j p q g s → s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j) → (j < x.ls.length → q.ids.xl ≤ q.ids.ne) →
    Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__done") s T

theorem LoopCore.setCnt {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (c : BitVec 64) : LoopCore LG room dc x t k p q { g with cnt := c } s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

theorem LoopCore.same {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp) :
    LoopCore LG room dc x t k p q g s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨by rw [hrsp]; exact a1, by rw [hrsp]; exact a2, h14.trans a3, h15.trans a4, hdf.trans a5, Kept.trans' a6 hk,
    by rw [hbp]; exact a7, a8⟩

/-- The state between two lines at a state whose `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8` to `r10` and flags changed. -/
theorem LoopRegs.same {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (h : LoopRegs LG room dc x t k p q g s) (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14)
    (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s') (hbp : s'.regs.rbp = s.regs.rbp)
    (hbx : s'.regs.rbx = s.regs.rbx) (h11 : s'.regs.r11 = s.regs.r11) (h12 : s'.regs.r12 = s.regs.r12)
    (h13 : s'.regs.r13 = s.regs.r13) : LoopRegs LG room dc x t k p q g s' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  exact ⟨a1.same hrsp h14 h15 hdf hk hbp, by rw [hbx]; exact a2, by rw [h11, h12]; exact a3, by rw [h12, h13]; exact a4⟩

end ConLecheX86.F2.Prove.F1.PsLines2
