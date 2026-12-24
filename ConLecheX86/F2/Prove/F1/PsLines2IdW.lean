import ConLecheX86.F2.Prove.F1.PsLines2LineH

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem ofNat_sub8 {b : BitVec 64} {K : Nat} (h : 8 ≤ K) : b + BitVec.ofNat 64 K - 8#64 = b + BitVec.ofNat 64 (K - 8) := by
  obtain ⟨c, rfl⟩ : ∃ c, K = c + 8 := ⟨K - 8, by omega⟩
  rw [Nat.add_sub_cancel, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _

omit [XHost] in
theorem off_of (n : Nat) (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by
  have h : ∀ n : Nat, n < 10 → 3 ≤ n → BitVec.setWidth 32 (BitVec.ofNat 64 n - 8#64) = BitVec.ofInt 32 ((n : Int) - 8) := by decide
  exact h n (by omega) h3

omit [XHost] in
theorem word16_two {L : List (BitVec 8)} {o : Nat} (h : o + 1 < L.length) :
    wordOfBytes Width.W16 (List.take 2 (List.drop o L)) =
      BitVec.ofNat 16 ((L[o]'(by omega)).toNat + 256 * (L[o + 1]'h).toNat) := by
  have e : List.take 2 (List.drop o L) = [L[o]'(by omega), L[o + 1]'h] := by
    rw [List.drop_eq_getElem_cons (by omega : o < L.length), List.take_succ_cons, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero]
  have hu : bytesW .W16 (BitVec.ofNat 16 ((L[o]'(by omega)).toNat + 256 * (L[o + 1]'h).toNat)) = [L[o]'(by omega), L[o + 1]'h] := by
    rw [bytesW_W16]
    have h1 := (L[o]'(by omega)).isLt
    have h2 := (L[o + 1]'h).isLt
    simp only [List.cons.injEq, and_true]
    constructor <;> apply BitVec.eq_of_toNat_eq <;>
      rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] <;> omega
  rw [e, ← hu, wordOfBytes_bytesW]

/-- New images of the ids: the frame of the loop stays. -/
theorem LoopCore.setIds {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (fn ie : BitVec 64) (off : BitVec 32) (hrsp : s'.regs.rsp = s.regs.rsp)
    (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s')
    (hbp : s'.regs.rbp.toBitVec = ie) : LoopCore LG room dc x t k p q { g with fn := fn, ie := ie, off := off } s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h
  exact ⟨by rw [hrsp]; exact a1, by rw [hrsp]; exact a2, h14.trans a3, h15.trans a4, hdf.trans a5, Kept.trans' a6 hk, hbp,
    a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

end ConLecheX86.F2.Prove.F1.PsLines2
