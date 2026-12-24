import ConLecheX86.F2.Prove.F1.PsLines2Fld
import ConLecheX86.F2.Prove.F1.PsLines2NmCnt
import ConLecheX86.F2.Prove.F1.PsLines2Made
import ConLecheX86.F2.Prove.F1.PsLines2MaskSel
import ConLecheX86.F2.Prove.F1.PsLines2MaskLoop
import ConLecheX86.F2.Prove.F1.PsLines2Cnt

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

/-- A run from `ps_lines__made` with what stands there. -/
def MadeH (LG : LGT) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (T : MachineState → Prop) : Prop :=
  ∀ (g : Rd) (e : ExprRec) (h : Handle) (p' : PState) (q' : PImg V (withTab W)) (s : MachineData),
    LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t j p q g s → MadeOK room x t.regs.r14.toBitVec j p q e h p' q' →
    MCov q.ids p'.st g.macc h →
    s.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) → s.regs.rax.toBitVec.toNat = h →
    MidSt p.exprs.size s.regs.r13.toBitVec g.off g.ie g.fn →
    CntOK x.ls (j + 1) q'.img.top q'.img.limit (q'.img.tapp.limit - q'.img.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (g.cnt - 3#64) →
    Satisfies (LoopMem dc x R ra t q' g s.regs.rsp.toBitVec) s.dmem → Runs (Kraken.Labels.label! "ps_lines__made") s T

def GiveH (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), GiveUpAt t a s → s.dmem ⊨ anyHeap ∗ R → Runs a s T

/-- The state behind the maker, for the table of level lists: true once the map has room. -/
theorem LoopCore.made {LG : LGT} (hLG : LGKeep LG) {room : Room} {dc : Nat}
    {x : LsArgs V (withTab W)} {t : MachineData} {k : Nat} {p p' : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) {l : List UInt8} (hs : p.exprs.size < q.ids.cap → lineStep room p l = .ok p') :
    LoopCore (fun _ T t v n k => p.exprs.size < q.ids.cap → LG p' T t v n k) room dc x t k p q g s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst.mono fun t v n k ht hc => hLG (POK.inv h10) (hs hc) (.refl _) t v n k ht, h20.lim, h20.bare⟩⟩

omit [XHost] in
theorem NumAt.isD0 {L : List (BitVec 8)} {n v : Nat} (h : NumAt L n v) (hl : 0 < L.length) : IsD (L[0]'hl) := by
  have hp := h.pos
  have hmem : UInt8.ofBitVec (L[0]'hl) ∈ ConLecheX86.Hand.Prove.F1.PsLinesPredict.digitsN n v := by
    rw [← h.bytes, bytesU]
    refine List.mem_map_of_mem ?_
    rw [List.mem_iff_getElem]
    exact ⟨0, by simp; omega, by simp⟩
  have hd := ConLecheX86.Hand.Prove.F1.PsLinesPredict.isDigit_of_mem_digitsN hmem
  exact ⟨UInt8.le_iff_toNat_le.1 hd.1, UInt8.le_iff_toNat_le.1 hd.2⟩

/-- `},"ie":` from the two compares of the code. -/
theorem kIe_of {L : List (BitVec 8)} {o : Nat} (hL : o + 7 ≤ L.length)
    (h1 : wordOfBytes Width.W32 (List.take 4 (List.drop o L)) = 1763847293#32)
    (h2 : wordOfBytes Width.W32 (List.take 4 (List.drop (o + 3) L)) = 975332713#32) : Win (bytesU L) o kIe := by
  have a : Win (bytesU L) o (kIe.take 4) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl h1 (by decide)
  have b : Win (bytesU L) (o + 3) (kIe.drop 3) := win_cmp (w := .W32) (n := 4) (by omega) rfl rfl h2 (by decide)
  have a3 : Win (bytesU L) o (kIe.take 3) := ConLecheX86.Prove.F1.PsLines.win_sub a 0 _ (by decide) (by decide)
  have e := win_app' (o' := o + 3) a3 b rfl
  rwa [List.take_append_drop] at e

section
open ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length digitsN_succ)
open ConLecheX86.Hand.Prove.F1.PsLinesPred2 (win8 win8_length map_toBitVec_bytesU)

omit [XHost] in
/-- An id of three to nine digits read at `o`: the window that ends at its last digit is its image. -/
theorem NumAt.due {L : List (BitVec 8)} {o n v : Nat} (h : NumAt (L.drop o) n v) (h3 : 3 ≤ n) (h9 : n ≤ 9) (hL : o + 9 ≤ L.length)
    (ho : 5 ≤ o) : Due n v (win L (o + n - 8)) ∧ (n = 9 → L[o]'(by omega) = first9 v) := by
  have hb := h.bytes
  have hv2 := h.lt
  have hv1 : 10 ^ (n - 1) ≤ v := h.lead.resolve_left (by omega)
  have hT : (L.drop o).take n = (digitsN n v).map UInt8.toBitVec := by rw [← hb, map_toBitVec_bytesU]
  refine ⟨?_, ?_⟩
  · rcases (by omega : n ≤ 8 ∨ n = 9) with h7 | rfl
    · refine .img (bytesU ((L.drop (o + n - 8)).take (8 - n))) (by simp [bytesU]; omega) hv1 hv2 ?_
      have hw : win8 (bytesU ((L.drop (o + n - 8)).take (8 - n))) n v =
          bytesU ((L.drop (o + n - 8)).take (8 - n)) ++ digitsN n v := by
        unfold win8
        rw [show (bytesU ((L.drop (o + n - 8)).take (8 - n))).length + n - 8 = 0 by simp [bytesU]; omega,
          List.drop_zero]
      have ht := List.take_add (l := L.drop (o + n - 8)) (i := 8 - n) (j := n)
      rw [show 8 - n + n = 8 by omega, List.drop_drop, show o + n - 8 + (8 - n) = o by omega] at ht
      rw [win, imgW, hw, List.map_append, map_toBitVec_bytesU, ← hT, ht]
    · refine .img [] rfl hv1 hv2 ?_
      have hw : win8 [] 9 v = (digitsN 9 v).drop 1 := rfl
      have hd := congrArg (List.drop 1) hT
      rw [List.drop_take, List.drop_drop, ← List.map_drop] at hd
      rw [win, imgW, hw, show o + 9 - 8 = o + 1 by omega]
      exact congrArg _ hd
  · rintro rfl
    rw [List.drop_eq_getElem_cons (by omega : o < L.length), List.take_succ_cons, digitsN_succ 8 v,
      List.map_cons] at hT
    unfold first9
    rw [digitsN_succ 8 v, List.headD_cons]
    exact (List.cons.inj hT).1

end

omit [XHost] in
/-- The eight bytes `},"ie":d`. -/
theorem kIe_of8 {L : List (BitVec 8)} {o : Nat} (hL : o + 8 ≤ L.length) {d1 : BitVec 8} (h : win L o = ieW d1) :
    Win (bytesU L) o kIe ∧ L[o + 7]'(by omega) = d1 := by
  have e : (L.drop o).take 8 = [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8, d1] :=
    wob_inj (by simp; omega) rfl h
  constructor
  · unfold Win
    rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop]
    have e7 : (L.drop o).take 7 = [0x7D#8, 0x2C#8, 0x22#8, 0x69#8, 0x65#8, 0x22#8, 0x3A#8] := by
      have := congrArg (List.take 7) e
      rwa [List.take_take] at this
    show (bytesU (L.drop o)).take 7 = kIe
    simp only [bytesU, ← List.map_take, e7]; rfl
  · have := congrArg (fun l => l[7]?) e
    simp only [List.getElem?_take, List.getElem?_drop] at this
    simpa [List.getElem?_eq_getElem (show o + 7 < L.length by omega)] using this

omit [XHost] in
/-- The two compares of the code hold where `},"ie":` stands. -/
theorem kIe_w {L : List (BitVec 8)} {o : Nat} (hL : o + 7 ≤ L.length) (h : Win (bytesU L) o kIe) :
    wordOfBytes Width.W32 (List.take 4 (List.drop o L)) = 1763847293#32 ∧
      wordOfBytes Width.W32 (List.take 4 (List.drop (o + 3) L)) = 975332713#32 := by
  unfold Win at h
  rw [← ConLecheX86.Prove.F1.PsLines.bytesU_drop] at h
  have e7 : (L.drop o).take 7 = kIe.map UInt8.toBitVec := by
    have h' : bytesU ((L.drop o).take 7) = kIe := by
      rw [bytesU, List.map_take]; exact h
    rw [← h', ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU]
  have e1 : (L.drop o).take 4 = (kIe.map UInt8.toBitVec).take 4 := by
    rw [← e7, List.take_take, show min 4 7 = 4 from rfl]
  have e2 : (L.drop (o + 3)).take 4 = (kIe.map UInt8.toBitVec).drop 3 := by
    rw [← e7, List.drop_take, List.drop_drop]
  exact ⟨by rw [e1]; decide, by rw [e2]; decide⟩

end ConLecheX86.F2.Prove.F1.PsLines2
