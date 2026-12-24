import ConLecheX86.F2.Prove.F1.Gap.View
import ConLecheX86.F2.Prove.F1.PsLines2Masks

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Model.Renum ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F1 (line bytesU)
open ConLecheX86.Prove.F1.Lines (enc)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.RenumLines (linesR)
open ConLecheX86.Prove.Twin (IdKeep IdKeepW)
open ConLecheX86.Prove.F1.Apply (IdImg)
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.F2.Prove.F1.PsView (RestView PImg PCells POK PAcc)
open ConLecheX86.F2.Prove.F1.Gap (FarS POKG PgArgsG stepG gapWord chunkCells LineIn Chunks)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)

namespace ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2

/-- The ghost values of a call of the loops for ids without a gap, in an image whose expressions have no masks. -/
structure LsArgs (V : Tables2) (W : RestView) where
  p : PState
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)
  x0 : q.ids.xl = 0

end ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap

export ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2 (LsArgs)

/-- The parse state's cells, the word `S_GAPS`, the list of far numbers, the input's pieces. -/
def PCellsG (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : SepProp :=
  PCells V W B S q ∗ ((S + 3696#64) ↦₃₂ gapWord k.g) ∗ FarCells S k.F ∗ chunkCells k.cs

/-- The ghost values of a call of the loops, in an image whose expressions have no masks. -/
structure LsArgsG (V : Tables2) (W : RestView) where
  p : PState
  k : FarS
  q : PImg V W
  base : BitVec 64
  ls : List (List UInt8)
  L : List (BitVec 8)
  x0 : q.ids.xl = 0

variable [XHost]

/-- Its access facts: the parse state's, the list's, and each piece of the input may be read. -/
def PAccG (V : Tables2) (W : RestView) (B S : BitVec 64) (q : PImg V W) (k : FarS) : Prop :=
  PAcc V W B S q ∧ (∀ c ∈ k.cs, RdOK c.1 c.2.length) ∧ k.F.acc

/-- Where no expression has a mask, a line that gives them up (`IdKeepW`) leaves the maps' room as it was. -/
theorem keep0 {a b : IdImg} (h : IdKeepW a b) (h0 : a.xl = 0) : IdKeep a b := by
  have hr := h.room
  unfold ConLecheX86.Prove.F1.Apply.XlKeep at hr
  exact ⟨h.nm, h.lv, h.ex, by omega, h.tab, by omega⟩

/-- **The contract of `pg_line`** as the loops use it. -/
def pgLineG (V : Tables2) (W : RestView) (room : Room) : Contract (PgArgsG V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = BitVec.ofNat 64 x.first.toNat ∧ LineAt x.L ∧ POKG V W x.p x.k x.q ∧ LineIn x.k.cs x.base x.L
  post x t _ := ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜stepG room x.first (x.p, x.k.m) (line x.L) = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeepW x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k')
  res x _ s := s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 ((line x.L).length + 1)
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k

/-- **The contract of `ps_plain`**, inside: over the view with the reader's own memory. -/
def psLinesG (V : Tables2) (W : RestView) (room : Room) : Contract (LsArgsG V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (_root_.ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k
  args x t := t.regs.rdi.toBitVec = x.base ∧ t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L ∧ POKG V W x.p x.k x.q ∧ LineIn x.k.cs x.base x.L
  post x t _ := ∃∗ p' : PState, ∃∗ k' : FarS, ∃∗ q' : PImg V W,
    ⌜linesR (applyLineMF2 room) (x.p, x.k.m) x.ls = .ok (p', k'.m) ∧ POKG V W p' k' q' ∧
      PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧ IdKeep x.q.ids q'.ids ∧ x.k.keep k'⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (_root_.ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ PCellsG V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' k')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK _root_.ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧ PAccG V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q x.k

end ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.Gap

namespace ConLecheX86.Plain.ConLecheX86.F2.Prove.Twin

variable [XHost]

/-- The contract of the loops for ids without a gap. -/
def psLinesCT (V : Tables2) (W : RestView) (room : Room) : Contract (ConLecheX86.F2.Prove.F1.PsLines2.LsArgs V W) where
  pre x t := (x.base ↦ᵣ x.L) ∗ (_root_.ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
    PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q
  args x t := t.regs.rdi.toBitVec = x.base ∧
    t.regs.rsi.toBitVec = x.base + BitVec.ofNat 64 (enc x.ls).length ∧ LinesAt x.ls x.L ∧ POK V W x.p x.q
  post x t _ := ∃∗ p' : PState, ∃∗ q' : PImg V W,
    ⌜_root_.ConLecheX86.F2.Prove.F1.Lines.linesM room x.p x.ls = .ok p' ∧ POK V W p' q' ∧
      PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec q' ∧ Grow2 x.q.img q'.img ∧ W.keep x.q.wi q'.wi ∧
      IdKeep x.q.ids q'.ids⌝ ∗
    ((x.base ↦ᵣ x.L) ∗ (_root_.ConLecheX86.Prove.F1.PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗
      PCells V W t.regs.r15.toBitVec t.regs.r14.toBitVec q')
  ends _ t a s := GiveUpAt t a s
  acc x t := RdOK x.base x.L.length ∧ RdOK _root_.ConLecheX86.Prove.F1.PfNat.nilAddr 16 ∧
    PAcc V W t.regs.r15.toBitVec t.regs.r14.toBitVec x.q

example : True := by have := @psLinesCT.eq_1; trivial

end ConLecheX86.Plain.ConLecheX86.F2.Prove.Twin

namespace ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2

open _root_.ConLecheX86.F2.Prove.F1.Apply (ImgOK)
open _root_.ConLecheX86.F2.Prove.F1.Masks (MasksOK)

/-- **The masks behind a line that made an expression**, where no expression has one: they stay as they are. -/
theorem masks0 {p : PState} {img : StoreImg2} {m : IdImg} (hok : ImgOK p img m) (h0 : m.xl = 0) {st' : Store} (hX : Store.Ext p.st st') (v : BitVec 32) :
    MasksOK m.tab st' (m.ex.cells.set m.ne v) m.lv.cells m.exm m.lvm m.xl := by
  have h := (_root_.ConLecheX86.F2.Prove.F1.PsLines2.masks_grow hok hX).expr (i := m.ne) v 0#32 (fun hi => by omega)
  rwa [List.set_eq_of_length_le (l := m.exm) (by rw [hok.masks.xlen, h0]; exact Nat.zero_le _)] at h

end ConLecheX86.Plain.ConLecheX86.F2.Prove.F1.PsLines2
