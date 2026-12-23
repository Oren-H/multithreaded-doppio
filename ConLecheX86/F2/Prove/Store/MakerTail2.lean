import ConLecheX86.F2.Store.GenMade2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.Prove.Store.MakerTail

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MakerTail

variable [XHost]

omit [XHost] in
/-- `GenMadePost2` reads the entry state only through `r14` and `r15`. -/
theorem GenMadePost2_congr {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat} {p : Nat}
    {t t' u : MachineData}
    (h14 : t.regs.r14 = t'.regs.r14) (h15 : t.regs.r15 = t'.regs.r15) :
    GenMadePost2 m img g fw p t u = GenMadePost2 m img g fw p t' u := by
  unfold GenMadePost2; rw [h14, h15]

/-- **The tail jump**, second form: an outcome of a callee of contract `cf` (ghost `y`) entered at the jump state `s`
is an outcome of the maker of contract `c` (ghost `x`) entered at `t`, when both posts are `GenMadePost2 m img g fw`
at the returned handle, both ends are `MakerEnds`, and `s` keeps `t`'s stack pointer, callee-saved registers and
machine constants. -/
theorem tail_out2 {α β : Type} {c : Contract α} {cf : Contract β} {x : α} {y : β}
    {m : Option (Handle × Store)} {img : StoreImg2} {g : GenImg} {fw : List Nat}
    {R : SepProp} {ra : Int64} {t s : MachineData} {st : MachineState}
    (hfpost : ∀ t' u : MachineData, cf.post y t' u = GenMadePost2 m img g fw u.regs.rax.toBitVec.toNat t' u)
    (hfends : ∀ (t' : MachineData) (a : Int64) (u : MachineData), cf.ends y t' a u = MakerEnds t' a u)
    (hpost : ∀ t' u : MachineData, c.post x t' u = GenMadePost2 m img g fw u.regs.rax.toBitVec.toNat t' u)
    (hres : ∀ u : MachineData, c.res x t.noMem u.noMem)
    (hends : ∀ (t' : MachineData) (a : Int64) (u : MachineData), c.ends x t' a u = MakerEnds t' a u)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (h : cf.Outcome 0 y R ra s st) : c.Outcome 0 x R ra t st := by
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨he, hm⟩
  · refine Or.inl ⟨hpc, ⟨?_, hdf, ?_, ?_⟩, ?_, hres _⟩
    · rw [hrsp, hsp]
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · have e : c.post x t.noMem st.data.noMem = cf.post y s.noMem st.data.noMem := by
        rw [hpost, hfpost]
        exact GenMadePost2_congr (t := t.noMem) (t' := s.noMem) h14.symm h15.symm
      rw [e, ← hsp]
      exact hm
    · obtain ⟨k1, k2, k3, k4⟩ := hk
      obtain ⟨j1, j2, j3, j4⟩ := hkept
      exact ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩
  · refine Or.inr ⟨?_, hm⟩
    rw [hends]
    rw [hfends] at he
    obtain ⟨⟨hga, e14, e15, edf, ek⟩, ha, esp⟩ := he
    obtain ⟨k1, k2, k3, k4⟩ := ek
    obtain ⟨j1, j2, j3, j4⟩ := hkept
    exact ⟨⟨hga, e14.trans h14, e15.trans h15, edf, ⟨k1.trans j1, k2.trans j2, k3.trans j3, k4.trans j4⟩⟩, ha,
      esp.trans hsp⟩

omit [XHost] in
/-- Bit 9 of the OR of two 32-bit units (`movl 0(%r15,%rdi,4), %eax; orl 0(%r15,%rsi,4), %eax`). -/
theorem bit9_or32 (a b : BitVec 32) :
    (a ||| b).toNat.testBit 9 = (a.toNat.testBit 9 || b.toNat.testBit 9) := by
  rw [BitVec.toNat_or, Nat.testBit_or]

/-! ## Children, second form -/

omit [XHost] in
/-- A live handle lies inside the arena's units and below `2^32`. -/
theorem kid_lt2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : h < img.us.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have h1 := hok.wf2.span h ent hent
  have h0 := Node.units_pos ent.node
  have h2 := hok.wf2.top_le
  have h3 := hok.wf2.cap_le
  have h4 := hok.arena.len
  simp only [Handle] at h1
  omega

omit [XHost] in
/-- Bit 9 of a live node's header unit is the `lp` of its derived header. -/
theorem kidHdr2 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : (img.us.getD h 0#32).toNat.testBit 9 = (st.hdrD h).lp := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have HH := (hok.arena.node h ent hent).1
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [hent]; rfl
  have e : (img.us.getD h 0#32).toNat = (hdrAt img.us h).toNat := (toNat_hdrAtU img.us h).symm
  rw [hd, e]
  exact bool_eq_of (by rw [← fld1_iff]; exact HH.lp)

end ConLecheX86.F2.Prove.Store.MakerTail
