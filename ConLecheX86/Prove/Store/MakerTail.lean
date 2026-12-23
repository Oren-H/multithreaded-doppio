import ConLecheX86.Prove.Store.FixMakers
import ConLecheX86Text.Pa1
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.M1.LinkInternAux

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MakerTail

inductive Cut | entry

variable [XHost]

/-- The one cut of a maker of contract `c` with label `lab`: its entry (stack as at the call, entry alignment, the
access facts, the stack fact). -/
def cuts {α : Type} (c : Contract α) (lab : String) (x : α) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts Cut where
  lab | .entry => lab
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ c.args x s.noMem ∧ c.acc x s.noMem ∧ StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (c.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- A maker meets its contract when the region of its one cut holds. -/
theorem meets_of_region {α : Type} {c : Contract α} {lab : String}
    (h : ∀ x R ra t, (cuts c lab x R ra t).Region (c.Outcome 0 x R ra t) .entry) :
    c.Meets 0 (Kraken.Labels.label! lab) := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts c lab x R ra t).runs_label (fun | .entry => h x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

omit [XHost] in
/-- A tail jump's state is a call state of the callee with no grant: the return cell at `rsp` beside the
callee's memory. -/
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-! ## The header low half in `edi` -/

omit [XHost] in
/-- A header word `tag + 1024 + 512 b` (tag below 256: F_FVAR 0, F_LPARAM `b`, F_NRES 1, range 0) stands for a
level or name node `v` whose derived header has no fvar, `lp = b`, range 0, and whose F_RES bit is clear. -/
theorem hdrOK_lvl {w : BitVec 64} {v : Node} {hd : Hdr} {res : Bool} {tag : Nat} (b : Bool)
    (hw : w.toNat = tag + 1024 + 512 * (if b then 1 else 0)) (htag : tag < 256) (ht : tagOf v = tag)
    (hfv : hd.fv = false) (hlp : hd.lp = b) (hres : res = false) (hlbr : hd.lbr = 0) : HdrOK w v hd res := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ht]; unfold fld; rw [hw]; cases b <;> simp <;> omega
  · rw [hfv]; unfold fld; rw [hw]; cases b <;> simp <;> omega
  · rw [hlp]; unfold fld; rw [hw]; cases b <;> simp <;> omega
  · rw [hres]; unfold fld; rw [hw]; cases b <;> simp <;> omega
  · rw [hlbr]; unfold fld; rw [hw]; cases b <;> simp <;> omega

omit [XHost] in
/-- `andl $512, %edi; orl $c, %edi` (bit 9 of `c` clear): `c + 512 · bit 9 of x`, zero-extended. -/
theorem or512_toNat (x : BitVec 32) {c : Nat} (hc : c < 2 ^ 32) (h512 : 512 ||| c = c + 512) :
    (BitVec.setWidth 64 (x &&& 512#32 ||| BitVec.ofNat 32 c)).toNat =
      c + 512 * (if x.toNat.testBit 9 then 1 else 0) := by
  have hlt := BitVec.isLt (x &&& 512#32 ||| BitVec.ofNat 32 c)
  have h5 : (512#32).toNat = (2 ^ 1 - 1) <<< 9 := by decide
  have hc' : (BitVec.ofNat 32 c).toNat = c := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.toNat_or, BitVec.toNat_and, h5, hc',
    and_mask]
  have hb : x.toNat / 2 ^ 9 % 2 ^ 1 = (if x.toNat.testBit 9 then 1 else 0) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (x.toNat / 2 ^ 9) (show 0 < 2 ^ 1 by decide)
    by_cases h : x.toNat / 2 ^ 9 % 2 = 1
    · simp [h]
    · have h0 : x.toNat / 2 ^ 9 % 2 = 0 := by omega
      simp [h0]
  rw [hb]
  by_cases h : x.toNat.testBit 9 = true
  · simp only [h, ite_true]
    rw [show 1 * 2 ^ 9 = 512 from rfl, h512]
  · simp only [h, Bool.false_eq_true, ite_false]
    simp

omit [XHost] in
/-- Bit 9 of a 32-bit truncation. -/
theorem bit9_setWidth (a : BitVec 64) : (BitVec.setWidth 32 a).toNat.testBit 9 = a.toNat.testBit 9 := by
  rw [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow]
  simp

/-! ## Children -/

omit [XHost] in
/-- A live handle lies inside the arena and below `2^32`. -/
theorem kid_lt {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : h < img.ws.length ∧ h < 2 ^ 32 := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

omit [XHost] in
/-- Bit 9 of a live node's header word is the `lp` of its derived header. -/
theorem kidHdr {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat}
    (hn : (st.nodes[h]?).isSome = true) : (img.ws.getD h 0#64).toNat.testBit 9 = (st.hdrD h).lp := by
  obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp hn
  have HH := (hok.arena.node h ent hent).1
  have hd : st.hdrD h = ent.hdr := by unfold Store.hdrD Store.hdr?; rw [hent]; rfl
  rw [hd]
  exact bool_eq_of (by rw [← fld1_iff]; exact HH.lp)

omit [XHost] in
/-- A zero-extended 32-bit value as a packed key with a zero high half. -/
theorem pack0 {r : BitVec 64} {u : Nat} (hr : r.toNat = u) (hu : u < 2 ^ 32) : r = pack u 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [pack_toNat hu (by decide), hr]
  omega

end ConLecheX86.Prove.Store.MakerTail
