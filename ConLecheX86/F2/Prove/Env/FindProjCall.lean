import ConLecheX86.F2.Prove.Env.FindProjKeep
import ConLecheX86.F2.Prove.Env.RecordArea

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.PinsB (LimitCell HCells cSlack resB)

namespace ConLecheX86.F2.Prove.Env.Tests

/-- **Where a found entry `en` of a projection table lies** (`rax`, `rdx`, `rcx` as `env_find_proj` leaves them). -/
structure EntryAt (e : EnvImg) (i : Nat) (en : ProjEntryH) (rax rdx rcx : BitVec 64) (o p : Nat) : Prop where
  rcx : rcx = e.eb
  rdx : rdx = e.eb + BitVec.ofNat 64 (8 * o)
  rax : rax = e.eb + BitVec.ofNat 64 (8 * p)
  opos : o + 6 ≤ e.et
  ppos : p + 2 + (i + 2) / 2 ≤ e.et
  ctor : fld (e.ews.getD p 0#64) 0 32 = en.ctor
  nf : fld (e.ews.getD p 0#64) 32 32 = en.numFields
  np : fld (e.ews.getD (p + 1) 0#64) 0 32 = en.numParams
  body : u32At e.ews (p + 2) i = en.body
  lps : ListAt e.ews e.et (fld (e.ews.getD (o + 1) 0#64) 32 32) en.levelParams

theorem entryAt_of {e : EnvImg} {i : Nat} {tb : ProjTableH} {rax rdx rcx : BitVec 64} (hi : i < tb.numFields)
    (h : TableAt e tb rax rdx rcx) : ∃ o p, EntryAt e i (tb.entryH i) rax rdx rcx o p := by
  obtain ⟨o, p, c, h1, h2, h3, hc, -, -, -, -, hw, ht⟩ := h
  have hn : fld (e.ews.getD p 0#64) 32 32 = tb.numFields := by rw [← ht]; rfl
  refine ⟨o, p, h1, h2, h3, hc.1, ?_, by rw [← ht]; rfl, hn, by rw [← ht]; rfl, ?_, ?_⟩
  · unfold tableWords at hw; omega
  · have hb : tb.bodies = Array.ofFn (fun j : Fin (fld (e.ews.getD p 0#64) 32 32) => u32At e.ews (p + 2) j.val) := by
      rw [← ht]; rfl
    show _ = tb.bodies.getD i 0
    have hi' : i < fld (e.ews.getD p 0#64) 32 32 := by rw [hn]; exact hi
    rw [hb, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hi']
    rfl
  · have hl : tb.levelParams = c.cv.lps := by rw [← ht]; rfl
    show ListAt _ _ _ tb.levelParams
    rw [hl]; exact hc.2.2.1

variable [XHost]

/-- **A call of `env_find_proj` from the body of a test** (`rdi` = the structure's name handle `n`, `rsi = i`). -/
theorem call_findProj {aw : Width} {tgt : RelRegOrMem}
    {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {t s : MachineData} {x : EX}
    {R P : SepProp} {ra : Int64} {f : Nat} {n : Handle} {i : Nat}
    (hc : FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj"))
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find_proj").toBitVec)
    (hmem : P ⊢ Body x R ra t f)
    (hsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64) (h14 : s.regs.r14 = t.regs.r14)
    (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hrep : ERep x)
    (hroom : x.lo.toNat + 16 ≤ t.regs.rsp.toBitVec.toNat)
    (hacc : EAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x) (harea : StackArea x.lo t.regs.rsp.toBitVec)
    (hdi : s.regs.rdi.toBitVec.toNat = n) (hn : ∃ v, x.st.node? n = some (.n v))
    (hsi : s.regs.rsi.toBitVec.toNat = i)
    (hk : ∀ (s' : MachineData),
      (match x.V.findProjV x.st n i with
        | none => s'.regs.rax.toBitVec = 0#64
        | some en => ∃ o p, EntryAt x.e i en s'.regs.rax.toBitVec s'.regs.rdx.toBitVec s'.regs.rcx.toBitVec o p) →
      s'.regs.rdi = s.regs.rdi → s'.regs.r9 = s.regs.r9 → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 →
      wpS rest Q E (afterCall s s') (Satisfies (Body x R ra t f))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  have hr := t.regs.rsp.toBitVec.isLt
  have h8 : (t.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 8 := sub_toNat (n := 8) (by omega)
  have h16 : (t.regs.rsp.toBitVec - 16#64).toNat = t.regs.rsp.toBitVec.toNat - 16 := sub_toNat (n := 16) (by omega)
  have hsp16 : s.regs.rsp.toBitVec - 8#64 = t.regs.rsp.toBitVec - 16#64 := by rw [hsp, sub8_8]
  have hsplit := area8 (lo := x.lo) (r := t.regs.rsp.toBitVec - 8#64) (by omega)
  rw [sub8_8] at hsplit
  have harea16 : StackArea x.lo (t.regs.rsp.toBitVec - 16#64) := harea.below (n := 16) (by omega)
  refine wpS_callHe (x := (⟨x.st, x.V, x.img, x.e, n, i, f⟩ : ConLecheX86.F2.Prove.Env.FindArgs))
    (F := (FuelCell t.regs.r14.toBitVec f ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ HCells t.regs.r14.toBitVec x.hs ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 16#64).toNat - x.lo.toNat) ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - 8#64) 8) ∗ R)
    htgt hc (by omega) ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine Entails.trans hmem ?_
    simp only [FindProj.envFindProjKC, ConLecheX86.F2.Prove.Env.envFindProjC, MachineData.noMem, Reg64s.get64,
      BitVec.sub_zero, memRegion_zero, Body, ECells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
    simp only [callEntry, Reg64s.set64, h14, h15]
    exact Entails.of_eq (by ac_rfl)
  · rw [hsp, h8]; omega
  · exact ⟨⟨hrep.img, hrep.env, hn, hdi⟩, hsi⟩
  ·
    intro s' hres mm hm
    simp only [FindProj.envFindProjKC, ConLecheX86.F2.Prove.Env.envFindProjC, MachineData.noMem, Reg64s.get64,
      BitVec.sub_zero, memRegion_zero, emp_sepConj] at hm hres
    obtain ⟨hfd, hrdi, -, h9, h10, h11⟩ := hres
    refine hk s' ?_ hrdi h9 h10 h11 mm (Satisfies.mono ?_ hm)
    · revert hfd
      cases x.V.findProjV x.st n i with
      | none => exact fun h => h.1
      | some en => exact fun ⟨tb, _, hi, he, hT, _⟩ => by rw [he]; exact entryAt_of hi hT
    · simp only [Body, ECells]
      rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl, hsp16, hsplit]
      simp only [callEntry, Reg64s.set64, h14, h15]
      exact Entails.of_eq (by ac_rfl)
  ·
    intro ra' a' s' hends hm'
    exact absurd hends (by simp [FindProj.envFindProjKC, ConLecheX86.F2.Prove.Env.envFindProjC])
  ·
    show StoreAcc2 (callEntry s 0).regs.r15.toBitVec (callEntry s 0).regs.r14.toBitVec x.img ∧ EnvAcc x.e
    have e14 : (callEntry s 0).regs.r14 = s.regs.r14 := rfl
    have e15 : (callEntry s 0).regs.r15 = s.regs.r15 := rfl
    rw [e14, e15, h14, h15]; exact ⟨hacc.1, hacc.2.1⟩
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    rw [hsp16]
    exact harea16.guard (slack := 0) (by rw [h16]; omega)

/-! ## Compares of 32-bit words -/

omit [XHost] in
/-- A 32-bit compare of a register with the low half of a word. -/
theorem cmp_lo {r w : BitVec 64} {k n : Nat} (hr : r.toNat % 2 ^ 32 = k) (hw : fld w 0 32 = n) :
    (BitVec.setWidth 32 r = BitVec.setWidth 32 w) ↔ n = k := by
  unfold ConLecheX86.Prove.Store.fld at hw
  rw [Nat.pow_zero, Nat.div_one] at hw
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

omit [XHost] in
/-- A 32-bit compare of a register with the high half of a word. -/
theorem cmp_hi {r w : BitVec 64} {k n : Nat} (hr : r.toNat % 2 ^ 32 = k) (hw : fld w 32 32 = n) :
    (BitVec.setWidth 32 r = BitVec.setWidth 32 (w >>> 32)) ↔ n = k := by
  unfold ConLecheX86.Prove.Store.fld at hw
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
/-- The low half of a word against 0. -/
theorem lo_zero {w : BitVec 64} {n : Nat} (hw : fld w 0 32 = n) : (BitVec.setWidth 32 w = 0#32) ↔ n = 0 := by
  unfold ConLecheX86.Prove.Store.fld at hw
  rw [Nat.pow_zero, Nat.div_one] at hw
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

end ConLecheX86.F2.Prove.Env.Tests
