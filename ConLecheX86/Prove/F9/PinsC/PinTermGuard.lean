import ConLecheX86.Prove.F9.PinsC.Iface
import ConLecheX86.Prove.Store.Bits
import ConLecheX86Text.F9PinsC1
import X86WP.Loop.Tactic
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of outcome_tail ends_tail)

namespace ConLecheX86.Prove.F9.PinsC.PinTermGuard

/-! ## The code -/

def b0 : Program := ⸨prog|
pin_term_guard:
  movl (%r15,%rdi,8), %eax
  movl %eax, %ecx
  andl $4294901760, %ecx
  cmpl $4294901760, %ecx
  je cl_exhausted
  testl %ecx, %ecx
  jne pin_term_guard__no
  testl $256, %eax
  jne pin_term_guard__no
  testl $512, %eax
  jne pin_term_guard__no
  jmp consts_resolve⸩

def b1 : Program := ⸨prog|
pin_term_guard__no:
  xorl %eax, %eax
  retq⸩

def code : Program := b0 ++ b1

/-- The blocks above are the reader's reading of the pinned text. -/
theorem code_eq_text : code = ConLecheX86.Text.F9PinsC1.fn.pin_term_guard := by rfl

/-! ## The header word: the three masks of the text -/

/-- `andl $0xFFFF0000` on the low half of a header word keeps the range field (bits 16..31). -/
theorem hi_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 4294901760#32).toNat = fld w 16 16 * 65536 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (4294901760#32).toNat = (2 ^ 16 - 1) <<< 16 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

/-- `testl $256` on the low half of a header word reads bit 8 (F_FVAR). -/
theorem b8_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 256#32).toNat = fld w 8 1 * 256 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (256#32).toNat = (2 ^ 1 - 1) <<< 8 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

/-- `testl $512` on the low half of a header word reads bit 9 (F_LPARAM). -/
theorem b9_toNat (w : BitVec 64) : (BitVec.setWidth 32 w &&& 512#32).toNat = fld w 9 1 * 512 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have e : (512#32).toNat = (2 ^ 1 - 1) <<< 9 := by decide
  rw [e, and_mask]
  unfold fld
  simp only [Nat.reducePow]
  omega

theorem hi_ne_sat {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 4294901760#32 == 4294901760#32) = false) :
    fld w 16 16 ≠ satLbr := by
  intro he
  apply beq_eq_false_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  rw [hi_toNat, he]
  rfl

theorem hi_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 4294901760#32 = 0#32) : fld w 16 16 = 0 := by
  have := congrArg BitVec.toNat h
  rw [hi_toNat, BitVec.toNat_ofNat] at this
  omega

theorem hi_ne_zero {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 4294901760#32 == 0#32) = false) :
    fld w 16 16 ≠ 0 := by
  intro he
  apply beq_eq_false_iff_ne.mp h
  apply BitVec.eq_of_toNat_eq
  rw [hi_toNat, he]
  rfl

theorem b8_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 256#32 = 0#32) : ¬ fld w 8 1 = 1 := by
  have := congrArg BitVec.toNat h
  rw [b8_toNat, BitVec.toNat_ofNat] at this
  omega

theorem b8_one {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 256#32 == 0#32) = false) : fld w 8 1 = 1 := by
  have hlt : fld w 8 1 < 2 := by unfold fld; omega
  have hne : fld w 8 1 ≠ 0 := by
    intro he
    apply beq_eq_false_iff_ne.mp h
    apply BitVec.eq_of_toNat_eq
    rw [b8_toNat, he]
    rfl
  omega

theorem b9_zero {w : BitVec 64} (h : BitVec.setWidth 32 w &&& 512#32 = 0#32) : ¬ fld w 9 1 = 1 := by
  have := congrArg BitVec.toNat h
  rw [b9_toNat, BitVec.toNat_ofNat] at this
  omega

theorem b9_one {w : BitVec 64} (h : (BitVec.setWidth 32 w &&& 512#32 == 0#32) = false) : fld w 9 1 = 1 := by
  have hlt : fld w 9 1 < 2 := by unfold fld; omega
  have hne : fld w 9 1 ≠ 0 := by
    intro he
    apply beq_eq_false_iff_ne.mp h
    apply BitVec.eq_of_toNat_eq
    rw [b9_toNat, he]
    rfl
  omega

/-- **The header word of a live node**: its range field is the store's
`lbr`, bit 8 its `hasFV`, bit 9 its `hasLP`. -/
theorem hdr_fields {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {e : Handle} {ent : Entry}
    (hent : st.nodes[e]? = some ent) :
    fld (img.ws.getD e 0#64) 16 16 = st.lbr e ∧ (fld (img.ws.getD e 0#64) 8 1 = 1) = (st.hasFV e = true) ∧
      (fld (img.ws.getD e 0#64) 9 1 = 1) = (st.hasLP e = true) := by
  have HH := (hok.arena.node e ent hent).1
  have hd : st.hdrD e = ent.hdr := by simp only [Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]
  simp only [Store.lbr, Store.hasFV, Store.hasLP, hd]
  exact ⟨HH.lbr, HH.fv, HH.lp⟩

/-! ## The model's guard -/

theorem tg_false {T : Tables} {x : QX T} {e : Handle} (h1 : x.st.lbr e ≠ satLbr)
    (h2 : ¬ (x.st.lbr e = 0 ∧ x.st.hasFV e = false ∧ x.st.hasLP e = false)) : termGuardM x e = some false := by
  unfold termGuardM
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

theorem tg_cr {T : Tables} {x : QX T} {e : Handle} (h1 : x.st.lbr e = 0) (h2 : x.st.hasFV e = false)
    (h3 : x.st.hasLP e = false) : termGuardM x e = crM x e := by
  unfold termGuardM
  have h0 : x.st.lbr e ≠ satLbr := by rw [h1]; decide
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3⟩)]

/-! ## The ends of the function -/

variable [XHost]

omit [XHost] in
theorem call0_of_sat {P : SepProp} {ra : Int64} {s : MachineData} (hal : s.regs.rsp.toBitVec.toNat % 16 = 8)
    (hdf : s.df = false) (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P) :
    Kraken.X64.SysV.Call 0 (SepProp.Satisfies P) ra s := by
  refine ⟨hal, hdf, ?_⟩
  refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hm' => ?_) (sat_split_retCell hm)
  have h0 : m' ⊨ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ P := by
    rw [memRegion_zero, emp_sepConj]; exact hm'
  exact sat_split_region (by decide) h0

/-- `consts_resolve`'s `pre` at the jump is `pin_term_guard`'s at the entry (the same ghost, the same `rsp`). -/
theorem pre_eq {T : Tables} (c : QArgs T Handle) {u t : MachineData} (h : u.regs.rsp = t.regs.rsp) :
    (crC T).pre c u = (termGuardC T).pre c t := by
  simp only [crC, termGuardC, qC]
  rw [h]

/-- `consts_resolve`'s `post` at the jump is `pin_term_guard`'s at the entry. -/
theorem post_eq {T : Tables} (c : QArgs T Handle) {u t : MachineData} (h : u.regs.rsp = t.regs.rsp) :
    (crC T).post c u = (termGuardC T).post c t := by
  simp only [crC, termGuardC, qC]
  rw [h]

/-- `consts_resolve`'s answer is `pin_term_guard`'s when the guard's three header tests pass. -/
theorem res_tail {T : Tables} {c : QArgs T Handle} (h : termGuardM c.x c.a = crM c.x c.a) (u t v : MachineData) :
    (crC T).res c u v → (termGuardC T).res c t v := by
  rintro ⟨b, hb, hr⟩
  refine ⟨b, ?_, hr⟩
  show termGuardM c.x c.a = some b
  rw [h]
  exact hb

/-- A return of `pin_term_guard` with `rax = 0` (the model's `some false`), the cells unchanged. -/
theorem tg_ret {T : Tables} {c : QArgs T Handle} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hrep : QRep c.x)
    (hres : termGuardM c.x c.a = some false) (hrax : st.regs.rax.toBitVec = 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((termGuardC T).pre c t.noMem ∗ R)) :
    (termGuardC T).Outcome 0 c R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨false, hres, ?_⟩⟩
  · apply sysv_ret_mem (by omega)
    rw [memRegion_zero, emp_sepConj]
    refine SepProp.Satisfies.mono (SepProp.sepConj_mono (pointsTo64_memRegion _ _)
      (SepProp.sepConj_mono_left ?_)) hm
    simp only [termGuardC, qC]
    refine SepProp.entails_trans (SepProp.pure_intro (φ := CheckStep c.x c.x ∧ QRep c.x) ⟨?_, hrep⟩)
      (fun _ h => ⟨c.x, h⟩)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, rfl, rfl⟩
  · show st.regs.rax.toBitVec = if false = true then 1#64 else 0#64
    rw [hrax]
    rfl

/-! ## The cut table: one cut at the entry -/

inductive Cut | entry

def cuts (T : Tables) (c : QArgs T Handle) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pin_term_guard"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (termGuardC T).args c s.noMem ∧ (termGuardC T).acc c s.noMem ∧
        StackOK 0 s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((termGuardC T).pre c t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (c : QArgs T Handle) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T c R ra t).Region ((termGuardC T).Outcome 0 c R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, hargs, hacc, hstk⟩ := hpre
  have hargs0 := hargs
  have hacc0 := hacc
  obtain ⟨h14, h15, ⟨hdi, v, hv⟩, hrep, hneed⟩ := hargs
  obtain ⟨⟨⟨hSw, hBw, -⟩, -⟩, -, hsa⟩ := hacc
  have h15' : s.regs.r15.toBitVec = c.x.B := h15
  have hdi' : s.regs.rdi.toBitVec.toNat = c.a := hdi
  obtain ⟨ent, hent, hentv⟩ := node?_eq_some hv
  have hlt : c.a < c.x.st.top := lt_top_of_nodes hrep.img.wf hent
  have htop := hrep.img.wf.top_le
  have hcap := hrep.img.wf.cap_le
  have hlen := hrep.img.arena.len
  have hlt' : s.regs.rdi.toBitVec.toNat < c.x.st.top := by rw [hdi']; exact hlt
  have hdil : s.regs.rdi.toBitVec.toNat < c.x.img.ws.length := by omega
  have hdi32 : s.regs.rdi.toBitVec.toNat < 2 ^ 32 := by omega
  rw [← h15'] at hBw
  have hrS : RdOK s.regs.rsp.toBitVec 8 := hstk.ret (by decide)
  have hidx : BitVec.toNat (s.regs.rdi.toBitVec * 8#64) / 8 = c.a := idx8 hdi' (by omega)
  obtain ⟨Hlbr, Hfv, Hlp⟩ := hdr_fields hrep.img hent
  have h14s := hsaved.2.2.2.2.1
  have h15s := hsaved.2.2.2.2.2
  simp only [termGuardC, qC, QCells, StoreCells]
  rw [← h15']
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14s h15s hdf hkept, by xdrop hm⟩
  ·
    rename_i _ hns _ hz _ h8 _ h9
    rw [hidx] at hz h8 h9
    have hl0 : c.x.st.lbr c.a = 0 := Hlbr ▸ hi_zero hz
    have hfv0 : c.x.st.hasFV c.a = false := by
      have := b8_zero h8
      rw [Hfv] at this
      simpa using this
    have hlp0 : c.x.st.hasLP c.a = false := by
      have := b9_zero h9
      rw [Hlp] at this
      simpa using this
    have hcr_eq : termGuardM c.x c.a = crM c.x c.a := tg_cr hl0 hfv0 hlp0
    refine exit_runs (fun m hm => ?_)
    rw [h15'] at hm
    refine Contract.Meets.use hcr (x := c) (R := R) (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine call0_of_sat hal hdf ?_
      rw [pre_eq c (t := t.noMem)]
      · exact hm
      · exact hsp
    · exact hargs0
    · exact hacc0
    · exact hstk
    · intro st hst
      exact Eventually.done _ (Or.inl (outcome_tail hst hsp hsaved hkept (post_eq c hsp) (res_tail hcr_eq _ _)
        (fun a v h => ends_tail h14s h15s hkept a v h)))
  ·
    rename_i _ hns _ hnz _
    rw [hidx] at hns hnz
    have h1 : c.x.st.lbr c.a ≠ satLbr := Hlbr ▸ hi_ne_sat hns
    have h2 : c.x.st.lbr c.a ≠ 0 := Hlbr ▸ hi_ne_zero hnz
    xend
    rw [h15', hsp] at hm
    exact tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hrep
      (tg_false h1 (fun h => h2 h.1)) rfl hm
  ·
    rename_i _ hns _ hz _ h8 _
    rw [hidx] at hns h8
    have h1 : c.x.st.lbr c.a ≠ satLbr := Hlbr ▸ hi_ne_sat hns
    have hfv : c.x.st.hasFV c.a = true := cast Hfv (b8_one h8)
    xend
    rw [h15', hsp] at hm
    exact tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hrep
      (tg_false h1 (fun h => absurd (hfv.symm.trans h.2.1) (by decide))) rfl hm
  ·
    rename_i _ hns _ hz _ h8 _ h9 _
    rw [hidx] at hns h9
    have h1 : c.x.st.lbr c.a ≠ satLbr := Hlbr ▸ hi_ne_sat hns
    have hlp : c.x.st.hasLP c.a = true := cast Hlp (b9_one h9)
    xend
    rw [h15', hsp] at hm
    exact tg_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hrep
      (tg_false h1 (fun h => absurd (hlp.symm.trans h.2.2) (by decide))) rfl hm

/-- **`pin_term_guard` meets `termGuardC T`** on every host that holds its code, at every placement `k`, RELATIVE to
`consts_resolve`'s contract `crC T`. -/
theorem pinTermGuard_meets_code {k : Nat} (hk : XInfixAt code k) (T : Tables)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard") := by
  intro c R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T c R ra t).runs_label (fun | .entry => r_entry hk T hcr c R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pin_term_guard_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9PinsC1.fn.pin_term_guard k) (T : Tables)
    (hcr : (crC T).Meets 0 (Kraken.Labels.label! "consts_resolve")) :
    (termGuardC T).Meets 0 (Kraken.Labels.label! "pin_term_guard") :=
  pinTermGuard_meets_code (code_eq_text ▸ hk) T hcr

end ConLecheX86.Prove.F9.PinsC.PinTermGuard
