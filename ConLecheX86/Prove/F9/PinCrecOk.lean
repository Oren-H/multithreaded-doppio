import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import X86WP.Rules.Call
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinCrecSpec
import ConLecheX86.Prove.F9.PinCvOk
import ConLecheX86.Prove.F9.PinCvLink
import ConLecheX86.Prove.F9.PinCrecLink

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open ConLecheX86.Prove.F9.Pin ConLecheX86.Prove.F9.PinsB
open ConLecheX86.Prove.F9.Decl (giveUpAt_of any_frame any_absorb wpS_open1)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.Prove.F9.PinCrec

/-! ## The found CREC as four cells -/

/-- The words of a word list around the four words `o .. o+3` of a CREC. -/
def CRest (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) : SepProp :=
  (base ↦₆₄* ws.take o) ∗ ((base + BitVec.ofNat 64 (8 * (o + 4))) ↦₆₄* ws.drop (o + 4))

theorem crec_cells (base : BitVec 64) (ws : List (BitVec 64)) (o : Nat) (h : o + 4 ≤ ws.length) :
    (base ↦₆₄* ws) =
      ((base + BitVec.ofNat 64 (8 * o)) ↦₆₄ ws.getD o 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 8#64) ↦₆₄ ws.getD (o + 1) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 16#64) ↦₆₄ ws.getD (o + 2) 0#64) ∗
      ((base + BitVec.ofNat 64 (8 * o) + 24#64) ↦₆₄ ws.getD (o + 3) 0#64) ∗ CRest base ws o := by
  have e4 : (ws.drop o).take 4 = [ws.getD o 0#64, ws.getD (o + 1) 0#64, ws.getD (o + 2) 0#64,
      ws.getD (o + 3) 0#64] := by
    rw [List.drop_eq_getElem_cons (by omega : o < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 < ws.length),
      List.drop_eq_getElem_cons (by omega : o + 1 + 1 + 1 < ws.length)]
    simp only [List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : o < ws.length), List.getElem?_eq_getElem (by omega : o + 1 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 2 < ws.length),
      List.getElem?_eq_getElem (by omega : o + 3 < ws.length), Option.getD_some]
  have hsplit : ws = ws.take o ++ ((ws.drop o).take 4 ++ ws.drop (o + 4)) := by
    rw [show List.drop (o + 4) ws = List.drop 4 (List.drop o ws) by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  conv => lhs; rw [hsplit]
  rw [WordList.words_append, WordList.words_append, e4, List.length_take, Nat.min_eq_left (by omega),
    pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil,
    SepProp.sepConj_emp]
  have a8 : base + BitVec.ofNat 64 (8 * o) + 8#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : base + BitVec.ofNat 64 (8 * o) + 16#64 + 8#64 = base + BitVec.ofNat 64 (8 * o) + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have e5 : base + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * [ws.getD o 0#64, ws.getD (o + 1) 0#64,
      ws.getD (o + 2) 0#64, ws.getD (o + 3) 0#64].length) = base + BitVec.ofNat 64 (8 * (o + 4)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  rw [a8, a16, e5]
  simp only [CRest]
  ac_rfl

/-- The environment's eight state words. -/
def EnvState (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- **Where the found CREC lies, uniformly**: in ENV (`eb`, `ews`, `et`) or in the overlay record area (`rb`,
`rws`, `rt`); the environment's cells are that word list and the rest. -/
theorem crec_where {st : Store} {V : EnvV} {img : StoreImg} {e : EnvImg} {c : CInfoH} {rax rdx : BitVec 64}
    [XHost] (hr : EnvRep st V img e) (hacc : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (base : BitVec 64) (ws : List (BitVec 64)) (lim o : Nat) (Rest : SepProp),
      rax = base + BitVec.ofNat 64 (8 * o) ∧ rdx = base ∧ CRecOK ws lim o c ∧ lim ≤ ws.length ∧
      EnvCells S e = (base ↦₆₄* ws) ∗ Rest ∧ WrOK base (8 * ws.length) ∧
      base.toNat + 8 * ws.length ≤ 2 ^ 64 := by
  obtain ⟨o, ⟨hax, hdx, hc⟩ | ⟨hax, hdx, hc⟩⟩ := h
  · refine ⟨e.eb, e.ews, e.et, o, EnvState S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws), hax, hdx, hc, hr.et_le, ?_, hacc.1, hr.eb_geom.2⟩
    unfold EnvCells EnvState; ac_rfl
  · refine ⟨e.rb, e.rws, e.rt, o, EnvState S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws), hax, hdx, hc, hr.rt_le, ?_, hacc.2.2.2, (Nat.le_of_lt hr.rb_geom.2)⟩
    unfold EnvCells EnvState; ac_rfl

section Region
variable [XHost]

/-! ## Arithmetic of the reads -/

omit [XHost] in
theorem sw_lo (w : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 w) = BitVec.ofNat 64 (fld w 0 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, fld]
  omega

omit [XHost] in
theorem sw_hi8 (w : BitVec 64) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (w >>> 32)) * 8#64 = BitVec.ofNat 64 (8 * fld w 32 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, fld,
    Nat.shiftRight_eq_div_pow]
  omega

omit [XHost] in
theorem kind_of {w : BitVec 64} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 w) = BitVec.setWidth 32 (BitVec.ofNat 64 k)) : fld w 0 8 = k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  simp only [fld]
  omega

omit [XHost] in
theorem kind_ne {w : BitVec 64} {k : Nat} (hk : k < 256)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 w) == BitVec.setWidth 32 (BitVec.ofNat 64 k)) = false) :
    fld w 0 8 ≠ k := by
  intro he
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  apply h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [fld] at he
  omega

omit [XHost] in
theorem code_lt (k : CK) : k.code < 256 := by cases k <;> decide

omit [XHost] in
theorem kind_eq' {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} {k : CK} {rdx : BitVec 64}
    (hcrec : CRecOK ws lim o c) (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD o 0#64)) = BitVec.setWidth 32 rdx) : ckOf c = k.code := by
  rw [← hcrec.kind]; subst hdx; exact kind_of (code_lt k) h

omit [XHost] in
theorem kind_ne' {ws : List (BitVec 64)} {lim o : Nat} {c : CInfoH} {k : CK} {rdx : BitVec 64}
    (hcrec : CRecOK ws lim o c) (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : (BitVec.setWidth 32 (BitVec.setWidth 8 (ws.getD o 0#64)) == BitVec.setWidth 32 rdx) = false) :
    ckOf c ≠ k.code := by
  rw [← hcrec.kind]; subst hdx; exact kind_ne (code_lt k) h

omit [XHost] in
theorem k_ctor {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 rdx = 5#32) : k = .ctor := by
  subst hdx; cases k <;> first | rfl | (exfalso; revert h; decide)

omit [XHost] in
theorem k_recr {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h : BitVec.setWidth 32 rdx = 6#32) : k = .recr := by
  subst hdx; cases k <;> first | rfl | (exfalso; revert h; decide)

omit [XHost] in
theorem k_not_cr {k : CK} {rdx : BitVec 64} (hdx : rdx = BitVec.ofNat 64 k.code)
    (h5 : (BitVec.setWidth 32 rdx == 5#32) = false) (h6 : (BitVec.setWidth 32 rdx == 6#32) = false) :
    ¬ (k = .ctor ∨ k = .recr) := by
  subst hdx; rintro (rfl | rfl) <;> revert h5 h6 <;> decide

omit [XHost] in
theorem c3_eq {rcx w : BitVec 64} {nP nF : Nat} (hcx : rcx = BitVec.ofNat 64 (nP + 2 ^ 32 * nF))
    (hP : nP < 2 ^ 32) (hF : nF < 2 ^ 32) (h : rcx = w) : w.toNat = nP + 2 ^ 32 * nF := by
  rw [← h, hcx, BitVec.toNat_ofNat]; omega

omit [XHost] in
theorem c3_ne {rcx w : BitVec 64} {nP nF : Nat} (hcx : rcx = BitVec.ofNat 64 (nP + 2 ^ 32 * nF))
    (hP : nP < 2 ^ 32) (hF : nF < 2 ^ 32) (h : (rcx == w) = false) : w.toNat ≠ nP + 2 ^ 32 * nF := by
  intro he
  simp only [beq_eq_false_iff_ne, ne_eq] at h
  apply h
  rw [hcx]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, he]; omega

omit [XHost] in
theorem rcx_pin (S : BitVec 64) (b : Nat) :
    S + BitVec.ofNat 64 (8192 + 4 * b) = (S + 8192#64) + BitVec.ofNat 64 (4 * b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem pin_bound {st : Store} {hs : List (BitVec 32)} {b : Nat} {ci : ConstantInfo} (hp : PinsOK st hs)
    (hr : recG gH b = some ci) : b + 4 + (hs.getD (b + 3) 0#32).toNat ≤ hs.length := by
  obtain ⟨-, -, h3, hl⟩ := recG_cv hr
  have hlen : hs.length = 4096 := hp.1
  have hc := (hp.recAt hr).2.2.1
  rw [hc, hlen]
  have hb3 : b + 3 < 4096 := by
    rw [gR_eq, rdS_eq] at h3
    by_cases hlt : b + 3 < ConLecheX86.Model.Builtin.cBIH
    · exact hlt
    · rw [if_neg hlt] at h3; cases h3
  rcases hz : ci.toConstantVal.levelParams.length with _ | n
  · omega
  · have hx : ci.toConstantVal.levelParams[n]? = some (ci.toConstantVal.levelParams[n]'(by omega)) :=
      List.getElem?_eq_getElem _
    have h4 := hl n _ hx
    rw [gN_eq, rdS_eq] at h4
    by_cases hlt : b + 4 + n < ConLecheX86.Model.Builtin.cBIH
    · have : ConLecheX86.Model.Builtin.cBIH = 4096 := rfl
      omega
    · rw [if_neg hlt] at h4; cases h4

/-! ## The ends of the region -/

omit [XHost] in
/-- The frame of three pushes and a return cell, given back to the stack area. -/
theorem frame_close (lo r : BitVec 64) (h : lo.toNat + 32 ≤ r.toNat) (v1 v2 v3 : BitVec 64) :
    ((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion lo ((r - 32#64).toNat - lo.toNat) ⊢ memRegion lo (r.toNat - lo.toNat) := by
  rw [stack_split lo r 32 h, region32]
  refine entails_trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono_left (pointsTo64_memRegion _ _)))) ?_
  xent

/-- **A return** of `pin_crec_ok` (rax 0 or 1 = the model's answer), the frame given back. -/
theorem crec_ret {x : CArgs CrecA} {R : SepProp} {ra : Int64} {t st : MachineData} {f' : Nat}
    (hf : f' ≤ x.x.f) (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : st.regs.rax.toBitVec = if crecModel x.x.st x.x.V x.a then 1#64 else 0#64)
    {v1 v2 v3 : BitVec 64}
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((((t.regs.rsp.toBitVec - 24#64) ↦₆₄ v1) ∗
      ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ v2) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ v3) ∗
      memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
      memRegion x.x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.x.lo.toNat)) ∗ PCells x.x f' ∗ R)) :
    pinCrecC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, ⟨_, rfl, hres⟩⟩
  apply sysv_ret_mem (by omega)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 0 = t.regs.rsp.toBitVec by simp, memRegion_zero, emp_sepConj]
  simp only [pinCrecC, pC, sig, MachineData.noMem]
  have hm2 : st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗
      ((PCells x.x f' ∗ emp ∗ memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat)) ∗ R) := by
    have h3 := Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (frame_close _ _ hlo v1 v2 v3))) hm
    simp only [PCells] at h3 ⊢
    xsep h3
  refine Satisfies.mono ?_ hm2
  refine sepConj_mono_right (sepConj_mono_left ?_)
  refine entails_trans ?_ (sepExists_intro f')
  exact pure_intro hf

/-- The frame handed to `pin_cv_ok` at the tail jump. -/
def jFrame (x : CArgs CrecA) (R : SepProp) (r : BitVec 64) (Rest : SepProp) (f1 : Nat) (v1 v2 v3 : BitVec 64) :
    SepProp :=
  (StoreCells x.x.B x.x.S x.x.img ∗ Rest ∗ FuelCell x.x.S f1 ∗ LimitCell x.x.S x.x.lim) ∗
    (((r - 24#64) ↦₆₄ v1) ∗ ((r - 16#64) ↦₆₄ v2) ∗ ((r - 8#64) ↦₆₄ v3) ∗ memRegion (r - 32#64) 8 ∗
      memRegion x.x.lo ((r - 32#64).toNat - x.x.lo.toNat)) ∗ R

/-- `pin_cv_ok`'s cells and the frame are `pin_crec_ok`'s post and the caller's frame. -/
theorem reasm {x : CArgs CrecA} {R : SepProp} {t : MachineData} {base : BitVec 64} {ws : List (BitVec 64)}
    {Rest : SepProp} {f1 : Nat} {v1 v2 v3 : BitVec 64} (hf1 : f1 ≤ x.x.f)
    (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hEC : EnvCells x.x.S x.x.e = (base ↦₆₄* ws) ∗ Rest) :
    (X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (base ↦₆₄* ws)) ∗ jFrame x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3 ⊢
      pinCrecC.post x t.noMem t.noMem ∗ R := by
  simp only [jFrame]
  refine entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
    (frame_close _ _ hlo v1 v2 v3)))) ?_
  simp only [pinCrecC, pC, sig, MachineData.noMem]
  refine entails_trans ?_ (sepConj_mono_left (sepExists_intro f1))
  refine entails_trans ?_ (sepConj_mono_left (pure_intro hf1))
  simp only [PCells, HCells]
  rw [hEC]
  xent

/-! ## The region -/

inductive Cut | entry

def cuts (x : CArgs CrecA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pin_crec_ok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pinCrecC.args x s ∧ pinCrecC.acc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (pinCrecC.pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-- The contract's `pre`, unfolded. -/
theorem crec_pre (x : CArgs CrecA) (t : MachineData) :
    pinCrecC.pre x t = (StoreCells x.x.B x.x.S x.x.img ∗ EnvCells x.x.S x.x.e ∗ FuelCell x.x.S x.x.f ∗
      LimitCell x.x.S x.x.lim ∗ X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs) ∗ emp ∗
      memRegion x.x.lo (t.regs.rsp.toBitVec.toNat - x.x.lo.toNat) := rfl

/-- **The tail jump to `pin_cv_ok`** on the found CREC (name, its list at `base + 8 p`, type) against the pin record:
`pin_cv_ok`'s contract, its answer turned into the model's by `pinCv_model`, and its cells given back. -/
theorem crec_jmp (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    {x : CArgs CrecA} {R : SepProp} {ra : Int64} {t : MachineData} {c : CInfoH} {v : ConstantVal}
    {base : BitVec 64} {ws : List (BitVec 64)} {lim o : Nat} {Rest : SepProp} {f1 : Nat} {v1 v2 v3 : BitVec 64}
    (sj : MachineData)
    (hrsp : sj.regs.rsp = t.regs.rsp) (hdf : sj.df = false) (hsaved : Kraken.X64.SysV.SavedRegs t sj)
    (hkept : Kept t sj) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hlo : x.x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat) (hsa : StackArea x.x.lo t.regs.rsp.toBitVec)
    (hcx : sj.regs.rcx.toBitVec = (x.x.S + 8192#64) + BitVec.ofNat 64 (4 * x.a.b))
    (hsi : sj.regs.rsi.toBitVec = base + BitVec.ofNat 64 (8 * fld (ws.getD (o + 1) 0#64) 32 32))
    (hdi : sj.regs.rdi.toBitVec = BitVec.ofNat 64 c.cv.name)
    (hdx : sj.regs.rdx.toBitVec = BitVec.ofNat 64 c.cv.type)
    (hcrec : CRecOK ws lim o c) (hlim : lim ≤ ws.length)
    (hEC : EnvCells x.x.S x.x.e = (base ↦₆₄* ws) ∗ Rest) (hwrB : WrOK base (8 * ws.length))
    (hrep : PRep x.x) (hhacc : RdOK (x.x.S + 8192#64) (4 * x.x.hs.length))
    (hrec : recG gH x.a.b = some x.a.ci) (hf1 : f1 ≤ x.x.f)
    (hcv : x.x.st.decCV c.cv = some v)
    (hdec : crecModel x.x.st x.x.V x.a = matchesPinH x.x.st c.cv x.a.ci.toConstantVal)
    (hm : sj.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      ((X86WP.Heap.pointsToWords32 (x.x.S + 8192#64) x.x.hs ∗ (base ↦₆₄* ws)) ∗
        jFrame x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3)) :
    X86WP.Runs (Kraken.Labels.label! "pin_cv_ok") sj ((cuts x R ra t).Tgt (pinCrecC.Outcome 0 x R ra t) 0) := by
  have hlist := hcrec.2.2.1
  obtain ⟨hc0', hci', hclen'⟩ := PinCv.listAt_halves hlist hlim
  have hc0 : PinCv.cnt ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩ =
      c.cv.lps.length := hc0'
  have hci : ∀ i (hi : i < c.cv.lps.length),
      ((halves ws).getD (2 * fld (ws.getD (o + 1) 0#64) 32 32 + 1 + i) 0#32).toNat = c.cv.lps[i] := hci'
  have hclen : 2 * fld (ws.getD (o + 1) 0#64) 32 32 + 1 +
      PinCv.cnt ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩ ≤
      (halves ws).length := by rw [hc0]; exact hclen'
  have hpr := hrep.pins.recAt hrec
  have hkb := pin_bound hrep.pins hrec
  have hn32 : c.cv.name < 2 ^ 32 := by rw [← hcrec.2.1]; exact Nat.mod_lt _ (by decide)
  have ht32 : c.cv.type < 2 ^ 32 := by rw [← hcrec.2.2.2.1]; exact Nat.mod_lt _ (by decide)
  have hstk : StackOK 0 sj := by
    show StackAt 0 sj.regs.rsp.toBitVec
    rw [hrsp]; exact hsa.guard (by omega)
  refine hV.use (x := ⟨x.x.S + 8192#64, x.x.hs, x.a.b, base, ws, fld (ws.getD (o + 1) 0#64) 32 32⟩)
    (R := jFrame x R t.regs.rsp.toBitVec Rest f1 v1 v2 v3) (ra := ra)
    (PinCv.call0 (by rw [hrsp]; exact hal) hdf (by rw [hrsp]; exact hm)) ?_ ?_ hstk ?_
  · refine ⟨hcx, hsi, hkb, ?_⟩
    rw [halves_length] at hclen; exact hclen
  · exact ⟨hhacc, RdOK.of_wr hwrB⟩
  · intro st ho
    apply Eventually.done
    refine Or.inl ?_
    rcases ho with ⟨hpc, ⟨hrsp1, hdf1, hsv1, hm1'⟩, hkp1, hres1⟩ | ⟨he, -⟩
    · refine Or.inl ⟨hpc, ⟨?_, hdf1, ?_, ?_⟩, ?_, ?_⟩
      · rw [hrsp1]; show sj.regs.rsp.toBitVec + 8 = _; rw [hrsp]
      · exact ⟨hsv1.1.trans hsaved.1, hsv1.2.1.trans hsaved.2.1, hsv1.2.2.1.trans hsaved.2.2.1,
          hsv1.2.2.2.1.trans hsaved.2.2.2.1, hsv1.2.2.2.2.1.trans hsaved.2.2.2.2.1,
          hsv1.2.2.2.2.2.trans hsaved.2.2.2.2.2⟩
      · rw [← hrsp]
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
          (fun _ h' => SepProp.Satisfies.mono (reasm hf1 hlo hEC) h') h) hm1'
      · exact ⟨hkp1.1.trans hkept.1, hkp1.2.1.trans hkept.2.1, hkp1.2.2.1.trans hkept.2.2.1,
          hkp1.2.2.2.trans hkept.2.2.2⟩
      · refine ⟨_, rfl, ?_⟩
        show st.data.regs.rax.toBitVec = _
        rw [hres1.1, hdec]
        exact PinCv.pinCv_model (t := sj.noMem) hrep.img.wf hcv hpr hkb hdi hn32 hdx ht32 hc0 hci hclen
    · exact he.elim

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt PinCv.codeC k) (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok"))
    (x : CArgs CrecA) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pinCrecC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hdN, hsi, hrec, hdx, hcx, hP32, hF32⟩, hrep, hneed⟩,
    ⟨⟨hsacc, heacc, hhacc⟩, -, hsa⟩⟩ := hpre
  simp only [pinCrecC, pC, sig, MachineData.noMem] at hneed hdi hsi hdx hcx
  rw [crec_pre]
  rw [← hsp]
  rw [stack_split x.x.lo s.regs.rsp.toBitVec 32 (by omega), region32]
  have hst : StackAt 32 s.regs.rsp.toBitVec := hsa.guard (by omega)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨hrd32, hwr32⟩ := hst
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by bv_omega)
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by bv_omega)
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by bv_omega)
  have hw32 : WrOK (s.regs.rsp.toBitVec - 32#64) 8 := hwr32.within (by bv_omega)
  have hrep0 := hrep
  obtain ⟨himg, henv, hokv, hpins, hfuel, -⟩ := hrep0
  rw [← h14, ← h15]
  xrun hk
  xcallHe hF with (⟨x.x.st, x.x.V, x.x.img, x.x.e, x.a.n, 0, x.x.f⟩ : FindArgs) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega, memRegion_zero]
    xnormt
    xent
  case hal => show (s.regs.rsp.toBitVec - 24#64).toNat % 16 = 0; bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨⟨himg, henv, node_of_decodeN hdN, ?_⟩, hfuel⟩
    simp only [callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
    exact hdi
  case hacc =>
    simp only [envFindC, callEntry, MachineData.noMem, Reg64s.set64, Reg64s.get64, afterCall]
    rw [h14, h15]; exact ⟨hsacc, heacc⟩
  case hstk =>
    show StackAt 0 (s.regs.rsp.toBitVec - 24#64 - 8)
    rw [show s.regs.rsp.toBitVec - 24#64 - 8 = s.regs.rsp.toBitVec - 32#64 by bv_omega]
    refine ⟨?_, ?_⟩ <;> simp only [BitVec.ofNat_eq_ofNat, BitVec.sub_zero, Nat.zero_add]
    · exact RdOK.of_wr hw32
    · exact hw32
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
    intro s1 hres1
    simp only [envFindC]
    refine wpS_open1 (fun f1 hf1 => ?_)
    obtain ⟨hfind, -, h91, h101, h111⟩ := hres1
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hfind h91 h101 h111 ⊢
    rcases hfv : x.x.V.findV x.x.st x.a.n with _ | c
    ·
      rw [hfv] at hfind
      obtain ⟨hax, -⟩ := hfind
      xrun hk
      refine exit_end fun m2 hm2 => ?_
      rw [hsp, h14, h15] at hm2
      refine crec_ret (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
        (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
        (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
        (by simp only [PCells, HCells]; xsep hm2)
      show (0#64 : BitVec 64) = _
      rw [crecModel_findV hokv hdN, hfv, crecModelO_none]; rfl
    · rw [hfv] at hfind
      obtain ⟨base, ws, lim, o, Rest, hax, hdx1, hcrec, hlim, hEC, hwrB, hgeo⟩ :=
        crec_where henv heacc hfind s.regs.r14.toBitVec
      have ho6 := hcrec.1
      rw [hEC, crec_cells base ws o (by omega), ← hax]
      have hrA : RdOK s1.regs.rax.toBitVec 32 := by
        rw [hax]; exact (RdOK.of_wr hwrB).sub (8 * o) 32 (by omega)
      have hnz : s1.regs.rax.toBitVec ≠ 0#64 := CRecAt.rax_ne_zero henv hfind
      xrun hk
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_ret (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModel_findV hokv hdN, hfv, crecModelO_kind_ne (kind_ne' hcrec hdx (by assumption))]; rfl
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_ret (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModel_findV hokv hdN, hfv, crecModelO_cnt_ne (kind_eq' hcrec hdx (by assumption)) (Or.inl (k_ctor hdx (by assumption))) hcrec.2.2.2.2 hP32 hF32 (c3_ne hcx hP32 hF32 (by assumption))]; rfl
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmp hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrame]; xsep hm1)
        rw [crecModel_findV hokv hdN, hfv]
        exact crecModelO_cv hkind hcrec.2.2.2.2 hP32 hF32 (fun _ => c3_eq hcx hP32 hF32 (by assumption))
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmp hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrame]; xsep hm1)
        rw [crecModel_findV hokv hdN, hfv]
        exact crecModelO_cv hkind hcrec.2.2.2.2 hP32 hF32 (fun h => absurd h (k_not_cr hdx (by assumption) (by assumption)))
      · refine exit_end fun m2 hm2 => ?_
        rw [hax, ← crec_cells base ws o (by omega), ← hEC, hsp, h14, h15] at hm2
        refine crec_ret (f' := f1) (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec)
          (v3 := s.regs.rbx.toBitVec) hf1 (by rw [← hsp]; exact hneed)
          (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) rfl (by exact hsaved) (by exact hkept) ?_
          (by simp only [PCells, HCells]; xsep hm2)
        show (0#64 : BitVec 64) = _
        rw [crecModel_findV hokv hdN, hfv, crecModelO_cnt_ne (kind_eq' hcrec hdx (by assumption)) (Or.inr (k_recr hdx (by assumption))) hcrec.2.2.2.2 hP32 hF32 (c3_ne hcx hP32 hF32 (by assumption))]; rfl
      · refine exit_runs fun m1 hm1 => ?_
        rw [hax, ← crec_cells base ws o (by omega), hsp, h14, h15] at hm1
        have hkind := kind_eq' hcrec hdx (by assumption)
        obtain ⟨C, hC⟩ := ConLecheX86.Link.SharedL.findV_decCI hokv hfv
        refine crec_jmp hV (v1 := s.regs.r12.toBitVec) (v2 := s.regs.rbp.toBitVec) (v3 := s.regs.rbx.toBitVec) _
          (by exact hsp) rfl (by exact hsaved) (by exact hkept)
          (by rw [← hsp]; exact hal) (by rw [← hsp]; exact hneed) (by rw [← hsp]; exact hsa)
          (by show s.regs.rsi.toBitVec = _; rw [hsi, rcx_pin])
          (by show s1.regs.rdx.toBitVec + _ = _; rw [hdx1, sw_hi8])
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 1) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.1)
          (by show BitVec.setWidth 64 (BitVec.setWidth 32 (ws.getD (o + 2) 0#64)) = _
              rw [sw_lo]; exact congrArg (BitVec.ofNat 64) hcrec.2.2.2.1)
          hcrec hlim (by rw [← h14]; exact hEC) hwrB hrep hhacc hrec hf1
          (ConLecheX86.Link.SharedL.decCI_cv hC) ?_ (by simp only [jFrame]; xsep hm1)
        rw [crecModel_findV hokv hdN, hfv]
        exact crecModelO_cv hkind hcrec.2.2.2.2 hP32 hF32 (fun _ => c3_eq hcx hP32 hF32 (by assumption))

/-- **`pin_crec_ok` meets `pinCrecC`** on every host that holds its code, given `env_find`'s and `pin_cv_ok`'s
contracts at their labels. -/
theorem pinCrec_meets_code {k : Nat} (hk : XInfixAt PinCv.codeC k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hV : PinCv.pinCvC.Meets 0 (Kraken.Labels.label! "pin_cv_ok")) :
    pinCrecC.Meets 0 (Kraken.Labels.label! "pin_crec_ok") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hF hV x R ra t) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc⟩ hmem

/-- **`pin_crec_ok` meets `pinCrecC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's frame and return address;
relative to `env_find`'s contract and `lps_eq`'s; `pin_cv_ok`, the tail
jump's target in the same text, is proved here too (`PinCv.pin_cv_ok_meets`). -/
theorem pin_crec_ok_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.pin_cv_ok k)
    (hF : envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (hl : LpsEq.lpsEqC.Meets 0 (Kraken.Labels.label! "lps_eq")) :
    pinCrecC.Meets 0 (Kraken.Labels.label! "pin_crec_ok") :=
  pinCrec_meets_code (X86WP.infix_append_right (PinCv.code_eq_text ▸ hk)) hF (PinCv.pin_cv_ok_meets hk hl)

end Region

end ConLecheX86.Prove.F9.PinCrec
