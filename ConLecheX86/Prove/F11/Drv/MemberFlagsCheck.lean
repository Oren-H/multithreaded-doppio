import ConLecheX86.Prove.F11.Drv.MemberFlagsSpec
import ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCode
import ConLecheX86.Prove.F11.StreamRO
import X86WP.Loop.Tactic

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F11.Drv.MemberFlagsCheck

open ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Drv ConLecheX86.Model ConLecheX86.Model.Ind
open ConLecheX86.Prove.F11.Drv.MemberFlagsCheckCode (code)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

/-! ## The model's side -/

/-- `memberFlagsCheck`'s `kOk` (the model's text). -/
def kOkB (p : BlockShape) (i : Nat) (ms : MemberShape) : Bool :=
  match ms.ctors with
  | [c] => if i == 0 && p.k == 1 && p.isProp then c.2 == 0 else false
  | _ => false

/-- `memberFlagsCheck`'s `projOk` (the model's text). -/
def projOkB (ms : MemberShape) (f : ConLeche.IndFlags) : Bool :=
  if ms.ctors.length == 1 && ms.nIdx == 0 then (if f.isImpredicative then false else true) else false

/-- `memberFlagsCheck`'s `etaOk` (the model's text). -/
def etaOkB (isRec : Bool) (f : ConLeche.IndFlags) : Bool :=
  if f.hasProjections then (if isRec then false else true) else false

/-- One member's check answers `()` when none of its three conditions fails (the model's definition read by `show`,
no equation lemma of it made here). -/
theorem memberFlagsCheck_pure {σ : Type} [IndCtx σ] (p : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape)
    (f : ConLeche.IndFlags) (hK : (f.isK && !kOkB p i ms) = false)
    (hP : (f.hasProjections && !projOkB ms f) = false) (hE : (f.hasEta && !etaOkB isRec f) = false) :
    (memberFlagsCheck p isRec i ms f : AM σ Unit) = pure () := by
  show (if (f.isK && !kOkB p i ms) = true then _ else
    if (f.hasProjections && !projOkB ms f) = true then _ else
    if (f.hasEta && !etaOkB isRec f) = true then _ else pure ()) = _
  rw [hK, hP, hE]; rfl

/-- What member `i` (`ms`, its declared flags `f`) needs, as the text tests it. -/
def KOK (p : BlockShape) (i : Nat) (ms : MemberShape) (f : ConLeche.IndFlags) : Prop :=
  f.isK = true → ms.ctors.length = 1 ∧ i = 0 ∧ p.k = 1 ∧ p.isProp = true ∧
    ∀ h : 0 < ms.ctors.length, (ms.ctors[0]'h).2 = 0

def POK (ms : MemberShape) (f : ConLeche.IndFlags) : Prop :=
  f.hasProjections = true → ms.ctors.length = 1 ∧ ms.nIdx = 0 ∧ f.isImpredicative = false

def EOK (isRec : Bool) (f : ConLeche.IndFlags) : Prop :=
  f.hasEta = true → f.hasProjections = true ∧ isRec = false

def MemOK (p : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape) (f : ConLeche.IndFlags) : Prop :=
  KOK p i ms f ∧ POK ms f ∧ EOK isRec f

theorem memberFlagsCheck_ok {σ : Type} [IndCtx σ] {p : BlockShape} {isRec : Bool} {i : Nat} {ms : MemberShape}
    {f : ConLeche.IndFlags} (h : MemOK p isRec i ms f) :
    (memberFlagsCheck p isRec i ms f : AM σ Unit) = pure () := by
  obtain ⟨hK, hP, hE⟩ := h
  apply memberFlagsCheck_pure
  · cases hk : f.isK
    · rfl
    · obtain ⟨hl, hi, hk1, hp, hc⟩ := hK hk
      obtain ⟨c, hc'⟩ := List.length_eq_one_iff.mp hl
      have h0 := hc (by omega)
      simp only [hc', List.getElem_cons_zero] at h0
      simp [kOkB, hc', hi, hk1, hp, h0]
  · cases hp : f.hasProjections
    · rfl
    · obtain ⟨hl, hn, hi⟩ := hP hp
      simp [projOkB, hl, hn, hi]
  · cases he : f.hasEta
    · rfl
    · obtain ⟨hp, hr⟩ := hE he
      simp [etaOkB, hp, hr]

/-- One step of M4b's `membersFlagsCheck` (by `rfl`). -/
theorem membersFlagsCheck_cons_cons {σ : Type} [IndCtx σ] (p : BlockShape) (isRec : Bool) (i : Nat)
    (ms : MemberShape) (rest : List MemberShape) (f : ConLeche.IndFlags) (fs : List ConLeche.IndFlags) :
    (membersFlagsCheck p isRec i (ms :: rest) (f :: fs) : AM σ Unit) = (do
      memberFlagsCheck p isRec i ms f
      membersFlagsCheck p isRec (i + 1) rest fs) := rfl

theorem membersFlagsCheck_nil {σ : Type} [IndCtx σ] (p : BlockShape) (isRec : Bool) (i : Nat)
    (fl : List ConLeche.IndFlags) : (membersFlagsCheck p isRec i [] fl : AM σ Unit) = pure () := by
  cases fl <;> rfl

theorem membersOK {σ : Type} [IndCtx σ] (p : BlockShape) (isRec : Bool) :
    ∀ (i : Nat) (ms : List MemberShape) (fl : List ConLeche.IndFlags),
    (∀ j (h1 : j < ms.length) (h2 : j < fl.length), MemOK p isRec (i + j) ms[j] fl[j]) →
    ∀ s0 : σ, (membersFlagsCheck p isRec i ms fl).run s0 = .ok ((), s0)
  | i, [], fl, _, s0 => by rw [membersFlagsCheck_nil]; rfl
  | _, _ :: _, [], _, _ => rfl
  | i, m :: ms, f :: fl, hok, s0 => by
    have h0 := hok 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    have ih := membersOK p isRec (i + 1) ms fl (fun j h1 h2 => by
      have := hok (j + 1) (by simpa using h1) (by simpa using h2)
      simp only [List.getElem_cons_succ] at this
      rwa [show i + (j + 1) = i + 1 + j by omega] at this) s0
    rw [membersFlagsCheck_cons_cons, memberFlagsCheck_ok h0]
    simpa using ih

/-- **The model accepts** when every member passes. -/
theorem mfOK_of {p : BlockShape} {isRec : Bool} {fl : List ConLeche.IndFlags}
    (hok : ∀ j (h1 : j < p.members.length) (h2 : j < fl.length), MemOK p isRec j p.members[j] fl[j]) :
    MFOK p isRec fl := by
  intro σ _ s0
  exact membersOK p isRec 0 p.members fl (fun j h1 h2 => by simpa using hok j h1 h2) s0

/-! ## Bit tests -/

theorem and_twoPow_eq_zero (X : BitVec 32) (n : Nat) (hn : n < 32) :
    (X &&& BitVec.twoPow 32 n = 0#32) ↔ X.getLsbD n = false := by
  rw [BitVec.and_twoPow]
  cases h : X.getLsbD n
  · simp
  · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hn)] at this
    have := Nat.two_pow_pos n
    simp_all

/-- `testl $c, …; je` taken: bit `n` clear. -/
theorem bit_clear {X c : BitVec 32} {n : Nat} (hn : n < 32) (hc : c = BitVec.twoPow 32 n)
    (h : X &&& c = 0#32) : X.getLsbD n = false := by
  rw [hc] at h; exact (and_twoPow_eq_zero X n hn).1 h

/-- `testl $c, …; je` not taken: bit `n` set. -/
theorem bit_set {X c : BitVec 32} {n : Nat} (hn : n < 32) (hc : c = BitVec.twoPow 32 n)
    (h : (X &&& c == 0#32) = false) : X.getLsbD n = true := by
  rw [hc] at h
  have h' : ¬ (X &&& BitVec.twoPow 32 n = 0#32) := by simpa using h
  rw [and_twoPow_eq_zero X n hn] at h'
  simpa using h'

/-! ## Memory helpers -/

variable [XHost]

/-- A record of the chunks is readable. -/
theorem ROAcc.rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (hA : ROAcc R) (h : InRO R a rec) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROAcc] at hA
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hA.1.sub _ _ (by omega)
    · exact ih hA.2 ⟨c', hc', o, rfl, hl, hr⟩

omit [XHost] in
/-- Copies of three records of the chunks, the chunks staying whole. -/
theorem take3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) :
    ROCells R ⊢ ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) := by
  refine SepProp.entails_trans (ro_take hc) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono_left (ro_take hb)) ?_
  refine SepProp.entails_trans (SepProp.sepConj_mono_left (SepProp.sepConj_mono_left (ro_take ha))) ?_
  xent

omit [XHost] in
/-- The three copies given back. -/
theorem give3 {R : RO} {a b c : BitVec 64} {A B C : List (BitVec 64)} (ha : InRO R a A) (hb : InRO R b B)
    (hc : InRO R c C) :
    ROCells R ∗ (a ↦₆₄ᵣ* A) ∗ (b ↦₆₄ᵣ* B) ∗ (c ↦₆₄ᵣ* C) ⊢ ROCells R := by
  refine SepProp.entails_trans ?_ (ro_give hc)
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_left (ro_give hb))
  refine SepProp.entails_trans ?_ (SepProp.sepConj_mono_left (SepProp.sepConj_mono_left (ro_give ha)))
  xent

omit [XHost] in
theorem mw_join (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 5 * j ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (5 * j)) ∗ ((b + BitVec.ofNat 64 (40 * j)) ↦₆₄ᵣ* ws.drop (5 * j))) = (b ↦₆₄ᵣ* ws) := by
  rw [wordsRO_split b ws (5 * j), List.length_take, Nat.min_eq_left h, show 8 * (5 * j) = 40 * j by omega]

omit [XHost] in
theorem mw_step (b : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (h : 5 * j + 5 ≤ ws.length) :
    ((b ↦₆₄ᵣ* ws.take (5 * j)) ∗ ((b + BitVec.ofNat 64 (40 * j)) ↦₆₄ᵣ* ws.drop (5 * j))) =
      ((b ↦₆₄ᵣ* ws.take (5 * (j + 1))) ∗
        ((b + BitVec.ofNat 64 (40 * j) + 40#64) ↦₆₄ᵣ* ws.drop (5 * (j + 1)))) := by
  have e : b + BitVec.ofNat 64 (40 * j) + 40#64 = b + BitVec.ofNat 64 (40 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e, mw_join b ws j (by omega), mw_join b ws (j + 1) (by omega)]

omit [XHost] in
/-- At a give-up: the handed memory is any heap, the caller's frame `R` unchanged. -/
theorem end_mem {m : DataMem} {A B R : SepProp} (hm : m ⊨ A ∗ B ∗ R) : m ⊨ SepProp.anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `ib_member_flags_check`: what the contract's outcome asks. -/
theorem mf_ret {x : MFArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : MFOK x.p x.isRec x.fl)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (ROCells x.R ∗ R)) :
    mfC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [mfC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

/-! ## The cuts -/

inductive Cut | entry | loop | proj | eta | next

/-- The members done at a cut of the loop: `k - rcx`. -/
abbrev iOf (x : MFArgs) (s : MachineData) : Nat := x.p.k - s.regs.rcx.toBitVec.toNat

/-- The loop's registers after `i = iOf x s` members: `rcx = k - i > 0`, `rdx = i`, `r8` the `i`-th member entry,
`r9` the CS array, `r10d` the `SH_BITS` word, the arguments unchanged, the members before `i` passed. -/
def Base (x : MFArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    mfC.args x s ∧ ROAcc x.R ∧ RdOK s.regs.rsp.toBitVec 8 ∧
    0 < s.regs.rcx.toBitVec.toNat ∧ s.regs.rcx.toBitVec.toNat ≤ x.p.k ∧
    s.regs.rdx.toBitVec.toNat = iOf x s ∧
    s.regs.r8.toBitVec = shMembers x.hdr + BitVec.ofNat 64 (40 * iOf x s) ∧
    s.regs.r9.toBitVec = shCtors x.hdr ∧
    BitVec.setWidth 32 s.regs.r10.toBitVec = lo32 x.hdr 3 ∧
    (∀ j (h1 : j < x.p.members.length) (h2 : j < x.fl.length), j < iOf x s →
      MemOK x.p x.isRec j x.p.members[j] x.fl[j])

/-- `eax` holds member `i`'s flags word. -/
def FlagsAt (x : MFArgs) (s : MachineData) : Prop :=
  BitVec.setWidth 32 s.regs.rax.toBitVec = msFlags x.mw (iOf x s)

def cuts (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_member_flags_check" | .loop => "ib_member_flags_check__loop"
    | .proj => "ib_member_flags_check__proj" | .eta => "ib_member_flags_check__eta"
    | .next => "ib_member_flags_check__next"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mfC.args x s ∧ mfC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => Base x t s
    | .proj => fun s => Base x t s ∧ FlagsAt x s ∧
        ∀ (h1 : iOf x s < x.p.members.length) (h2 : iOf x s < x.fl.length),
          KOK x.p (iOf x s) x.p.members[iOf x s] x.fl[iOf x s]
    | .eta => fun s => Base x t s ∧ FlagsAt x s ∧
        ∀ (h1 : iOf x s < x.p.members.length) (h2 : iOf x s < x.fl.length),
          KOK x.p (iOf x s) x.p.members[iOf x s] x.fl[iOf x s] ∧ POK x.p.members[iOf x s] x.fl[iOf x s]
    | .next => fun s => Base x t s ∧
        ∀ (h1 : iOf x s < x.p.members.length) (h2 : iOf x s < x.fl.length),
          MemOK x.p x.isRec (iOf x s) x.p.members[iOf x s] x.fl[iOf x s]
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mfC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((ROCells x.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.hdr) ∗
          ((shMembers x.hdr ↦₆₄ᵣ* x.mw.take (5 * iOf x s)) ∗
            (s.regs.r8.toBitVec ↦₆₄ᵣ* x.mw.drop (5 * iOf x s))) ∗
          (s.regs.r9.toBitVec ↦₆₄ᵣ* x.cw)) ∗ R))
    | .proj => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((ROCells x.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.hdr) ∗
          ((shMembers x.hdr ↦₆₄ᵣ* x.mw.take (5 * iOf x s)) ∗
            (s.regs.r8.toBitVec ↦₆₄ᵣ* x.mw.drop (5 * iOf x s))) ∗
          (s.regs.r9.toBitVec ↦₆₄ᵣ* x.cw)) ∗ R))
    | .eta => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((ROCells x.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.hdr) ∗
          ((shMembers x.hdr ↦₆₄ᵣ* x.mw.take (5 * iOf x s)) ∗
            (s.regs.r8.toBitVec ↦₆₄ᵣ* x.mw.drop (5 * iOf x s))) ∗
          (s.regs.r9.toBitVec ↦₆₄ᵣ* x.cw)) ∗ R))
    | .next => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        ((ROCells x.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.hdr) ∗
          ((shMembers x.hdr ↦₆₄ᵣ* x.mw.take (5 * iOf x s)) ∗
            (s.regs.r8.toBitVec ↦₆₄ᵣ* x.mw.drop (5 * iOf x s))) ∗
          (s.regs.r9.toBitVec ↦₆₄ᵣ* x.cw)) ∗ R))
  meas
    | .entry => fun _ => 4 * 2 ^ 64
    | .loop => fun s => 4 * s.regs.rcx.toBitVec.toNat
    | .proj => fun s => 4 * s.regs.rcx.toBitVec.toNat - 1
    | .eta => fun s => 4 * s.regs.rcx.toBitVec.toNat - 2
    | .next => fun s => 4 * s.regs.rcx.toBitVec.toNat - 3

/-! ## Field lemmas (the loads' normal form) -/

omit [XHost] in
theorem lo32_drop (ws : List (BitVec 64)) (n j : Nat) :
    BitVec.setWidth 32 ((ws.drop n).getD j 0#64 >>> 0) = lo32 ws (n + j) := by
  rw [BitVec.ushiftRight_zero, getD_drop']

omit [XHost] in
theorem hi32_drop (ws : List (BitVec 64)) (n j : Nat) :
    BitVec.setWidth 32 ((ws.drop n).getD j 0#64 >>> 32) = hi32 ws (n + j) := by
  rw [getD_drop']

omit [XHost] in
theorem sw32_sw64 (v : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans this (by decide)), Nat.mod_eq_of_lt this]

omit [XHost] in
theorem toNat_eq_of {a b : BitVec 32} (h : a = b) : a.toNat = b.toNat := congrArg BitVec.toNat h

/-! ## The regions -/

set_option maxHeartbeats 2000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mfC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrS⟩ := hpre
  have hargs' := hargs
  obtain ⟨hdi, hsi, hS, hfl⟩ := hargs'
  simp only [mfC] at hmem hacc ⊢
  refine wpS_conseq (M' := SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
    ((ROCells x.R ∗ (s.regs.rdi.toBitVec ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗
      (shCtors x.hdr ↦₆₄ᵣ* x.cw)) ∗ R))) (fun m' h => by
    rw [hdi]
    exact SepProp.Satisfies.mono (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (take3 hS.hdrIn hS.mwIn hS.cwIn))) h) ?_
  clear hmem
  have hra : RdOK s.regs.rdi.toBitVec (8 * x.hdr.length) := hdi ▸ ROAcc.rd hacc hS.hdrIn
  have hl9 : x.hdr.length = 9 := hS.hlen
  have hK : (lo32 x.hdr 0).toNat = x.p.k := hS.k
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hK]; exact BitVec.isLt _
  have hcx : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).toNat = x.p.k := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), BitVec.ushiftRight_zero]; exact hK
  xrun hk
  ·
    have hne : (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) == 0#64) = false := by
      assumption
    have hpos : 0 < (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    xcut .loop
    · unfold Base
      refine ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrS, hpos, by rw [hcx]; exact Nat.le_refl _, ?_, ?_, rfl, ?_,
        ?_⟩
      · simp only [iOf, hcx, Nat.sub_self]; rfl
      · simp only [iOf, hcx, Nat.sub_self, Nat.mul_zero]; simp
      · rw [sw32_sw64, BitVec.ushiftRight_zero]
      · intro j _ _ h; simp only [iOf, hcx, Nat.sub_self] at h; exact absurd h (Nat.not_lt_zero _)
    · simp only [iOf, hcx, Nat.sub_self, Nat.mul_zero, List.take_zero, List.drop_zero, pointsToWords64RO_nil,
        SepProp.emp_sepConj]
      xsep hm
    · have := (BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0))).isLt
      omega
  ·
    have hz : BitVec.setWidth 64 (BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0)) = 0#64 := by assumption
    have h0 : x.p.k = 0 := by rw [← hcx, hz]; rfl
    xend
    rw [hdi, hsp] at hm
    refine mf_ret (by rw [hsp]) hdf hsaved hkept ?_ (SepProp.Satisfies.mono (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (give3 hS.hdrIn hS.mwIn hS.cwIn))) hm)
    exact mfOK_of (fun j h1 _ => absurd h1 (by simp only [BlockShape.k] at h0; omega))

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mfC.Outcome 0 x R ra t) .loop := by
  xenter hk
  have hB := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hS, hfl⟩, hacc, hrS, hcx0, hcxle, hdx, hr8, hr9, hr10, hdone⟩ := hpre
  have hmk : x.mw.length = 5 * x.p.k := hS.mlen
  have hil : iOf x s < x.p.k := by simp only [iOf]; omega
  have hra : RdOK s.regs.rdi.toBitVec (8 * x.hdr.length) := hdi ▸ ROAcc.rd hacc hS.hdrIn
  have hl9 : x.hdr.length = 9 := hS.hlen
  have hr8' : RdOK s.regs.r8.toBitVec (8 * (x.mw.drop (5 * iOf x s)).length) := by
    rw [hr8, List.length_drop]; exact (ROAcc.rd hacc hS.mwIn).sub _ _ (by omega)
  have hlm : 5 ≤ (x.mw.drop (5 * iOf x s)).length := by simp only [List.length_drop]; omega
  have hr9' : RdOK s.regs.r9.toBitVec (8 * x.cw.length) := hr9 ▸ ROAcc.rd hacc hS.cwIn
  have hilm : iOf x s < x.p.members.length := hil
  have hms := hS.mem (iOf x s) hilm
  have hflk := hS.fl x.fl hfl
  have hilf : iOf x s < x.fl.length := by omega
  have hfb := hflk.2 (iOf x s) hilf
  have hK : (lo32 x.hdr 0).toNat = x.p.k := hS.k
  generalize hD : List.drop (5 * iOf x s) x.mw = D at hmem hr8' hlm ⊢
  xstep 13
  rotate_right
  ·
    have e2 : s.regs.rdx.toBitVec = 0#64 := by assumption
    have e3 : BitVec.setWidth 32 (x.hdr.getD 0 0#64 >>> 0) = 1#32 := by assumption
    have e4 : (BitVec.setWidth 32 s.regs.r10.toBitVec &&& 2#32 == 0#32) = false := by assumption
    have e5 : BitVec.setWidth 32 (D.getD 2 0#64 >>> 32) = 1#32 := by assumption
    have e5' := e5
    rw [← hD, hi32_drop] at e5'
    have hc1 : (x.p.members[iOf x s]).ctors.length = 1 := by rw [← hms.nctors]; exact toNat_eq_of e5'
    have hcb2 : 3 * (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat + 3 ≤ x.cw.length := by
      have := hms.cbound; rw [hc1] at this; rw [← hD, lo32_drop]; exact this
    have hc32 := (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).isLt
    xstep 1
    generalize hI : BitVec.setWidth 64 (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)) * 24#64 = I
    have hIn : I.toNat = 24 * (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat := by
      have e : (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat % 2 ^ 64 =
          (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat := Nat.mod_eq_of_lt (by omega)
      rw [← hI, BitVec.toNat_mul, BitVec.toNat_setWidth, e]
      simp only [BitVec.toNat_ofNat]; omega
    have hj' : (I.toNat + 8) / 8 = 3 * (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat + 1 := by omega
    have ho' : (I.toNat + 8) % 8 = 0 := by omega
    have hw' : I.toNat + 8 < 2 ^ 64 := by omega
    have hb' : 3 * (BitVec.setWidth 32 (D.getD 2 0#64 >>> 0)).toNat + 1 < x.cw.length := by omega
    xrun hk
    · xend
      exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
    · rename_i hv
      subst hD
      have hv' : (csNF x.cw (msCtor0 x.mw (iOf x s)).toNat).toNat = 0 := by
        have e := toNat_eq_of hv
        rw [hj', ho', Nat.mul_zero, BitVec.ushiftRight_zero, lo32_drop] at e
        exact e
      rw [hr10] at e4
      have hp := bit_set (n := 1) (by decide) (by decide) e4
      rw [BitVec.ushiftRight_zero] at e3
      have hi0 : iOf x s = 0 := by rw [← hdx, e2]; rfl
      have hk1 : x.p.k = 1 := hK.symm.trans (toNat_eq_of e3)
      have hpr : x.p.isProp = true := (hS.isProp : (lo32 x.hdr 3).getLsbD 1 = x.p.isProp).symm.trans hp
      xcut .proj
      · refine ⟨hB, ?_, fun h1 h2 _ => ⟨hc1, hi0, hk1, hpr, fun h0 => ?_⟩⟩
        · show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
            ((List.drop (5 * iOf x s) x.mw).getD 4 0#64 >>> 0))) = msFlags x.mw (iOf x s)
          rw [sw32_sw64, lo32_drop]
        · have := (hms.ctor 0 h0).2
          rw [Nat.add_zero, hv'] at this
          exact this.symm
      · xsep hm
      · omega
  ·
    subst hD
    have h1 : BitVec.setWidth 32 ((List.drop (5 * iOf x s) x.mw).getD 4 0#64 >>> 0) &&& 1024#32 = 0#32 := by
      assumption
    rw [lo32_drop] at h1
    have hb := bit_clear (n := 10) (by decide) (by decide) h1
    xcut .proj
    · refine ⟨hB, ?_, fun h1 h2 hk => absurd (hb.symm.trans (hfb.2.1.trans hk)) Bool.false_ne_true⟩
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
        ((List.drop (5 * iOf x s) x.mw).getD 4 0#64 >>> 0))) = msFlags x.mw (iOf x s)
      rw [sw32_sw64, lo32_drop]
    · xsep hm
    · omega
  all_goals
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩

set_option maxHeartbeats 2000000 in
theorem r_proj {k : Nat} (hk : XInfixAt code k) (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mfC.Outcome 0 x R ra t) .proj := by
  xenter hk
  obtain ⟨hB, hax, hK⟩ := hpre
  have hB' := hB
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hS, hfl⟩, hacc, hrS, hcx0, hcxle, hdx, hr8, hr9, hr10, hdone⟩ := hB'
  have hmk : x.mw.length = 5 * x.p.k := hS.mlen
  have hil : iOf x s < x.p.k := by simp only [iOf]; omega
  have hr8' : RdOK s.regs.r8.toBitVec (8 * (x.mw.drop (5 * iOf x s)).length) := by
    rw [hr8, List.length_drop]; exact (ROAcc.rd hacc hS.mwIn).sub _ _ (by omega)
  have hlm : 5 ≤ (x.mw.drop (5 * iOf x s)).length := by simp only [List.length_drop]; omega
  have hilm : iOf x s < x.p.members.length := hil
  have hms := hS.mem (iOf x s) hilm
  have hflk := hS.fl x.fl hfl
  have hilf : iOf x s < x.fl.length := by omega
  have hfb := hflk.2 (iOf x s) hilf
  unfold FlagsAt at hax
  generalize hD : List.drop (5 * iOf x s) x.mw = D at hmem hr8' hlm ⊢
  xrun hk
  ·
    subst hD
    have h1 : BitVec.setWidth 32 s.regs.rax.toBitVec &&& 2048#32 = 0#32 := by assumption
    rw [hax] at h1
    have hb := bit_clear (n := 11) (by decide) (by decide) h1
    xcut .eta
    · exact ⟨hB, hax, fun h1 h2 => ⟨hK h1 h2, fun hp => absurd (hb.symm.trans (hfb.2.2.1.trans hp))
        Bool.false_ne_true⟩⟩
    · xsep hm
    · omega
  · subst hD
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  · subst hD
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  · subst hD
    xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    subst hD
    have h1 : BitVec.setWidth 32 ((List.drop (5 * iOf x s) x.mw).getD 2 0#64 >>> 32) = 1#32 := by assumption
    have h2 : BitVec.setWidth 32 ((List.drop (5 * iOf x s) x.mw).getD 1 0#64 >>> 32) = 0#32 := by assumption
    have h3 : BitVec.setWidth 32 s.regs.rax.toBitVec &&& 512#32 = 0#32 := by assumption
    rw [hi32_drop] at h1 h2
    rw [hax] at h3
    have hb := bit_clear (n := 9) (by decide) (by decide) h3
    have hn1 : (x.p.members[iOf x s]).ctors.length = 1 := by rw [← hms.nctors]; exact toNat_eq_of h1
    have hn0 : (x.p.members[iOf x s]).nIdx = 0 := by rw [← hms.nidx]; exact toNat_eq_of h2
    xcut .eta
    · exact ⟨hB, hax, fun h1 h2 => ⟨hK h1 h2, fun _ => ⟨hn1, hn0, hfb.1.symm.trans hb⟩⟩⟩
    · xsep hm
    · omega

set_option maxHeartbeats 2000000 in
theorem r_eta {k : Nat} (hk : XInfixAt code k) (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mfC.Outcome 0 x R ra t) .eta := by
  xenter hk
  obtain ⟨hB, hax, hKP⟩ := hpre
  have hB' := hB
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hsi, hS, hfl⟩, hacc, hrS, hcx0, hcxle, hdx, hr8, hr9, hr10, hdone⟩ := hB'
  have hil : iOf x s < x.p.k := by simp only [iOf]; omega
  have hflk := hS.fl x.fl hfl
  have hilf : iOf x s < x.fl.length := by omega
  have hfb := hflk.2 (iOf x s) hilf
  unfold FlagsAt at hax
  xrun hk
  ·
    have h1 : BitVec.setWidth 32 s.regs.rax.toBitVec &&& 4096#32 = 0#32 := by assumption
    rw [hax] at h1
    have hb := bit_clear (n := 12) (by decide) (by decide) h1
    xcut .next
    · exact ⟨hB, fun h1 h2 => ⟨(hKP h1 h2).1, (hKP h1 h2).2, fun he => absurd
        (hb.symm.trans (hfb.2.2.2.1.trans he)) Bool.false_ne_true⟩⟩
    · xsep hm
    · omega
  · xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  · xend
    exact Or.inr ⟨⟨GiveUp.reject, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, end_mem hm⟩
  ·
    have h1 : (BitVec.setWidth 32 s.regs.rax.toBitVec &&& 2048#32 == 0#32) = false := by assumption
    have h2 : BitVec.setWidth 32 s.regs.rsi.toBitVec = 0#32 := by assumption
    rw [hax] at h1
    have hb := bit_set (n := 11) (by decide) (by decide) h1
    have hr : x.isRec = false := by
      have e := hsi
      rw [h2] at e
      cases hc : x.isRec
      · rfl
      · rw [hc] at e; exact absurd e (by decide)
    xcut .next
    · exact ⟨hB, fun h1 h2 => ⟨(hKP h1 h2).1, (hKP h1 h2).2, fun _ => ⟨hfb.2.2.1.symm.trans hb, hr⟩⟩⟩
    · xsep hm
    · omega

set_option maxHeartbeats 2000000 in
theorem r_next {k : Nat} (hk : XInfixAt code k) (x : MFArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (mfC.Outcome 0 x R ra t) .next := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrS, hcx0, hcxle, hdx, hr8, hr9, hr10, hdone⟩, hok⟩ := hpre
  have hargs' := hargs
  obtain ⟨hdi, hsi, hS, hfl⟩ := hargs'
  have hmk : x.mw.length = 5 * x.p.k := hS.mlen
  have hil : iOf x s < x.p.k := by simp only [iOf]; omega
  have hK : (lo32 x.hdr 0).toNat = x.p.k := hS.k
  have hk32 : x.p.k < 2 ^ 32 := by rw [← hK]; exact BitVec.isLt _
  have hflk := hS.fl x.fl hfl
  have hcx1 : (s.regs.rcx.toBitVec - 1#64).toNat = s.regs.rcx.toBitVec.toNat - 1 := by
    have := s.regs.rcx.toBitVec.isLt
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hjs : x.p.k - (s.regs.rcx.toBitVec.toNat - 1) = iOf x s + 1 := by simp only [iOf]; omega
  have h5 : 5 * iOf x s + 5 ≤ x.mw.length := by omega
  have hiOf : iOf x s = x.p.k - s.regs.rcx.toBitVec.toNat := rfl
  have hdone' : ∀ j (h1 : j < x.p.members.length) (h2 : j < x.fl.length), j < iOf x s + 1 →
      MemOK x.p x.isRec j x.p.members[j] x.fl[j] := by
    intro j h1 h2 hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact hdone j h1 h2 h
    · subst h; exact hok h1 h2
  xrun hk
  ·
    have hne : (s.regs.rcx.toBitVec - 1#64 == 0#64) = false := by assumption
    have hpos : 0 < (s.regs.rcx.toBitVec - 1#64).toNat := by
      have := beq_eq_false_iff_ne.1 hne
      rcases Nat.eq_zero_or_pos (s.regs.rcx.toBitVec - 1#64).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) this
      · exact h
    xcut .loop
    · unfold Base
      simp only [iOf, hcx1, hjs]
      refine ⟨hsp, hsaved, hdf, hkept, hargs, hacc, hrS, by rw [hcx1] at hpos; exact hpos, by omega, ?_, ?_, hr9,
        hr10, ?_⟩
      · rw [BitVec.toNat_add, hdx]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hr8, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · intro j h1 h2 hj; exact hdone' j h1 h2 (by simpa [iOf] using hj)
    · simp only [iOf, hcx1, hjs]
      rw [hr8, ← mw_step _ _ _ h5]
      rw [hr8] at hm
      xsep hm
    · rw [hcx1]; omega
  ·
    have hz : s.regs.rcx.toBitVec - 1#64 = 0#64 := by assumption
    have hj1 : iOf x s + 1 = x.p.k := by
      have h0 : (s.regs.rcx.toBitVec - 1#64).toNat = 0 := by rw [hz]; rfl
      rw [hcx1] at h0; simp only [iOf]; omega
    xend
    rw [hdi, hr8, hr9, mw_join (shMembers x.hdr) x.mw (iOf x s) (by omega), hsp] at hm
    refine mf_ret (by rw [hsp]) hdf hsaved hkept ?_ (SepProp.Satisfies.mono (SepProp.sepConj_mono_right
      (SepProp.sepConj_mono_left (give3 hS.hdrIn hS.mwIn hS.cwIn))) hm)
    refine mfOK_of (fun j h1 h2 => hdone' j h1 h2 ?_)
    simp only [BlockShape.k] at hj1; omega

/-- **`ib_member_flags_check` meets its contract** `mfC` on every host that holds the file's code, at every placement
`k`. -/
theorem member_flags_meets_code {k : Nat} (hk : XInfixAt code k) :
    mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t | .proj => r_proj hk x R ra t
         | .eta => r_eta hk x R ra t | .next => r_next hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`ib_member_flags_check` meets `mfC` at every placement of the pinned text**. -/
theorem ib_member_flags_check_meets {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F11Drv1.fn.ib_member_flags_check k) :
    mfC.Meets 0 (Kraken.Labels.label! "ib_member_flags_check") :=
  member_flags_meets_code (MemberFlagsCheckCode.code_eq_text ▸ hk)

end ConLecheX86.Prove.F11.Drv.MemberFlagsCheck
