import ConLecheX86.F2.Prove.F11.Nest.Frame
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F9.CrCode
import ConLecheX86.F2.Prove.F9.CrSpec
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Prove.F9.ResolveC
import ConLecheX86.F2.Prove.F9.UcCrForm
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Frame.I
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Frame

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest ConLecheX86.F2.Prove.F11.Nest.Frame
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestFrame)

variable [XHost] (T : TierI) (c : Nat) (nd f : Nat) {EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V}

/-! ## The `.names` memory, the group's record opened -/

/-- The `.names` cut's memory without the group's record (`b` = `rbp`, `rsp`). -/
def NRest (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) (b rsp : BitVec 64)
    (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64)) : SepProp :=
  FrameF ra t b w ∗ ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb rtj x.rl ∗
    (NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ KeyPRO x.a.K x.a.key x.a.nPc ∗
      NsCells x.a.C x.a.ns) ∗
    NamesOut x.rt x.a.grp.length ws ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R)

/-- The group's record, given its words. -/
theorem grp_close {G : BitVec 64} {grp : List (Handle × Handle)} {gw : List (BitVec 64)}
    (hf : GrpFacts G grp gw) : ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) ⊢ GrpRO G grp := by
  unfold GrpRO
  exact entails_trans (pure_intro (φ := GrpFacts G grp gw) hf)
    (sepExists_intro (P := fun ws => ⌜GrpFacts G grp ws⌝ ∗
      ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* ws))) gw)

/-- **The `.names` memory opened**: the group's words `gw` with their facts. -/
theorem names_open {x : IArgs T NFA} {R : SepProp} {ra : Int64} {t : MachineData} {b rsp : BitVec 64}
    {ws : List (BitVec 32)} {rtj : BitVec 64} {w : List (BitVec 64)} {m : DataMem}
    (hm : m ⊨ FrameF ra t b w ∗ ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb rtj x.rl ∗ (XC T x ∗ NsCells x.a.C x.a.ns) ∗ NamesOut x.rt x.a.grp.length ws ∗
      memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R)) :
    ∃ gw, GrpFacts x.a.G x.a.grp gw ∧
      m ⊨ ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
        NRest T x R ra t b rsp ws rtj w :=
  sat_grpRO (SepProp.Satisfies.mono (by simp only [NRest, XC]; xent) hm)

/-- **The `.names` memory closed again.** -/
theorem names_close {x : IArgs T NFA} {R : SepProp} {ra : Int64} {t : MachineData} {b rsp : BitVec 64}
    {ws : List (BitVec 32)} {rtj : BitVec 64} {w : List (BitVec 64)} {gw : List (BitVec 64)}
    (hf : GrpFacts x.a.G x.a.grp gw) :
    ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
        NRest T x R ra t b rsp ws rtj w ⊢
      FrameF ra t b w ∗ ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
        IbRoom x.S x.rb rtj x.rl ∗ (XC T x ∗ NsCells x.a.C x.a.ns) ∗ NamesOut x.rt x.a.grp.length ws ∗
        memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R) := by
  refine entails_trans (sepConj_mono_left (grp_close hf)) ?_
  simp only [NRest, XC]
  xent

omit [XHost] in
/-- One word of the group's entries, at the address `e` of entry `i`. -/
theorem grp_cell (G e : BitVec 64) (gw : List (BitVec 64)) (i : Nat) (hi : i < gw.length)
    (he : e = G + 8#64 + BitVec.ofNat 64 (8 * i)) :
    ((G + 8#64) ↦₆₄ᵣ* gw) = (e ↦₆₄ᵣ gw.getD i 0#64) ∗
      (((G + 8#64) ↦₆₄ᵣ* gw.take i) ∗ ((e + 8#64) ↦₆₄ᵣ* gw.drop (i + 1))) := by
  rw [wordsRO_split (G + 8#64) gw i, List.drop_eq_getElem_cons hi, pointsToWords64RO_cons, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi), ← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, sepConj_left_comm]

omit [XHost] in
/-- One cell of the names list, at the address `e` of cell `i`. -/
theorem names_cell (rt e : BitVec 64) (ws : List (BitVec 32)) (i : Nat) (hi : i < ws.length)
    (he : e = rt + BitVec.ofNat 64 (4 * i)) :
    X86WP.Heap.pointsToWords32 rt ws = (e ↦₃₂ ws.getD i 0#32) ∗
      (X86WP.Heap.pointsToWords32 rt (ws.take i) ∗ X86WP.Heap.pointsToWords32 (e + 4#64) (ws.drop (i + 1))) := by
  subst he; exact X86WP.Heap.WordList.words32_cell rt ws i hi

omit [XHost] in
/-- The names list after the write of cell `i`, at the address `e` of cell `i`. -/
theorem names_cell_set (rt e : BitVec 64) (ws : List (BitVec 32)) (i : Nat) (v : BitVec 32) (hi : i < ws.length)
    (he : e = rt + BitVec.ofNat 64 (4 * i)) :
    X86WP.Heap.pointsToWords32 rt (ws.set i v) = (e ↦₃₂ v) ∗
      (X86WP.Heap.pointsToWords32 rt (ws.take i) ∗ X86WP.Heap.pointsToWords32 (e + 4#64) (ws.drop (i + 1))) := by
  subst he; exact (X86WP.Heap.WordList.words32_cell_set rt ws i hi v).symm

/-! ## The `.names` exit: the KEY and its parameters opened -/

/-- The `.names` memory without the group's record and the KEY. -/
def XRest (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) (b rsp : BitVec 64)
    (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64)) : SepProp :=
  FrameF ra t b w ∗ ((KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb rtj x.rl ∗
    (NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ NsCells x.a.C x.a.ns) ∗
    NamesOut x.rt x.a.grp.length ws ∗ memRegion x.lo (rsp.toNat - x.lo.toNat)) ∗ R)

/-- The facts `KeyPRO` carries about its words. -/
def KeyFacts (A : BitVec 64) (k : NestKey) (nPc : Nat) (kw : List (BitVec 64)) : Prop :=
  (kw.length = 3 ∧ (lo32 kw 0).toNat = k.cname ∧ (hi32 kw 0).toNat = k.lvls ∧ (lo32 kw 2).toNat = k.ds.length ∧
    RdOK A 24) ∧ (hi32 kw 2).toNat = nPc

theorem sat_keyPRO {A : BitVec 64} {k : NestKey} {nPc : Nat} {Q : SepProp} {m : DataMem}
    (h : m ⊨ KeyPRO A k nPc ∗ Q) :
    ∃ kw, KeyFacts A k nPc kw ∧ m ⊨ ((A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds) ∗ Q := by
  unfold KeyPRO at h
  rw [sepExists_sepConj_left] at h
  obtain ⟨kw, hw⟩ := sat_sepExists h
  rw [sepConj_assoc] at hw
  obtain ⟨hf, hm⟩ := sat_pure hw
  exact ⟨kw, hf, hm⟩

theorem sat_hsRO {L : BitVec 64} {hs : List Handle} {Q : SepProp} {m : DataMem} (h : m ⊨ HsRO L hs ∗ Q) :
    ∃ vs : List (BitVec 32), (vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) ∧ m ⊨ (L ↦₃₂ᵣ* vs) ∗ Q := by
  unfold HsRO at h
  rw [sepExists_sepConj_left] at h
  obtain ⟨vs, hw⟩ := sat_sepExists h
  rw [sepConj_assoc] at hw
  obtain ⟨hf, hm⟩ := sat_pure hw
  exact ⟨vs, hf, hm⟩

theorem racc_mono {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- The PROG segment's record opened, from anywhere in the memory (`h` by `xent`, the rest `Q`). -/
theorem progRO_open_ent {M Q : SepProp} {P : BitVec 64} {prog : List NestHole} (h : M ⊢ ProgRO P prog ∗ Q) :
    M ⊢ ∃∗ pw : BitVec 64, ⌜pw.toNat = prog.length ∧ RdOK P 8⌝ ∗
      (((P ↦₆₄ᵣ pw) ∗ HolesNRO (P + 8#64) prog) ∗ Q) := by
  refine entails_trans h ?_
  unfold ProgRO
  rw [sepExists_sepConj]
  refine sepExists_elim fun pw => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun pw : BitVec 64 => ⌜pw.toNat = prog.length ∧ RdOK P 8⌝ ∗
    (((P ↦₆₄ᵣ pw) ∗ HolesNRO (P + 8#64) prog) ∗ Q)) pw)
  simp only [sepConj_assoc]
  exact entails_refl _

/-- An existential of the memory assertion, opened. -/
theorem wpS_sat_ex' {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {X : α → SepProp} (he : P ⊢ ∃∗ x, X x)
    (h : ∀ x, wpS p Q E s (SepProp.Satisfies (X x))) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, ⟨x, hx⟩, hk⟩ := SepProp.Satisfies.mono he hm
  exact h x m ⟨hh, hx, hk⟩

theorem wpS_sat_pure' {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem ce_r14 (s : MachineData) (ra : Int64) : (callEntry s ra).regs.r14 = s.regs.r14 := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem ce_rdi (s : MachineData) (ra : Int64) : (callEntry s ra).regs.rdi = s.regs.rdi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

theorem roomOK_alloc' {b t l : BitVec 64} {n : Nat} (h : IbRoomOK b t l) (hn : n ≤ l.toNat - t.toNat)
    (h8 : n % 8 = 0) : IbRoomOK b (t + BitVec.ofNat 64 n) l ∧ (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
  have hl := l.isLt
  have ht : (t + BitVec.ofNat 64 n).toNat = t.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := h.le2
    rw [Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_, ?_, h.al_lim⟩, ht⟩ <;> rw [ht]
  · have := h.le1; omega
  · have := h.le2; omega
  · have := h.al_top; omega

/-- **The `.names` exit's memory opened**: the KEY's words `kw` and its parameters' cells `vs`. -/
theorem exit_open {x : IArgs T NFA} {R : SepProp} {ra : Int64} {t : MachineData} {b rsp : BitVec 64}
    {ws : List (BitVec 32)} {rtj : BitVec 64} {w gw : List (BitVec 64)} {m : DataMem}
    (hm : m ⊨ ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
      NRest T x R ra t b rsp ws rtj w) :
    ∃ kw, KeyFacts x.a.K x.a.key x.a.nPc kw ∧ ∃ vs : List (BitVec 32),
      (vs.map BitVec.toNat = x.a.key.ds ∧ RdOK (kw.getD 1 0#64) (4 * vs.length)) ∧
      m ⊨ ((x.a.K ↦₆₄ᵣ* kw) ∗ ((kw.getD 1 0#64) ↦₃₂ᵣ* vs)) ∗
        (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
          XRest T x R ra t b rsp ws rtj w) := by
  have h1 : m ⊨ KeyPRO x.a.K x.a.key x.a.nPc ∗ (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗
      ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗ XRest T x R ra t b rsp ws rtj w) :=
    SepProp.Satisfies.mono (by simp only [NRest, XRest]; xent) hm
  obtain ⟨kw, hkf, h2⟩ := sat_keyPRO h1
  have h3 := SepProp.Satisfies.mono (Q := HsRO (kw.getD 1 0#64) x.a.key.ds ∗ ((x.a.K ↦₆₄ᵣ* kw) ∗
      (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
        XRest T x R ra t b rsp ws rtj w))) (by xent) h2
  obtain ⟨vs, hvf, h4⟩ := sat_hsRO h3
  exact ⟨kw, hkf, vs, hvf, SepProp.Satisfies.mono (by xent) h4⟩

set_option maxHeartbeats 1000000 in
/-- **The names loop's step** (`i < |grp|`): `namesL[i] := GE_NAME i`, back to `.names (i + 1)`. -/
theorem names_step {k : Nat} (hk : XInfixAt fnIbNestFrame k)
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64))
    (hlt : i < x.a.grp.length) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.names i ws rtj w) := by
  xenter hk
  obtain ⟨hReg, hCom, hwl, hrdx, hi, hN, hrcx, hrsi, hrax, hwsl, hws, hw0, hw1, hw2, hw3, hw4, hreach⟩ := hpre
  have hra : IbRoomAcc x.S x.rt x.rl := hCom.2.2.2.2.2.2.2.2.2.1
  have hrax' := hrax
  refine wpS_conseq (M' := fun m => ∃ gw : List (BitVec 64), ∃ _ : GrpFacts x.a.G x.a.grp gw,
      SepProp.Satisfies (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
        NRest T x R ra t s.regs.rbp.toBitVec s.regs.rsp.toBitVec ws rtj w) m)
    (fun m hm => ?_) (wpS_exists fun gw => wpS_exists fun hgw => ?_)
  · obtain ⟨gw, hf, h2⟩ := names_open T hm
    exact ⟨gw, hf, h2⟩
  have hgl : gw.length = x.a.grp.length := hgw.1
  have hrtN : 4 * x.a.grp.length ≤ x.rl.toNat - x.rt.toNat := by
    have := hreach.2.2.2.2.2.2.2.le2
    unfold round8 at hN; omega
  have hrl := x.rl.isLt
  have hea : s.regs.rax.toBitVec + s.regs.rdx.toBitVec * 4#64 = x.rt + BitVec.ofNat 64 (4 * i) := by
    rw [hrax]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hrdx]; simp only [BitVec.toNat_ofNat]; omega
  have hwr : WrOK (s.regs.rax.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 := by
    rw [hea]; exact hra.2.2.2.sub (4 * i) 4 (by omega)
  have hg8 := hgw.2.2.2
  have hrd : RdOK s.regs.rsi.toBitVec 4 := by
    have := hgw.2.2.1.sub (8 + 8 * i) 4 (by omega)
    rwa [show x.a.G + BitVec.ofNat 64 (8 + 8 * i) = s.regs.rsi.toBitVec by
      rw [hrsi, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
  simp only [NRest, FrameF, NamesOut]
  rw [grp_cell x.a.G s.regs.rsi.toBitVec gw i (by omega) hrsi,
    names_cell x.rt _ ws i (by omega) hea]
  xrun hk
  case ht =>
    exfalso
    have h : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have h2 : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true :=
      (BitVec.ult_iff_lt).2 (by rw [BitVec.lt_def, hrdx, hrcx]; exact hlt)
    rw [h] at h2; exact Bool.false_ne_true h2
  have hv : BitVec.setWidth 32 (gw.getD i 0#64) = BitVec.ofNat 32 (x.a.grp[i]).1 := by
    have h2 : (BitVec.setWidth 32 (gw.getD i 0#64)).toNat = (x.a.grp[i]).1 := (hgw.2.1 i hlt).1
    have h3 := (BitVec.setWidth 32 (gw.getD i 0#64)).isLt
    rw [h2] at h3
    apply BitVec.eq_of_toNat_eq
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3]
  xcut (.names (i + 1) (ws.set i (BitVec.setWidth 32 (gw.getD i 0#64))) rtj w)
  · refine ⟨hReg, hCom, hwl, ?_, by omega, hN, hrcx, ?_, hrax', hwsl, ?_, hw0, hw1, hw2,
      hw3, hw4, hreach⟩
    · rw [BitVec.toNat_add, hrdx]; simp only [BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq
      rw [hrsi]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [List.take_add_one, List.take_add_one, List.take_set_of_le (Nat.le_refl i), hws, List.map_append,
        List.getElem?_set_self (by omega), List.getElem?_map, List.getElem?_eq_getElem hlt, hv]
      rfl
  · refine SepProp.Satisfies.mono (names_close T (b := s.regs.rbp.toBitVec) (rsp := s.regs.rsp.toBitVec) hgw) ?_
    simp only [NRest, FrameF, NamesOut]
    rw [grp_cell x.a.G s.regs.rsi.toBitVec gw i (by omega) hrsi, names_cell_set x.rt _ ws i _ (by omega) hea]
    xsep hm
  · show 2 ^ 67 - (i + 1) < 2 ^ 67 - i
    omega

theorem wpS_sat_conv' {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ P') (h : wpS p Q E s (SepProp.Satisfies P')) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  exact h m (SepProp.Satisfies.mono he hm)

/-- A list of u32 cells closed to `HsRO`, given its facts. -/
theorem hs_close {L : BitVec 64} {hs : List Handle} {vs : List (BitVec 32)}
    (hf : vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) : (L ↦₃₂ᵣ* vs) ⊢ HsRO L hs := by
  unfold HsRO
  exact entails_trans (pure_intro (φ := vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)) hf)
    (sepExists_intro (P := fun vs : List (BitVec 32) => ⌜vs.map BitVec.toNat = hs ∧ RdOK L (4 * vs.length)⌝ ∗
      (L ↦₃₂ᵣ* vs)) vs)

/-- The KEY's three words, as one list. -/
theorem key_cells (A k0 k1 k2 : BitVec 64) :
    (A ↦₆₄ᵣ k0 ∗ (A + 8#64) ↦₆₄ᵣ k1 ∗ (A + 16#64) ↦₆₄ᵣ k2) ⊢ (A ↦₆₄ᵣ* [k0, k1, k2]) := by
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
    show A + 8#64 + 8#64 = A + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact entails_refl _

/-- The KEY's record closed again, given its three words and its parameters' cells. -/
theorem key_close {A : BitVec 64} {k : NestKey} {nPc : Nat} {k0 k1 k2 : BitVec 64} {vs : List (BitVec 32)}
    (hf : KeyFacts A k nPc [k0, k1, k2]) (hv : vs.map BitVec.toNat = k.ds ∧ RdOK k1 (4 * vs.length)) :
    ((A ↦₆₄ᵣ k0 ∗ (A + 8#64) ↦₆₄ᵣ k1 ∗ (A + 16#64) ↦₆₄ᵣ k2) ∗ (k1 ↦₃₂ᵣ* vs)) ⊢ KeyPRO A k nPc := by
  refine entails_trans (sepConj_mono (key_cells A k0 k1 k2) (hs_close (L := k1) (hs := k.ds) hv)) ?_
  unfold KeyPRO
  exact entails_trans (pure_intro (φ := KeyFacts A k nPc [k0, k1, k2]) hf)
    (sepExists_intro (P := fun kw : List (BitVec 64) => ⌜KeyFacts A k nPc kw⌝ ∗
      ((A ↦₆₄ᵣ* kw) ∗ HsRO (kw.getD 1 0#64) k.ds)) [k0, k1, k2])

/-- The PROG segment's record closed again, given its length word. -/
theorem prog_close {P : BitVec 64} {prog : List NestHole} {pw : BitVec 64}
    (hf : pw.toNat = prog.length ∧ RdOK P 8) : ((P ↦₆₄ᵣ pw) ∗ HolesNRO (P + 8#64) prog) ⊢ ProgRO P prog := by
  unfold ProgRO
  exact entails_trans (pure_intro (φ := pw.toNat = prog.length ∧ RdOK P 8) hf)
    (sepExists_intro (P := fun w : BitVec 64 => ⌜w.toNat = prog.length ∧ RdOK P 8⌝ ∗
      ((P ↦₆₄ᵣ w) ∗ HolesNRO (P + 8#64) prog)) pw)

/-- Two pure facts taken out of a split assertion. -/
theorem two_pure_elim {A B : Prop} {P Q R : SepProp} (h : A → B → P ∗ Q ⊢ R) : (⌜A⌝ ∗ P) ∗ (⌜B⌝ ∗ Q) ⊢ R := by
  rw [sepConj_assoc]; refine pure_elim fun hA => ?_
  rw [sepConj_left_comm]; exact pure_elim fun hB => h hA hB

/-- The words of a PROG segment's holes, read-only, with the rest given up. -/
theorem holes_words : ∀ (H : BitVec 64) (prog : List NestHole),
    HolesNRO H prog ⊢ ∃∗ pw : List (BitVec 64), ⌜pw.length = 4 * prog.length⌝ ∗ ((H ↦₆₄ᵣ* pw) ∗ anyHeap)
  | H, [] => by
    simp only [HolesNRO]
    refine entails_trans ?_ (sepExists_intro (P := fun pw : List (BitVec 64) =>
      ⌜pw.length = 4 * ([] : List NestHole).length⌝ ∗ ((H ↦₆₄ᵣ* pw) ∗ anyHeap)) [])
    refine entails_trans (pure_intro (φ := ([] : List (BitVec 64)).length = 4 * ([] : List NestHole).length)
      rfl) ?_
    rw [pointsToWords64RO_nil, emp_sepConj]
    exact sepConj_mono_right (entails_anyHeap _)
  | H, hl :: hs => by
    simp only [HolesNRO]
    refine entails_trans (sepConj_mono_right (holes_words (H + 32#64) hs)) ?_
    unfold HoleNRO
    rw [sepExists_sepConj]
    refine sepExists_elim fun hw => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun pw' => ?_
    refine two_pure_elim fun hA hB => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun pw : List (BitVec 64) =>
      ⌜pw.length = 4 * (hl :: hs).length⌝ ∗ ((H ↦₆₄ᵣ* pw) ∗ anyHeap)) (hw ++ pw'))
    refine entails_trans ?_ (pure_intro (by simp only [List.length_append, List.length_cons, hA.1.1, hB]; omega))
    rw [X86WP.Heap.WordList.wordsRO_append, hA.1.1, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl]
    exact entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl))
      (sepConj_mono_right (sepConj_anyHeap (HsRO (hw.getD 1 0#64) hl.key.ds)))

theorem holes_dup_open {M Q : SepProp} {H : BitVec 64} {prog : List NestHole} (h : M ⊢ HolesNRO H prog ∗ Q) :
    M ⊢ ∃∗ pw : List (BitVec 64), ⌜pw.length = 4 * prog.length⌝ ∗
      ((H ↦₆₄ᵣ* pw) ∗ ((HolesNRO H prog ∗ anyHeap) ∗ Q)) := by
  refine entails_trans h (entails_trans (sepConj_mono_left (dupRO (roPlain_HolesNRO H prog))) ?_)
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (holes_words H prog))) ?_
  rw [sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim fun pw => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun pw : List (BitVec 64) => ⌜pw.length = 4 * prog.length⌝ ∗
    ((H ↦₆₄ᵣ* pw) ∗ ((HolesNRO H prog ∗ anyHeap) ∗ Q))) pw)
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- An existential brought to the front of the memory assertion (`h` by `xent`, the rest `Q`). -/
theorem ex_front {α : Sort _} {M Q : SepProp} {X : α → SepProp} (h : M ⊢ (∃∗ v, X v) ∗ Q) :
    M ⊢ ∃∗ v, X v ∗ Q := by
  rw [← sepExists_sepConj]; exact h

theorem copyseg0 (P2 : BitVec 64) (pw : List (BitVec 64)) (n g : Nat) (v : BitVec 64)
    (hv : v = BitVec.ofNat 64 (n + g)) :
    (P2 ↦₆₄ v) ∗ memRegion (P2 + BitVec.ofNat 64 8) (32 * (n + g)) ⊢ CopySeg P2 pw n g 0 := by
  subst hv
  unfold CopySeg
  simp only [Nat.zero_div, List.take_zero, pointsToWords64_nil, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
  exact entails_refl _

omit [XHost] in
/-- **What a cut does not carry, dropped from the memory**. `anyHeap` stands
only inside this step, as the name of the dropped part; the cut's memory has none. -/
theorem sat_drop_any {m : DataMem} {L G : SepProp} (hm : m ⊨ L) (h : L ⊢ G ∗ anyHeap) : m ⊨ G := by
  have h2 := SepProp.Satisfies.mono h hm
  rw [sepConj_comm] at h2
  exact SepProp.Satisfies.drop_left h2

omit [XHost] in
/-- The part a cut does not carry (`X` by `xent`) named as `anyHeap`, for `sat_drop_any`. -/
theorem ent_rest_any {L G X : SepProp} (h : L ⊢ G ∗ X) : L ⊢ G ∗ anyHeap :=
  entails_trans h (sepConj_mono_right (entails_anyHeap X))

/-- **The span of the room below the new PROG segment, at `.copy 0`**: the names list (frozen) held twice, one copy
closed to `HsRO`, the other a room of its `4 |grp|` bytes; with the padding `ib_alloc` rounded it to and the room
`ib_family_key_checks` spent `[rtj, rt')`, the room `[rt, rt')`. -/
theorem names_ro_room {rt rtj rt' : BitVec 64} {ws : List (BitVec 32)} {g : Nat} {hs : List Handle}
    (hv : ws.map BitVec.toNat = hs ∧ RdOK rt (4 * ws.length)) (hl : ws.length = g)
    (hN : rt.toNat + round8 (4 * g) = rtj.toNat) (h2 : rtj.toNat ≤ rt'.toNat) :
    ((rt ↦₃₂ᵣ* ws) ∗ memRegion (rt + BitVec.ofNat 64 (4 * g)) (round8 (4 * g) - 4 * g) ∗
        memRegion rtj (rt'.toNat - rtj.toNat)) ⊢
      HsRO rt hs ∗ RoomBytes rt (rt'.toNat - rt.toNat) := by
  have hr8 : 4 * g ≤ round8 (4 * g) := by unfold round8; omega
  have hrtj := rtj.isLt
  refine entails_trans (sepConj_mono_left (Lend.dup (NestN.NctxRet.roPlain_words32RO rt ws))) ?_
  rw [sepConj_assoc]
  refine sepConj_mono (hs_close hv) ?_
  refine entails_trans (sepConj_mono (NestN.NctxRet.roomBytes_of_words32RO ws rt (by omega))
    (sepConj_mono (roomSpan_of_mem _ _) (roomSpan_of_mem _ _))) ?_
  have e1 : rtj.toNat - rt.toNat = 4 * g + (round8 (4 * g) - 4 * g) := by omega
  rw [hl, ← sepConj_assoc, ← roomBytes_split rt (4 * g) (round8 (4 * g) - 4 * g) (by omega), ← e1]
  exact roomSpan_join (by omega) h2

/-- The size word of the new PROG segment: `((|prog| + |grp|) << 5) + 8`, without a wrap. -/
theorem size_word {pw : BitVec 64} {np ng : Nat} (hp : pw.toNat = np) (hsz : 32 * (np + ng) + 8 < 2 ^ 64) :
    ((BitVec.ofNat 64 ng + pw) <<< 5 + 8#64).toNat = 8 + 32 * (np + ng) := by
  have h1 : (BitVec.ofNat 64 ng + pw).toNat = np + ng := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt (a := ng) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem round8_size (n : Nat) : round8 (8 + 32 * n) = 8 + 32 * n := by
  unfold round8; omega

/-- The memory at the call of `ib_family_key_checks` (`b` = `rbp`, `r` = `rsp`, `K` the KEY, `w3` the GRP). -/
def CallMem (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) (b r K : BitVec 64)
    (ws : List (BitVec 32)) (rtj : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64)
    (k0 k1 k2 : BitVec 64) (vs : List (BitVec 32)) (gw : List (BitVec 64)) : SepProp :=
  KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗ IbRoom x.S x.rb rtj x.rl ∗
    (k1 ↦₃₂ᵣ* vs ∗ X86WP.Heap.pointsToWords32 x.rt ws) ∗
    memRegion x.lo (r.toNat - x.lo.toNat) ∗
    (K ↦₆₄ᵣ k0 ∗ (K + 8#64) ↦₆₄ᵣ k1 ∗ (K + 16#64) ↦₆₄ᵣ k2) ∗
    (w3 ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length ∗ (w3 + 8#64) ↦₆₄ᵣ* gw) ∗
    ((b + 232#64) ↦₆₄ ra.toBitVec ∗ (b + 224#64) ↦₆₄ t.regs.rbx.toBitVec ∗
      (b + 216#64) ↦₆₄ t.regs.rbp.toBitVec ∗ (b + 208#64) ↦₆₄ t.regs.r12.toBitVec ∗
      (b + 200#64) ↦₆₄ t.regs.r13.toBitVec ∗ memRegion (b + 72#64) 128 ∗
      b ↦₆₄ w0 ∗ (b + 8#64) ↦₆₄ w1 ∗ (b + 16#64) ↦₆₄ w2 ∗ (b + 24#64) ↦₆₄ w3 ∗ (b + 32#64) ↦₆₄ w4 ∗
      (b + 40#64) ↦₆₄ w5 ∗ (b + 48#64) ↦₆₄ w6 ∗ (b + 56#64) ↦₆₄ w7 ∗ (b + 64#64) ↦₆₄ w8) ∗
    ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ NsCells x.a.C x.a.ns) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length))
        (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length)) ∗ R

/-- The memory after the call of `ib_family_key_checks`: `CallMem` at the image `x'`, the fuel `φ'`, the room's
top `rt'`, with the callee's garbage `[rtj, rt')`. -/
def TailMem (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData) (b r K : BitVec 64)
    (ws : List (BitVec 32)) (rtj rt' : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64)
    (k0 k1 k2 : BitVec 64) (vs : List (BitVec 32)) (gw : List (BitVec 64)) (x' : KImg T.V) (φ' : Nat) :
    SepProp :=
  KCells T.V x.S x.B x' ∗ KnotWords x.S x.lim φ' false ∗ IbRoom x.S x.rb rt' x.rl ∗
    ((k1 ↦₃₂ᵣ* vs ∗ X86WP.Heap.pointsToWords32 x.rt ws) ∗ memRegion rtj (rt'.toNat - rtj.toNat)) ∗
    memRegion x.lo (r.toNat - x.lo.toNat) ∗
    (K ↦₆₄ᵣ k0 ∗ (K + 8#64) ↦₆₄ᵣ k1 ∗ (K + 16#64) ↦₆₄ᵣ k2) ∗
    (w3 ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length ∗ (w3 + 8#64) ↦₆₄ᵣ* gw) ∗
    ((b + 232#64) ↦₆₄ ra.toBitVec ∗ (b + 224#64) ↦₆₄ t.regs.rbx.toBitVec ∗
      (b + 216#64) ↦₆₄ t.regs.rbp.toBitVec ∗ (b + 208#64) ↦₆₄ t.regs.r12.toBitVec ∗
      (b + 200#64) ↦₆₄ t.regs.r13.toBitVec ∗ memRegion (b + 72#64) 128 ∗
      b ↦₆₄ w0 ∗ (b + 8#64) ↦₆₄ w1 ∗ (b + 16#64) ↦₆₄ w2 ∗ (b + 24#64) ↦₆₄ w3 ∗ (b + 32#64) ↦₆₄ w4 ∗
      (b + 40#64) ↦₆₄ w5 ∗ (b + 48#64) ↦₆₄ w6 ∗ (b + 56#64) ↦₆₄ w7 ∗ (b + 64#64) ↦₆₄ w8) ∗
    ((NctxFix x.a.C x.a.ctx x.a.nh ∗ ProgRO x.a.P x.a.prog ∗ NsCells x.a.C x.a.ns) ∗
      memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length))
        (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length)) ∗ R

set_option maxHeartbeats 1000000 in
/-- **The `.names` exit after `ib_family_key_checks` returned** (16 instructions): the size word, the call of
`ib_alloc` for the new PROG segment, its slot and its header, into `.copy 0`. Takes the size bound
`32 (|prog| + |grp|) + 8 < 2^64` (`hsz`; from `Common`, I6). -/
theorem names_tail {k : Nat} (hk : XInfixAt fnIbNestFrame k)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64)
    (s0 s2 : MachineData) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64)
    (k0 k1 k2 : BitVec 64) (vs : List (BitVec 32)) (gw : List (BitVec 64)) (b r K : BitVec 64)
    (hb : s2.regs.rbp.toBitVec = b) (hr : s2.regs.rsp.toBitVec = r) (hK : K = x.a.K)
    (hReg : Regs T x t s2) (hCom : Common T nd f x t) (hil : i ≤ x.a.grp.length)
    (hsz : 32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64)
    (hw0 : w0 = BitVec.ofNat 64 x.a.fuel) (hw1 : w1 = x.a.P) (hw2 : w2 = BitVec.ofNat 64 x.a.hi)
    (hw3 : w3 = x.a.G) (hw4 : w4 = x.rt)
    (hgw : GrpFacts x.a.G x.a.grp gw) (hkw : KeyFacts x.a.K x.a.key x.a.nPc [k0, k1, k2])
    (hvs : List.map BitVec.toNat vs = x.a.key.ds ∧ RdOK k1 (4 * vs.length))
    (hwsv : ws = (x.a.grp.map (·.1)).map (BitVec.ofNat 32)) (hRt : RdOK x.rt (4 * ws.length))
    (hmod : @familyKeyChecksF2 RState T.I x.a.mode x.fe x.a.hi x.a.key.lvls (vs.map BitVec.toNat)
      (ws.map BitVec.toNat) x.σ = .ok ((), σ'))
    (hrep' : KRep T.V x.fe x' σ') (hgeom : IGeom T x.x x') (hacc' : KAcc T.V x.S x.B x')
    (hext : x.σ.store.Ext σ'.store) (hφ' : φ' ≤ x.φ) (hext_pk : ConLecheX86.F2.Prove.F7.KPadsKept x.σ.store σ'.store x.x.img x'.img) (hrt1 : x.rt.toNat ≤ rt'.toNat)
    (hroom' : IbRoomOK x.rb rt' x.rl)
    (hN : x.rt.toNat + round8 (4 * x.a.grp.length) = rtj.toNat) (hrtj : rtj.toNat ≤ rt'.toNat)
    (henv' : x'.env = x.x.env) :
    wpS (List.drop 9 ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33)
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b31 + List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b32 +
          List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33)) s'
        ((cuts T EL nd f x R ra t).Tgt ((nfCf T nd f).Outcome 0 x R ra t)
          (Cut.meas T x (Cut.names i ws rtj [w0, w1, w2, w3, w4, w5, w6, w7, w8]) s0)))
      (fun a s' => Runs a s'
        ((cuts T EL nd f x R ra t).Tgt ((nfCf T nd f).Outcome 0 x R ra t)
          (Cut.meas T x (Cut.names i ws rtj [w0, w1, w2, w3, w4, w5, w6, w7, w8]) s0)))
      s2 (SepProp.Satisfies (TailMem T x R ra t b r K ws rtj rt' w0 w1 w2 w3 w4 w5 w6 w7 w8 k0 k1 k2 vs gw x'
        φ')) := by
  subst hb hr hK hw0 hw1 hw2 hw3 hw4
  conv in List.drop 9 ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33 => simp only [ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33, List.drop_succ_cons, List.drop_zero]
  obtain ⟨hc14, -, hc16, -, hcarea, hclim, hcslack, -, -, hra, -, -, -, -, -⟩ := id hCom
  have hcs : cStackSlack = 1048576 := rfl
  have hrsp : s2.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 232 := by
    rw [hReg.1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
  have hlo : x.lo.toNat + 232 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 232 t.regs.rsp.toBitVec := hcarea.guard hlo
  have hbr : RdOK s2.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsr
  have hbw : WrOK s2.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsw
  have harea8 : StackArea x.lo (s2.regs.rsp.toBitVec - 8#64) := by
    have h1 := hcarea.below (n := 240) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 240 = s2.regs.rsp.toBitVec - 8#64 by
      rw [hReg.1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; omega] at h1
  have h14' : s2.regs.r14.toBitVec = x.S := by rw [hReg.2.2.2.1]; exact hc14
  have hlo' : s2.regs.rsp.toBitVec - BitVec.ofNat 64 (s2.regs.rsp.toBitVec.toNat - x.lo.toNat) = x.lo := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := s2.regs.rsp.toBitVec.isLt; have := x.lo.isLt; omega
  have hG8 : RdOK x.a.G 8 := by have := hgw.2.2.1.sub 0 8 (by omega); simpa using this
  have hg64 := hgw.2.2.2
  simp only [TailMem]
  refine wpS_sat_ex' (progRO_open_ent (P := x.a.P) (prog := x.a.prog) (by xent)) fun p0 => ?_
  refine wpS_sat_pure' (entails_refl _) fun hp0 => ?_
  refine wpS_sat_ex' (holes_dup_open (H := x.a.P + 8#64) (prog := x.a.prog) (by xent)) fun pw => ?_
  refine wpS_sat_pure' (entails_refl _) fun hpwl => ?_
  have hP8 : RdOK x.a.P 8 := hp0.2
  have hNw := size_word (ng := x.a.grp.length) hp0.1 hsz
  xrun hk
  xcallRe hal with (⟨x.rb, rt', x.rl⟩ : AllocArgs)
  case room => exact s2.regs.rsp.toBitVec.toNat - x.lo.toNat
  case hroom => have := s2.regs.rsp.toBitVec.isLt; omega
  case hD => have := s2.regs.rsp.toBitVec.isLt; omega
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry, MachineData.noMem, Reg64s.set64]
    rw [hlo', h14']
    xent
  case hal => show s2.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hReg.2.1
  case hargs => exact hroom'
  case hacc =>
    show IbRoomAcc _ _ _
    simp only [Reg64s.get64, callEntry, MachineData.noMem, Reg64s.set64]
    rw [h14']
    exact racc_mono hra hrt1 hroom'.le2
  case hstk =>
    exact (StackArea.guard (slack := 0) harea8 (by have := harea8.1; omega) :
      StackAt 0 (s2.regs.rsp.toBitVec - 8#64))
  case hend =>
    intro ra' a' s'' hg hm''
    have hmR : s''.dmem ⊨ anyHeap ∗ R := ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm'' (by xent)
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg hReg.2.2.2.1 hReg.2.2.2.2.1
      hReg.2.2.1, hmR⟩))
  case hret =>
    intro s'' hres
    have hrax2 : s''.regs.rax.toBitVec = rt' := hres.1
    refine wpS_sat_pure' (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, ce_r14, ce_rdi, MachineData.noMem, hNw, round8_size] at hal1 ⊢
    have hroomA := roomOK_alloc' hroom' hal1.1 (by omega)
    rw [h14', X86WP.Heap.memRegion_split rt' 8 (32 * (x.a.prog.length + x.a.grp.length)) (by omega),
      X86WP.Heap.memRegion_eight]
    refine wpS_sat_ex' (ex_front (X := fun v : BitVec 64 => rt' ↦₆₄ v) (by xent)) fun v0 => ?_
    have hwr0 : WrOK s''.regs.rax.toBitVec 8 := by
      rw [hrax2]; have := (racc_mono hra hrt1 hroom'.le2).2.2.2.sub 0 8 (by omega); simpa using this
    rw [← hrax2]
    xrun hk
    xcut (.copy 0 σ' x' φ' (rt' + BitVec.ofNat 64 (8 + 32 * (x.a.prog.length + x.a.grp.length)))
      [BitVec.ofNat 64 x.a.fuel, x.a.P, BitVec.ofNat 64 x.a.hi, x.a.G, x.rt, rt', w6, w7, w8] pw)
    · have hwsm : ws.map BitVec.toNat = x.a.grp.map (·.1) := by
        rw [hwsv, List.map_map, List.map_map]
        apply List.map_congr_left
        intro g hg
        obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 hg
        have hb : g.1 < 2 ^ 32 := by
          have h1 := ((hgw.2.1 j hj).1)
          rw [hgj] at h1
          rw [← h1]; exact BitVec.isLt _
        simp only [Function.comp_apply, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hb
      rw [hvs.1, hwsm] at hmod
      refine ⟨⟨hReg.1, rfl, hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2.1, hReg.2.2.2.2.2.1, hReg.2.2.2.2.2.2.1,
          hReg.2.2.2.2.2.2.2⟩, hCom, rfl,
        ⟨hrep', hgeom, hacc', hext, hφ', hext_pk, by rw [hroomA.2]; omega, hroomA.1⟩, trivial, Nat.zero_le _, trivial,
        ?_, rfl, hrax2, rfl, rfl, rfl, rfl, rfl, hsz, Nat.le_of_eq hroomA.2.symm, hrt1, hpwl, hmod, henv'⟩
      rw [BitVec.toNat_shiftLeft, hp0.1, Nat.shiftLeft_eq]
      omega
    · rw [hrax2, hlo'] at hm
      have hwsm : ws.map BitVec.toNat = x.a.grp.map (·.1) := by
        rw [hwsv, List.map_map, List.map_map]
        apply List.map_congr_left
        intro g hg
        obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 hg
        have hb : g.1 < 2 ^ 32 := by
          have h1 := ((hgw.2.1 j hj).1)
          rw [hgj] at h1
          rw [← h1]; exact BitVec.isLt _
        simp only [Function.comp_apply, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hb
      have hhdr : BitVec.ofNat 64 x.a.grp.length + p0 =
          BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp0.1]
        omega
      have hm1 := sat_freeze' (ConLecheX86.Prove.F11.lends_words32 x.rt ws)
        (SepProp.Satisfies.mono (Q := X86WP.Heap.pointsToWords32 x.rt ws ∗ _) (by xent) hm)
      have hwsl : ws.length = x.a.grp.length := by rw [hwsv, List.length_map, List.length_map]
      refine sat_drop_any hm1 ?_
      refine entails_trans (Q := ((((x.a.K ↦₆₄ᵣ k0 ∗ (x.a.K + 8#64) ↦₆₄ᵣ k1 ∗ (x.a.K + 16#64) ↦₆₄ᵣ k2) ∗
          (k1 ↦₃₂ᵣ* vs)) ∗ ((x.a.P ↦₆₄ᵣ p0) ∗ HolesNRO (x.a.P + 8#64) x.a.prog) ∗
          ((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
          ((x.rt ↦₃₂ᵣ* ws) ∗ memRegion (x.rt + BitVec.ofNat 64 (4 * x.a.grp.length))
              (round8 (4 * x.a.grp.length) - 4 * x.a.grp.length) ∗
            memRegion rtj (rt'.toNat - rtj.toNat)) ∗
          ((rt' ↦₆₄ (BitVec.ofNat 64 x.a.grp.length + p0)) ∗
            memRegion (rt' + BitVec.ofNat 64 8) (32 * (x.a.prog.length + x.a.grp.length)))) ∗ _)) (by xent) ?_
      refine entails_trans (sepConj_mono_left (sepConj_mono (key_close hkw hvs)
        (sepConj_mono (prog_close hp0) (sepConj_mono (grp_close hgw)
          (sepConj_mono (names_ro_room ⟨hwsm, hRt⟩ hwsl hN hrtj) (copyseg0 rt' pw _ _ _ hhdr)))))) ?_
      simp only [XC, FrameF, pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero,
        sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, Nat.sub_self, roomBytes_zero, emp_sepConj]
      apply ent_rest_any
      xent
    · show 2 ^ 66 - 0 < 2 ^ 67 - i
      omega

set_option maxHeartbeats 1000000 in
/-- **The call of `ib_family_key_checks`** at the `.names` exit (`familyKeyChecks mode fe hi lvls ds names`),
then `names_tail`. Takes the three store facts the call asks (`hds`, `hus`, `hnm`; from `Common`, I6)
and the size bound (`hsz`). -/
theorem names_call {k : Nat} (hk : XInfixAt fnIbNestFrame k) (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T c).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 64)
    (s0 s1 : MachineData) (k0 k1 k2 : BitVec 64) (vs : List (BitVec 32)) (gw : List (BitVec 64))
    (b r K : BitVec 64) (hb : s1.regs.rbp.toBitVec = b) (hr : s1.regs.rsp.toBitVec = r) (hK : K = x.a.K)
    (hReg : Regs T x t s1) (hCom : Common T nd f x t) (hil : i ≤ x.a.grp.length)
    (hN : x.rt.toNat + round8 (4 * x.a.grp.length) = rtj.toNat)
    (hwsl : ws.length = x.a.grp.length) (hwsv : ws = (x.a.grp.map (·.1)).map (BitVec.ofNat 32))
    (hRt : RdOK x.rt (4 * ws.length))
    (hw0 : w0 = BitVec.ofNat 64 x.a.fuel) (hw1 : w1 = x.a.P) (hw2 : w2 = BitVec.ofNat 64 x.a.hi)
    (hw3 : w3 = x.a.G) (hw4 : w4 = x.rt)
    (hgw : GrpFacts x.a.G x.a.grp gw) (hkw : KeyFacts x.a.K x.a.key x.a.nPc [k0, k1, k2])
    (hvs : List.map BitVec.toNat vs = x.a.key.ds ∧ RdOK k1 (4 * vs.length))
    (hreach : Reached T x x.σ x.x x.φ rtj)
    (hds : ∀ d ∈ x.a.key.ds, LiveE x.σ.store d) (hus : (x.σ.store.viewLs? x.a.key.lvls).isSome)
    (hnm : ∀ g ∈ x.a.grp, ∃ v, x.σ.store.node? g.1 = some (.n v))
    (hsz : 32 * (x.a.prog.length + x.a.grp.length) + 8 < 2 ^ 64)
    (hdi : s1.regs.rdi.toBitVec.toNat = x.a.hi) (hsi : s1.regs.rsi.toBitVec.toNat = x.a.key.lvls)
    (hdx : s1.regs.rdx.toBitVec = k1) (hcx : s1.regs.rcx.toBitVec.toNat = vs.length)
    (h8 : s1.regs.r8.toBitVec = x.rt) (h9 : s1.regs.r9.toBitVec.toNat = ws.length) :
    wpS (List.drop 8 ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33)
      (fun s' => Runs (Host.addrOf (k + List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b31 + List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b32 +
          List.length ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33)) s'
        ((cuts T EL nd f x R ra t).Tgt ((nfCf T nd f).Outcome 0 x R ra t)
          (Cut.meas T x (Cut.names i ws rtj [w0, w1, w2, w3, w4, w5, w6, w7, w8]) s0)))
      (fun a s' => Runs a s'
        ((cuts T EL nd f x R ra t).Tgt ((nfCf T nd f).Outcome 0 x R ra t)
          (Cut.meas T x (Cut.names i ws rtj [w0, w1, w2, w3, w4, w5, w6, w7, w8]) s0)))
      s1 (SepProp.Satisfies (CallMem T x R ra t b r K ws rtj w0 w1 w2 w3 w4 w5 w6 w7 w8 k0 k1 k2 vs gw)) := by
  subst hb hr hK
  simp only [ConLecheX86.F2.Prove.F11.Nest.PosFileCode.b33, List.drop_succ_cons, List.drop_zero]
  obtain ⟨hc14, hc15, hc16, -, hcarea, hclim, hcslack, hcfuel, -, hra, -, -, hhi, -, -⟩ := id hCom
  have hcs : cStackSlack = 1048576 := rfl
  have hrsp : s1.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 232 := by
    rw [hReg.1]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := t.regs.rsp.toBitVec.isLt; omega
  have harea8 : StackArea x.lo (s1.regs.rsp.toBitVec - 8#64) := by
    have h1 := hcarea.below (n := 240) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 240 = s1.regs.rsp.toBitVec - 8#64 by
      rw [hReg.1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := t.regs.rsp.toBitVec.isLt; omega] at h1
  have hrtN : 4 * x.a.grp.length ≤ x.rl.toNat - x.rt.toNat := by
    have := hreach.2.2.2.2.2.2.2.le2
    unfold round8 at hN; omega
  refine wpS_callKW T (F := ?F1) (by xtgt) hfkc (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, rtj, x.rl,
      ⟨x.a.mode, x.a.hi, x.a.key.lvls, true, k1, vs, false, x.rt, ws⟩⟩ : IArgs T Leaf.FkA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    simp only [CallMem, IAt, Leaf.fkcSig, Leaf.ListCells, ite_true, Bool.false_eq_true, ite_false, sepConj_emp]
    xent
  case hw => trivial
  case h14 => rw [hReg.2.2.2.1]; exact hc14
  case h15 => rw [hReg.2.2.2.2.1]; exact hc15
  case hregs =>
    simp only [Leaf.fkcSig, Leaf.FkA.regs, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨hdi, hsi, hdx, hcx, h8, h9, ?_, hus, ?_⟩
    · intro v hv; exact hds _ (hvs.1 ▸ List.mem_map_of_mem hv)
    · intro c' hc'
      rw [hwsv] at hc'
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
      obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.1 hg
      have hb : g.1 < 2 ^ 32 := by
        have h1 := ((hgw.2.1 j hj).1)
        rw [hgj] at h1
        rw [← h1]; exact BitVec.isLt _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact hnm _ hg
  case hrep => exact hreach.1
  case htop => exact hcfuel
  case hlo => exact hcslack
  case hneed => show x.lo.toNat + c + 8 ≤ s1.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hreach.2.2.2.2.2.2.2
  case hacc => exact hreach.2.2.1
  case hracc => exact racc_mono hra hreach.2.2.2.2.2.2.1 hreach.2.2.2.2.2.2.2.le2
  case hxacc => exact ⟨hvs.2, hRt⟩
  case harea => exact harea8
  case hal => show s1.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hReg.2.1
  case hend =>
    intro ra' a' s' hg' hm'
    have hmR : s'.dmem ⊨ anyHeap ∗ R := ConLecheX86.F2.Prove.F11.Leaf.CloseTele.end_any hm' (by xent)
    exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hg' hReg.2.2.2.1 hReg.2.2.2.2.1
      hReg.2.2.1, hmR⟩))
  case hret =>
    intro s' v σ' x' φ' rt' hmod _ hrep' hgeom hacc' hext hφ' hext_pk hrt' hroom' henv'
    simp only [IAt, Leaf.fkcSig, Leaf.ListCells, ite_true, Bool.false_eq_true, ite_false]
    refine wpS_sat_conv' (P' := TailMem T x R ra t s1.regs.rbp.toBitVec s1.regs.rsp.toBitVec x.a.K ws rtj rt'
      w0 w1 w2 w3 w4 w5 w6 w7 w8 k0 k1 k2 vs gw x' φ') (by simp only [TailMem]; xent) ?_
    exact names_tail T nd f hk hal x R ra t i ws rtj w0 w1 w2 w3 w4 w5 w6 w7 w8 s0 _ σ' x' φ' rt' k0 k1 k2 vs gw
      s1.regs.rbp.toBitVec s1.regs.rsp.toBitVec x.a.K rfl rfl rfl
      ⟨hReg.1, rfl, hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2.1, hReg.2.2.2.2.2.1, hReg.2.2.2.2.2.2.1,
        hReg.2.2.2.2.2.2.2⟩
      hCom hil hsz hw0 hw1 hw2 hw3 hw4 hgw hkw hvs hwsv hRt hmod hrep' hgeom hacc' hext hφ' hext_pk
      (Nat.le_trans hreach.2.2.2.2.2.2.1 hrt') hroom' hN hrt' henv'

set_option maxHeartbeats 1000000 in
theorem names_exit {k : Nat} (hk : XInfixAt fnIbNestFrame k) (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T c).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64))
    (hge : ¬ i < x.a.grp.length) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.names i ws rtj w) := by
  xenter hk
  obtain ⟨hReg, hCom, hwl, hrdx, hi, hN, hrcx, hrsi, hrax, hwsl, hws, hw0, hw1, hw2, hw3, hw4, hreach⟩ := hpre
  obtain ⟨-, -, -, -, hcarea, hclim, hcslack, -, -, hra, -, -, hhi, -, -⟩ := id hCom
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hds, hus, hnm, hsz, -⟩ := id hCom
  refine wpS_conseq (M' := fun m => ∃ gw : List (BitVec 64), ∃ _ : GrpFacts x.a.G x.a.grp gw,
      SepProp.Satisfies (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
        NRest T x R ra t s.regs.rbp.toBitVec s.regs.rsp.toBitVec ws rtj w) m)
    (fun m hm => ?_) (wpS_exists fun gw => wpS_exists fun hgw => ?_)
  · obtain ⟨gw, hf, h2⟩ := names_open T hm
    exact ⟨gw, hf, h2⟩
  refine wpS_conseq (M' := fun m => ∃ kw : List (BitVec 64), ∃ _ : KeyFacts x.a.K x.a.key x.a.nPc kw,
      ∃ vs : List (BitVec 32), ∃ _ : (vs.map BitVec.toNat = x.a.key.ds ∧ RdOK (kw.getD 1 0#64) (4 * vs.length)),
      SepProp.Satisfies (((x.a.K ↦₆₄ᵣ* kw) ∗ ((kw.getD 1 0#64) ↦₃₂ᵣ* vs)) ∗
        (((x.a.G ↦₆₄ᵣ BitVec.ofNat 64 x.a.grp.length) ∗ ((x.a.G + 8#64) ↦₆₄ᵣ* gw)) ∗
          XRest T x R ra t s.regs.rbp.toBitVec s.regs.rsp.toBitVec ws rtj w)) m)
    (fun m hm => ?_) (wpS_exists fun kw => wpS_exists fun hkw => wpS_exists fun vs => wpS_exists fun hvs => ?_)
  · obtain ⟨kw, hkf, vs, hvf, h⟩ := exit_open T hm
    exact ⟨kw, hkf, vs, hvf, h⟩
  have hl3 := hkw.1.1
  obtain ⟨k0, k1, k2, rfl⟩ : ∃ a b c, kw = [a, b, c] := by
    rcases kw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    all_goals (try simp at hl3)
    exact ⟨a, b, c, rfl⟩
  have hK24 : RdOK s.regs.r13.toBitVec 24 := by rw [hReg.2.2.2.2.2.2.2]; exact hkw.1.2.2.2.2
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, w = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
    rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals (try simp at hwl)
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hw0 hw1 hw2 hw3 hw4
  have hG8 : RdOK w3 8 := by
    rw [hw3]; have := hgw.2.2.1.sub 0 8 (by omega); simpa using this
  have hcs : cStackSlack = 1048576 := rfl
  have hlo : x.lo.toNat + 232 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 232 t.regs.rsp.toBitVec := hcarea.guard hlo
  have hbr : RdOK s.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsr
  have hbw : WrOK s.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsw
  rw [← hReg.2.2.2.2.2.2.2, ← hw3]
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hvs
  simp only [XRest, FrameF, NamesOut, pointsToWords64RO_cons, pointsToWords64RO_nil, pointsToWords64_cons,
    pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero]
  xrunH hk
  · exfalso
    have h : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have h2 := (BitVec.ult_iff_lt).1 h
    rw [BitVec.lt_def, hrdx, hrcx] at h2
    exact hge h2
  have hieq : i = x.a.grp.length := by omega
  have hwsv : ws = (x.a.grp.map (·.1)).map (BitVec.ofNat 32) := by
    have h1 : ws.take i = ws := List.take_of_length_le (by omega)
    rw [hws] at h1
    rw [← h1, hieq, List.take_of_length_le (by simp)]
  have hrtN : 4 * x.a.grp.length ≤ x.rl.toNat - x.rt.toNat := by
    have := hreach.2.2.2.2.2.2.2.le2
    unfold round8 at hN; omega
  have hRt : RdOK x.rt (4 * ws.length) := by
    rw [hwsl]
    have := (RdOK.of_wr hra.2.2.2).sub 0 (4 * x.a.grp.length) (by omega)
    simpa using this
  refine wpS_sat_conv' (P' := CallMem T x R ra t s.regs.rbp.toBitVec s.regs.rsp.toBitVec s.regs.r13.toBitVec ws
    rtj w0 w1 w2 w3 w4 w5 w6 w7 w8 k0 k1 k2 vs gw) (by simp only [CallMem]; xent) ?_
  exact names_call T c nd f hk hc hal hfkc x R ra t i ws rtj w0 w1 w2 w3 w4 w5 w6 w7 w8 s _ k0 k1 k2 vs gw
    s.regs.rbp.toBitVec s.regs.rsp.toBitVec s.regs.r13.toBitVec rfl rfl hReg.2.2.2.2.2.2.2
    ⟨hReg.1, hReg.2.1, hReg.2.2.1, hReg.2.2.2.1, hReg.2.2.2.2.1, hReg.2.2.2.2.2.1, hReg.2.2.2.2.2.2.1,
      hReg.2.2.2.2.2.2.2⟩
    hCom hi hN hwsl hwsv hRt hw0 hw1 hw2 hw3 hw4 hgw hkw hvs hreach hds hus hnm hsz
    (by dsimp only; rw [hw2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
    (by dsimp only; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hkw.1.2.2.1)
    rfl
    (by dsimp only; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
        exact hkw.1.2.2.2.1.trans (by rw [← hvs.1, List.length_map]))
    hw4
    (by dsimp only; rw [BitVec.toNat_ofNat, hwsl]; exact Nat.mod_eq_of_lt (by have := hgw.2.2.2; omega))

set_option maxHeartbeats 1000000 in
/-- **The names loop** (31 instructions): `namesL[i] := GE_NAME i` for every group entry, then the call to
`ib_family_key_checks` and the call to `ib_alloc` for the new PROG segment. -/
theorem r_names {k : Nat} (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt fnIbNestFrame k)
    (hc : c + 240 ≤ cStackSlack)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (hfkc : (ConLecheX86.F2.Prove.F11.Leaf.fkcC T c).Meets 0 (Kraken.Labels.label! "ib_family_key_checks"))
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (i : Nat) (ws : List (BitVec 32)) (rtj : BitVec 64) (w : List (BitVec 64)) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.names i ws rtj w) := by
  by_cases hlt : i < x.a.grp.length
  · exact names_step T nd f hk x R ra t i ws rtj w hlt
  · exact names_exit T c nd f hk hc hal hfkc x R ra t i ws rtj w hlt

/-- Two readable spans side by side are one. -/
theorem rdok_join {a : BitVec 64} {n m : Nat} (h1 : RdOK a n) (h2 : RdOK (a + BitVec.ofNat 64 n) m) :
    RdOK a (n + m) := by
  intro j hj
  by_cases hjn : j < n
  · exact h1 j hjn
  · have e := h2 (j - n) (by omega)
    have q : ((a + BitVec.ofNat 64 n).toNat + (j - n)) % 2 ^ 64 = (a.toNat + j) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [q] at e; exact e

/-- The holes of a PROG segment are readable, `32` bytes each. -/
theorem holes_rd : ∀ (H : BitVec 64) (prog : List NestHole),
    HolesNRO H prog ⊢ ⌜RdOK H (32 * prog.length)⌝ ∗ anyHeap
  | H, [] => by
    simp only [HolesNRO]
    exact entails_trans (pure_intro (RdOK.zero H)) (sepConj_mono_right (entails_anyHeap _))
  | H, hl :: hs => by
    simp only [HolesNRO]
    refine entails_trans (sepConj_mono_right (holes_rd (H + 32#64) hs)) ?_
    unfold HoleNRO
    rw [sepExists_sepConj]
    refine sepExists_elim fun hw => ?_
    refine two_pure_elim fun hA hB => ?_
    have h := rdok_join hA.1.2.2.2.2 hB
    refine entails_trans (entails_anyHeap _) (pure_intro ?_)
    rw [List.length_cons, show 32 * (hs.length + 1) = 32 + 32 * hs.length by omega]
    exact h

/-- The holes area of a PROG segment is readable. -/
theorem prog_rd (P : BitVec 64) (prog : List NestHole) :
    ProgRO P prog ⊢ ⌜RdOK (P + 8#64) (32 * prog.length)⌝ ∗ anyHeap := by
  unfold ProgRO
  refine sepExists_elim fun w => ?_
  refine pure_elim fun _ => ?_
  refine entails_trans (sepConj_mono_right (holes_rd _ _)) ?_
  rw [sepConj_left_comm]
  refine pure_elim fun h => ?_
  exact entails_trans (entails_anyHeap _) (pure_intro h)

/-- A pure fact of one part of the assertion, read without giving anything up (`h` by `xent`). -/
theorem pure_of_part {M A Q : SepProp} {φ : Prop} (h : M ⊢ A ∗ Q) (hf : A ⊢ ⌜φ⌝ ∗ anyHeap) :
    M ⊢ ⌜φ⌝ ∗ M := by
  intro hh hm
  have h2 := (entails_trans h (entails_trans (sepConj_mono_left hf)
    (X86WP.Heap.Entails.of_eq (sepConj_assoc _ _ _)))) hh hm
  rw [pure_sepConj] at h2 ⊢
  exact ⟨h2.1, hm⟩

/-- The new segment before step `j` of the copy: the next word's 8 bytes taken out of the room. -/
theorem seg_open (P2 e : BitVec 64) (pw : List (BitVec 64)) (n g j : Nat) (hj : j + 8 ≤ 32 * (n + g))
    (hsz : 32 * (n + g) + 8 < 2 ^ 64) (he : e = P2 + 8#64 + BitVec.ofNat 64 j) :
    CopySeg P2 pw n g j = ((P2 ↦₆₄ BitVec.ofNat 64 (n + g)) ∗ ((P2 + 8#64) ↦₆₄* pw.take (j / 8)) ∗
      ((∃∗ v : BitVec 64, e ↦₆₄ v) ∗ memRegion (e + BitVec.ofNat 64 8) (32 * (n + g) - j - 8))) := by
  subst he
  unfold CopySeg
  rw [show 32 * (n + g) - j = 8 + (32 * (n + g) - j - 8) by omega,
    X86WP.Heap.memRegion_split _ 8 _ (by omega), X86WP.Heap.memRegion_eight,
    show 8 + (32 * (n + g) - j - 8) - 8 = 32 * (n + g) - j - 8 by omega]

theorem seg_close (P2 e : BitVec 64) (pw : List (BitVec 64)) (n g j : Nat) (hj8 : j % 8 = 0)
    (hjl : j / 8 < pw.length) (he : e = P2 + 8#64 + BitVec.ofNat 64 j) :
    ((P2 ↦₆₄ BitVec.ofNat 64 (n + g)) ∗ ((P2 + 8#64) ↦₆₄* pw.take (j / 8)) ∗
      ((e ↦₆₄ pw.getD (j / 8) 0#64) ∗ memRegion (e + BitVec.ofNat 64 8) (32 * (n + g) - j - 8))) ⊢
    CopySeg P2 pw n g (j + 8) := by
  subst he
  unfold CopySeg
  rw [show (j + 8) / 8 = j / 8 + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hjl,
    X86WP.Heap.WordList.words_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjl),
    show 8 * (j / 8) = j by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some,
    show 32 * (n + g) - j - 8 = 32 * (n + g) - (j + 8) by omega,
    show P2 + 8#64 + BitVec.ofNat 64 (j + 8) = P2 + 8#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 8 by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]]
  simp only [Option.toList_some, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]
  xent

set_option maxHeartbeats 1000000 in
/-- **The copy loop's step** (`j < 32 |prog|`): one word of the old holes into the new segment, back to
`.copy (j + 8)`. -/
theorem copy_step {k : Nat} (hk : XInfixAt fnIbNestFrame k)
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (pw : List (BitVec 64)) (hlt : j < 32 * x.a.prog.length) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.copy j σj xj φj rtj w pw) := by
  xenter hk
  obtain ⟨hReg, hCom, hwl, hreach, hj8, hjle, hrdx, hrcx, hrsi, hrax, hw0, hw1, hw2, hw3, hw4, hsz, hseg, hP2,
    hpwl, hmod, henv⟩ := hpre
  have hra : IbRoomAcc x.S x.rt x.rl := hCom.2.2.2.2.2.2.2.2.2.1
  have hrl := x.rl.isLt
  have hle2 := hreach.2.2.2.2.2.2.2.le2
  have hjl : j / 8 < pw.length := by omega
  have hrdx' : s.regs.rdx.toBitVec = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hea_r : s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + 8#64 = x.a.P + 8#64 + BitVec.ofNat 64 (8 * (j / 8)) := by
    rw [hrsi, hrdx', show 8 * (j / 8) = j by omega, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j) 8#64,
      ← BitVec.add_assoc]
  have hea_w : s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64 = w.getD 5 0#64 + 8#64 + BitVec.ofNat 64 j := by
    rw [hrax, hrdx', BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j) 8#64, ← BitVec.add_assoc]
  refine wpS_sat_pure' (pure_of_part (A := ProgRO x.a.P x.a.prog) (by xent) (prog_rd _ _)) fun hrdP => ?_
  have hrd : RdOK (s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + 8#64) 8 := by
    rw [hea_r]; exact hrdP.sub (8 * (j / 8)) 8 (by omega)
  have hwr : WrOK (s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64) 8 := by
    rw [hea_w]
    refine hra.2.2.2.within ?_
    have := (w.getD 5 0#64).isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp only [XC]
  rw [grp_cell x.a.P _ pw (j / 8) hjl hea_r,
    seg_open (w.getD 5 0#64) _ pw x.a.prog.length x.a.grp.length j (by omega) hsz hea_w]
  refine wpS_sat_ex' (ex_front (X := fun v : BitVec 64 =>
    (s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64) ↦₆₄ v) (by xent)) fun v0 => ?_
  xrun hk
  case ht =>
    exfalso
    have h : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = false := by assumption
    have h2 : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true :=
      (BitVec.ult_iff_lt).2 (by rw [BitVec.lt_def, hrdx, hrcx]; exact hlt)
    rw [h] at h2; exact Bool.false_ne_true h2
  xcut (.copy (j + 8) σj xj φj rtj w pw)
  · refine ⟨hReg, hCom, hwl, hreach, by omega, by omega, ?_, hrcx, hrsi, hrax, hw0, hw1, hw2, hw3, hw4, hsz, hseg,
      hP2, hpwl, hmod, henv⟩
    rw [BitVec.toNat_add, hrdx]; simp only [BitVec.toNat_ofNat]; omega
  · simp only [XC]
    rw [grp_cell x.a.P _ pw (j / 8) hjl hea_r,
      show s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + 8#64 + 8#64 =
        s.regs.rsi.toBitVec + s.regs.rdx.toBitVec + 16#64 by rw [BitVec.add_assoc]; rfl]
    rw [show s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 16#64 =
        s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64 + BitVec.ofNat 64 8 by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]] at hm
    refine SepProp.Satisfies.mono ?_ hm
    refine entails_trans (Q := (((w.getD 5 0#64) ↦₆₄ BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length)) ∗
        (((w.getD 5 0#64) + 8#64) ↦₆₄* pw.take (j / 8)) ∗
        (((s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64) ↦₆₄ pw.getD (j / 8) 0#64) ∗
          memRegion (s.regs.rax.toBitVec + s.regs.rdx.toBitVec + 8#64 + BitVec.ofNat 64 8)
            (32 * (x.a.prog.length + x.a.grp.length) - j - 8))) ∗ _) (by xent) ?_
    refine entails_trans (sepConj_mono_left (seg_close _ _ pw _ _ j hj8 hjl hea_w)) ?_
    xent
  · show 2 ^ 66 - (j + 8) < 2 ^ 66 - j
    omega

/-- The bytes of a word determine it. -/
theorem unpack64_inj {v v' : BitVec 64} (h : X86WP.Heap.unpack64 v = X86WP.Heap.unpack64 v') : v = v' := by
  simp only [X86WP.Heap.unpack64, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : ∀ (s : Nat), v.extractLsb' s 8 = v'.extractLsb' s 8 →
      v.toNat / 2 ^ s % 256 = v'.toNat / 2 ^ s % 256 := by
    intro s hs
    have := congrArg BitVec.toNat hs
    simpa only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reducePow] using this
  have e0 := e 0 h0
  have e1 := e 8 h1
  have e2 := e 16 h2
  have e3 := e 24 h3
  have e4 := e 32 h4
  have e5 := e 40 h5
  have e6 := e 48 h6
  have e7 := e 56 h7
  have hv := v.isLt
  have hv' := v'.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one] at e0 e1 e2 e3 e4 e5 e6 e7 hv hv'
  omega

/-- The bytes of a word list of a given length determine it. -/
theorem unpackL_inj : ∀ {a b : List (BitVec 64)}, a.length = b.length →
    X86WP.Heap.unpackL a = X86WP.Heap.unpackL b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | v :: a, v' :: b, hl, h => by
    simp only [X86WP.Heap.unpackL, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    rw [unpack64_inj h1, unpackL_inj (a := a) (b := b) (by simpa using hl) h2]

theorem map_ofBitVec_inj {l l' : List (BitVec 8)} (h : l.map UInt8.ofBitVec = l'.map UInt8.ofBitVec) : l = l' := by
  have := congrArg (List.map UInt8.toBitVec) h
  simpa [List.map_map, Function.comp_def] using this

/-- **Two read-only views of the same words agree**: a memory that satisfies both reads one set of bytes. -/
theorem wpS_sat_agree {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P F1 F2 : SepProp} {H : BitVec 64} {a b : List (BitVec 64)}
    (h1 : P ⊢ (H ↦₆₄ᵣ* a) ∗ F1) (h2 : P ⊢ (H ↦₆₄ᵣ* b) ∗ F2) (hl : a.length = b.length)
    (hb : 8 * a.length ≤ 2 ^ 64) (h : a = b → wpS p Q E s (SepProp.Satisfies P)) :
    wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  have hs1 := SepProp.Satisfies.mono h1 hm
  have hs2 := SepProp.Satisfies.mono h2 hm
  rw [X86WP.Heap.pointsToWords64RO_eq_pointsToBytesRO] at hs1 hs2
  have e1 := X86WP.Heap.loadBytes_of_sat_ro (by rw [X86WP.Heap.unpackL_length]; exact hb) hs1
  have e2 := X86WP.Heap.loadBytes_of_sat_ro (by rw [X86WP.Heap.unpackL_length]; omega) hs2
  rw [X86WP.Heap.unpackL_length, hl, ← X86WP.Heap.unpackL_length] at e1
  have e3 := Option.some.inj (e1.symm.trans e2)
  exact h (unpackL_inj hl (map_ofBitVec_inj e3)) m hm

/-- The facts of one hole's four words (`HoleNRO`'s, without its address's `RdOK`). -/
def HoleFacts (hl : NestHole) (hw : List (BitVec 64)) : Prop :=
  hw.length = 4 ∧ (lo32 hw 0).toNat = hl.key.cname ∧ (hi32 hw 0).toNat = hl.key.lvls ∧
    (hw.getD 2 0#64).toNat = hl.key.ds.length ∧ (lo32 hw 3).toNat = hl.base ∧ (hi32 hw 3).toNat = hl.nIdx

/-- The holes' facts and parameter lists, given their words `ws` (four a hole): `HolesNRO` without the words'
cells. -/
def HolesW : List NestHole → List (BitVec 64) → SepProp
  | [], _ => emp
  | hl :: hs, ws => ⌜HoleFacts hl (ws.take 4)⌝ ∗ (HsRO ((ws.take 4).getD 1 0#64) hl.key.ds ∗ HolesW hs (ws.drop 4))

/-- A PROG segment's holes as their words and `HolesW`. -/
theorem holes_to_w : ∀ (H : BitVec 64) (prog : List NestHole),
    HolesNRO H prog ⊢ ∃∗ ws : List (BitVec 64), ⌜ws.length = 4 * prog.length⌝ ∗ ((H ↦₆₄ᵣ* ws) ∗ HolesW prog ws)
  | H, [] => by
    simp only [HolesNRO]
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 64) =>
      ⌜ws.length = 4 * ([] : List NestHole).length⌝ ∗ ((H ↦₆₄ᵣ* ws) ∗ HolesW [] ws)) [])
    refine entails_trans (pure_intro (φ := ([] : List (BitVec 64)).length = 4 * ([] : List NestHole).length)
      rfl) ?_
    simp only [HolesW, pointsToWords64RO_nil, sepConj_emp]
    exact entails_refl _
  | H, hl :: hs => by
    simp only [HolesNRO]
    refine entails_trans (sepConj_mono_right (holes_to_w (H + 32#64) hs)) ?_
    unfold HoleNRO
    rw [sepExists_sepConj]
    refine sepExists_elim fun hw => ?_
    rw [sepConj_sepExists]
    refine sepExists_elim fun ws' => ?_
    refine two_pure_elim fun hA hB => ?_
    refine entails_trans ?_ (sepExists_intro (P := fun ws : List (BitVec 64) =>
      ⌜ws.length = 4 * (hl :: hs).length⌝ ∗ ((H ↦₆₄ᵣ* ws) ∗ HolesW (hl :: hs) ws)) (hw ++ ws'))
    refine entails_trans ?_ (pure_intro (by simp only [List.length_append, List.length_cons, hA.1.1, hB]; omega))
    have hF : HoleFacts hl hw := ⟨hA.1.1, hA.1.2.1, hA.1.2.2.1, hA.1.2.2.2.1, hA.2.1, hA.2.2⟩
    simp only [HolesW, List.take_left' hA.1.1, List.drop_left' hA.1.1]
    rw [X86WP.Heap.WordList.wordsRO_append, hA.1.1, show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl,
      sepConj_pure_left_comm]
    refine entails_trans ?_ (pure_intro hF)
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- `HolesNRO` again from the words, `HolesW` and the area's `RdOK`. -/
theorem holes_of_w : ∀ (H : BitVec 64) (prog : List NestHole) (ws : List (BitVec 64)),
    RdOK H (32 * prog.length) → ws.length = 4 * prog.length → (H ↦₆₄ᵣ* ws) ∗ HolesW prog ws ⊢ HolesNRO H prog
  | H, [], ws, _, hl => by
    have : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp only [HolesNRO, HolesW, pointsToWords64RO_nil, sepConj_emp]
    exact entails_refl _
  | H, hl :: hs, ws, hrd, hlen => by
    simp only [List.length_cons] at hlen hrd
    have hrd32 : RdOK H 32 := by have := hrd.sub 0 32 (by omega); simpa using this
    have hrd' : RdOK (H + 32#64) (32 * hs.length) := hrd.sub 32 (32 * hs.length) (by omega)
    simp only [HolesW, HolesNRO]
    rw [wordsRO_split H ws 4, List.length_take, Nat.min_eq_left (by omega),
      show BitVec.ofNat 64 (8 * 4) = 32#64 from rfl, sepConj_pure_left_comm]
    refine pure_elim fun hF => ?_
    refine entails_trans ?_ (sepConj_mono_right (holes_of_w (H + 32#64) hs (ws.drop 4) hrd'
      (by simp only [List.length_drop]; omega)))
    unfold HoleNRO
    refine entails_trans ?_ (sepConj_mono_left (sepExists_intro (P := fun hw : List (BitVec 64) =>
      ⌜(hw.length = 4 ∧ (lo32 hw 0).toNat = hl.key.cname ∧ (hi32 hw 0).toNat = hl.key.lvls ∧
        (hw.getD 2 0#64).toNat = hl.key.ds.length ∧ RdOK H 32) ∧
        (lo32 hw 3).toNat = hl.base ∧ (hi32 hw 3).toNat = hl.nIdx⌝ ∗
      ((H ↦₆₄ᵣ* hw) ∗ HsRO (hw.getD 1 0#64) hl.key.ds)) (ws.take 4)))
    refine entails_trans ?_ (sepConj_mono_left (pure_intro
      ⟨⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hrd32⟩, hF.2.2.2.2.1, hF.2.2.2.2.2⟩))
    exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- A PROG segment's record as its holes' words and `HolesW` (the length word given up). -/
theorem prog_holes_w (P : BitVec 64) (prog : List NestHole) :
    ProgRO P prog ⊢ ∃∗ hws : List (BitVec 64), ⌜hws.length = 4 * prog.length⌝ ∗
      (((P + 8#64) ↦₆₄ᵣ* hws) ∗ (HolesW prog hws ∗ anyHeap)) := by
  unfold ProgRO
  refine sepExists_elim fun w => ?_
  refine pure_elim fun _ => ?_
  refine entails_trans (sepConj_mono_right (holes_to_w _ _)) ?_
  rw [sepConj_sepExists]
  refine sepExists_elim fun hws => ?_
  rw [sepConj_pure_left_comm]
  refine pure_elim fun hl => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun hws : List (BitVec 64) => ⌜hws.length = 4 * prog.length⌝ ∗
      (((P + 8#64) ↦₆₄ᵣ* hws) ∗ (HolesW prog hws ∗ anyHeap))) hws)
  refine entails_trans ?_ (pure_intro hl)
  refine entails_trans (X86WP.Heap.Entails.of_eq (by ac_rfl : (P ↦₆₄ᵣ w) ∗ (((P + 8#64) ↦₆₄ᵣ* hws) ∗
    HolesW prog hws) = ((P + 8#64) ↦₆₄ᵣ* hws) ∗ (HolesW prog hws ∗ (P ↦₆₄ᵣ w)))) ?_
  exact sepConj_mono_right (sepConj_mono_right (entails_anyHeap _))

/-- **A second copy of a PROG segment's record, opened to its holes' words** (`h` by `xent`, the rest `Q`). -/
theorem prog_dup_w {M Q : SepProp} {P : BitVec 64} {prog : List NestHole} (h : M ⊢ ProgRO P prog ∗ Q) :
    M ⊢ ∃∗ hws : List (BitVec 64), ⌜hws.length = 4 * prog.length⌝ ∗
      (((P + 8#64) ↦₆₄ᵣ* hws) ∗ ((HolesW prog hws ∗ anyHeap) ∗ (ProgRO P prog ∗ Q))) := by
  refine entails_trans h (entails_trans (sepConj_mono_left (dupRO (roPlain_ProgRO P prog))) ?_)
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (prog_holes_w P prog))) ?_
  rw [sepExists_sepConj, sepExists_sepConj]
  refine sepExists_elim fun hws => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun hws : List (BitVec 64) => ⌜hws.length = 4 * prog.length⌝ ∗
    (((P + 8#64) ↦₆₄ᵣ* hws) ∗ ((HolesW prog hws ∗ anyHeap) ∗ (ProgRO P prog ∗ Q)))) hws)
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- **A second copy of the group's record, opened** (`h` by `xent`, the rest `Q`). -/
theorem grp_dup_open {M Q : SepProp} {G : BitVec 64} {grp : List (Handle × Handle)} (h : M ⊢ GrpRO G grp ∗ Q) :
    M ⊢ ∃∗ gw : List (BitVec 64), ⌜GrpFacts G grp gw⌝ ∗
      (((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) ∗ (GrpRO G grp ∗ Q)) := by
  refine entails_trans h (entails_trans (sepConj_mono_left (dupRO (roPlain_GrpRO G grp))) ?_)
  have e : GrpRO G grp = ∃∗ gw : List (BitVec 64), ⌜GrpFacts G grp gw⌝ ∗
      ((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) := rfl
  refine entails_trans (sepConj_mono_left (sepConj_mono_left (X86WP.Heap.Entails.of_eq e))) ?_
  rw [sepConj_assoc, sepExists_sepConj]
  refine sepExists_elim fun gw => ?_
  refine entails_trans ?_ (sepExists_intro (P := fun gw : List (BitVec 64) => ⌜GrpFacts G grp gw⌝ ∗
    (((G ↦₆₄ᵣ BitVec.ofNat 64 grp.length) ∗ ((G + 8#64) ↦₆₄ᵣ* gw)) ∗ (GrpRO G grp ∗ Q))) gw)
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

theorem partseg0 (P2 : BitVec 64) (prog : List NestHole) (pw : List (BitVec 64)) (g : Nat)
    (hrd : RdOK P2 (8 + 32 * (prog.length + g))) (hpwl : pw.length = 4 * prog.length) :
    (((P2 ↦₆₄ᵣ BitVec.ofNat 64 (prog.length + g)) ∗ ((P2 + 8#64) ↦₆₄ᵣ* pw)) ∗
      (HolesW prog pw ∗ memRegion (P2 + 8#64 + BitVec.ofNat 64 (32 * prog.length))
        (32 * (prog.length + g) - 32 * prog.length))) ⊢ PartSeg P2 prog [] g := by
  unfold PartSeg
  rw [List.append_nil, List.length_nil, Nat.add_zero, Nat.sub_zero,
    show 32 * (prog.length + g) - 32 * prog.length = 32 * g by omega]
  have h8 : RdOK P2 8 := by have := hrd.sub 0 8 (by omega); simpa using this
  have hH : RdOK (P2 + 8#64) (32 * prog.length) := hrd.sub 8 _ (by omega)
  refine entails_trans ?_ (pure_intro h8)
  refine entails_trans ?_ (sepConj_mono_right (sepConj_mono_left (holes_of_w _ _ pw hH hpwl)))
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

set_option maxHeartbeats 1000000 in
theorem copy_exit {k : Nat} (hk : XInfixAt fnIbNestFrame k)
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (pw : List (BitVec 64)) (hge : ¬ j < 32 * x.a.prog.length) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.copy j σj xj φj rtj w pw) := by
  xenter hk
  obtain ⟨hReg, hCom, hwl, hreach, hj8, hjle, hrdx, hrcx, hrsi, hrax, hw0, hw1, hw2, hw3, hw4, hsz, hseg, hP2,
    hpwl, hmod, henv⟩ := hpre
  have hjeq : j = 32 * x.a.prog.length := by omega
  subst hjeq
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, rfl⟩ :
      ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, w = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
    rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals (try simp at hwl)
    exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hw0 hw1 hw2 hw3 hw4 hrax hseg hP2
  obtain ⟨-, -, -, -, hcarea, hclim, hcslack, -, -, hra, -, -, -, -, -⟩ := id hCom
  have hcs : cStackSlack = 1048576 := rfl
  have hlo : x.lo.toNat + 232 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hsr, hsw⟩ : StackAt 232 t.regs.rsp.toBitVec := hcarea.guard hlo
  have hbr : RdOK s.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsr
  have hbw : WrOK s.regs.rbp.toBitVec 240 := by rw [hReg.2.2.2.2.2.2.1]; exact hsw
  simp only [XC]
  refine wpS_sat_ex' (prog_dup_w (P := x.a.P) (prog := x.a.prog) (by xent)) fun hws => ?_
  refine wpS_sat_pure' (entails_refl _) fun hhl => ?_
  refine wpS_sat_agree (H := x.a.P + 8#64) (a := pw) (b := hws) (by xent) (by xent) (by omega) (by omega)
    fun hpw => ?_
  rw [← hpw]
  refine wpS_sat_ex' (grp_dup_open (G := x.a.G) (grp := x.a.grp) (by xent)) fun gw => ?_
  refine wpS_sat_pure' (entails_refl _) fun hgw => ?_
  have hG8 : RdOK w3 8 := by rw [hw3]; have := hgw.2.2.1.sub 0 8 (by omega); simpa using this
  simp only [FrameF, pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero]
  rw [← hw3]
  xrun hk
  · exfalso
    have h : s.regs.rdx.toBitVec.ult s.regs.rcx.toBitVec = true := by assumption
    have h2 := (BitVec.ult_iff_lt).1 h
    rw [BitVec.lt_def, hrdx, hrcx] at h2
    omega
  xcut (.frl 0 σj xj φj rtj [w0, w1, w2, w3, w4, w5, w6, w3 + 8#64, BitVec.ofNat 64 x.a.grp.length] [])
  · have hfrl : FrlModel T x 0 [] σj := by
      unfold FrlModel
      simp only [List.take_zero, List.mapM_nil, bind, StateT.bind, hmod, Except.bind]
      rfl
    have hg64 := hgw.2.2.2
    have hrcx' : s.regs.rcx.toBitVec = BitVec.ofNat 64 (32 * x.a.prog.length) := by
      apply BitVec.eq_of_toNat_eq; rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨hReg, hCom, rfl, hreach, Nat.zero_le _, rfl, hfrl, ?_, by rw [hw3], ?_, hw0, hw1, hw2, hw3, hw4, hsz,
      hseg, hP2, henv⟩
    · rw [BitVec.toNat_ofNat, Nat.sub_zero]; exact Nat.mod_eq_of_lt (by omega)
    · rw [hrax, hrcx', BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [CopySeg] at hm
    rw [show 32 * x.a.prog.length / 8 = 4 * x.a.prog.length by omega, List.take_of_length_le (by omega)] at hm
    have hm1 := sat_freeze' (lends_words64 w5 (BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length) :: pw))
      (SepProp.Satisfies.mono (Q := ((w5 ↦₆₄ BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length)) ∗
        ((w5 + 8#64) ↦₆₄* pw)) ∗ _) (by xent) hm)
    rw [pointsToWords64RO_cons] at hm1
    have hrd2 : RdOK w5 (8 + 32 * (x.a.prog.length + x.a.grp.length)) := by
      refine RdOK.within_wr hra.2.2.2 ?_
      have := hreach.2.2.2.2.2.2.2.le2
      have := w5.isLt
      have := x.rt.isLt
      simp only [BitVec.toNat_sub]
      omega
    refine sat_drop_any hm1 ?_
    refine entails_trans (Q := (((w5 ↦₆₄ᵣ BitVec.ofNat 64 (x.a.prog.length + x.a.grp.length)) ∗
        ((w5 + 8#64) ↦₆₄ᵣ* pw)) ∗ (HolesW x.a.prog pw ∗ memRegion (w5 + 8#64 + BitVec.ofNat 64 (32 * x.a.prog.length))
          (32 * (x.a.prog.length + x.a.grp.length) - 32 * x.a.prog.length))) ∗ _) (by xent) ?_
    refine entails_trans (sepConj_mono_left (partseg0 w5 x.a.prog pw x.a.grp.length hrd2 hpwl)) ?_
    simp only [XC, FrameF, pointsToWords64_cons, pointsToWords64_nil, List.getD_cons_succ, List.getD_cons_zero,
      sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
    rw [← hw3]
    apply ent_rest_any
    xent
  · show 2 ^ 65 + (x.a.grp.length - 0) < 2 ^ 66 - 32 * x.a.prog.length
    have := hgw.2.2.2
    omega

set_option maxHeartbeats 1000000 in
/-- **The copy loop** (12 instructions): the old PROG segment's `32 * |prog|` bytes into the new segment, eight
bytes at a time. -/
theorem r_copy {k : Nat} (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (hk : XInfixAt fnIbNestFrame k)
    (x : IArgs T NFA) (R : SepProp) (ra : Int64) (t : MachineData)
    (j : Nat) (σj : RState) (xj : KImg T.V) (φj : Nat) (rtj : BitVec 64) (w : List (BitVec 64))
    (pw : List (BitVec 64)) :
    (cuts T EL nd f x R ra t).Region ((nfCf T nd f).Outcome 0 x R ra t) (.copy j σj xj φj rtj w pw) := by
  by_cases hlt : j < 32 * x.a.prog.length
  · exact copy_step T nd f hk x R ra t j σj xj φj rtj w pw hlt
  · exact copy_exit T nd f hk x R ra t j σj xj φj rtj w pw hlt

end ConLecheX86.F2.Prove.F11.Nest.Frame.I
