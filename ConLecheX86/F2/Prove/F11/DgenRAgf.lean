import ConLecheX86.F2.Prove.F11.DgenCuts
import ConLecheX86.Prove.F11.Tmaj
import ConLecheX86.F2.Prove.F11.LargeElim
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.FixMakers2
import ConLecheX86.F2.Prove.Store.FixMakersLN2
import ConLecheX86.F2.Prove.Store.MkProjC2
import ConLecheX86.F2.Prove.Store.MkLListC2
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen.RAgf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen

variable (T : TierI)

/-- `nb'`: the bit the text hands to `ib_large_elim_allowed` (esi at [34]). -/
def nb' (a : IArgs T GA) : Bool := a.a.nestedBit || a.a.ms.any (·.member.isNone)

/-- The ghost at the cut `ft` (i = 0) after [37-43]: the room's top past the `4k` bytes of formerTys, slot 4 =
formerTys (the old top), the counter 0. -/
def gFt (a : IArgs T GA) (g : G T) : G T :=
  { g with rt := g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k)), w := g.w.set 4 g.rt, j := 0 }

variable [XHost]

structure Laws (P : Ph T) (a : IArgs T GA) : Prop where
  /-- r_any [29-31]: nothing is made in the scan (one class with a member). -/
  made_any_step : ∀ (t s : MachineData) (g : G T), Common T P a t s g → Prog T a .any g → g.j < nCls T a →
    P.made .any a g ⊢ P.made .any a { g with j := g.j + 1 }
  /-- r_any [26] (`j = nCls`) and [32] (a class without a member). -/
  made_any_guard : ∀ (t s : MachineData) (g : G T), Common T P a t s g → Prog T a .any g → g.j ≤ nCls T a →
    P.made .any a g ⊢ P.made .guard a g
  /-- r_guard: `ib_large_elim_allowed` makes nothing (leC's post = pre); the premise `Prog .formers g` (its
  answer `true`). -/
  made_guard_formers : ∀ (t s : MachineData) (g : G T), Common T P a t s g → Prog T a .formers g →
    P.made .guard a g ⊢ P.made .formers a g
  /-- r_formers: ib_alloc's `round8 (4k)` bytes at the old top (contents any) become formerTys's cells; the
  premises: `Common` before the call (at `g`) and at the cut `ft` (at `gFt g`: `a.rt ≤ g.rt + round8 4k`,
  `IbRoomOK a.rb (g.rt + round8 4k) a.rl`, slot 4 = `g.rt`), `Prog .formers g`, and the new top inside the room
  without a wrap. -/
  made_formers_ft : ∀ (t s s' : MachineData) (g : G T), Common T P a t s g → Prog T a .formers g →
    Common T P a t s' (gFt T a g) → g.rt.toNat + round8 (4 * a.a.p.k) ≤ a.rl.toNat →
    P.made .formers a g ∗ memRegion g.rt (round8 (4 * a.a.p.k)) ⊢ P.made .ft a (gFt T a g)
  /-- r_any [27] (`cmpl $-1, 16(%r12)`, the TMAJ_MEMBER of class j) and r_guard, r_formers (the SHAPE header
  at `pa`: SH_K [37] [43], SH_MEMBERS [42], and leC's `Hdr` at [34]): the argument records in `xcells`,
  read-only, with their access facts (`msRO` carries `RdOK` of each TMAJ). COPY form: header and MS are a
  read-only copy beside the records, `Z` what the copy leaves over (the views' witnesses are their own); copy and
  `Z` are dropped at the region's exits at the level of satisfaction (`agf_sat_drop_left`). -/
  xcells : ∃ (hdr : List (BitVec 64)) (Z : SepProp),
    (P.sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ Z ∗ P.sig.xcells a.a) ∧
    RdOK a.a.pa (8 * hdr.length) ∧ hdr.length = shWords ∧ ShK a.a.p hdr ∧ ShNC a.a.p hdr ∧
    ShResSort a.a.p hdr ∧ ShLarge a.a.p hdr ∧ shMembers hdr = a.a.membA
  /-- r_guard [34] (leC's `Stat`: `p.resSort` a level of the store; at the entry's store, kept by `Ext`). -/
  resSort : ∃ l : ConLeche.Level, a.σ.store.decodeL a.a.p.resSort = some l
  /-- r_guard [34], r_formers [39]: the return cell of a call at `rsp0 - 128` and leC's `lo + 32 ≤ rsp` (its
  frame): `lo + 160 ≤ rsp0`. -/
  need : 160 ≤ P.sig.need

end ConLecheX86.F2.Prove.F11.Dgen.RAgf

namespace ConLecheX86.F2.Prove.F11.Dgen.RAgf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)

/-! ## Helpers: the memory of a cut, opened -/

theorem sat_exists {α : Sort _} {Q : α → SepProp} {m : DataMem} : (m ⊨ (∃∗ x, Q x)) ↔ ∃ x, m ⊨ Q x :=
  ⟨fun ⟨h, ⟨x, hx⟩, hm⟩ => ⟨x, h, hx, hm⟩, fun ⟨x, h, hx, hm⟩ => ⟨h, ⟨x, hx⟩, hm⟩⟩

theorem sat_pure {φ : Prop} {Q : SepProp} {m : DataMem} : (m ⊨ (⌜φ⌝ ∗ Q)) ↔ φ ∧ m ⊨ Q := by
  rw [pure_sepConj]
  exact ⟨fun ⟨h, ⟨hφ, hq⟩, hm⟩ => ⟨hφ, h, hq, hm⟩, fun ⟨hφ, h, hq, hm⟩ => ⟨h, ⟨hφ, hq⟩, hm⟩⟩

/-- **Satisfaction drops a left part** (satisfaction is not exact: `KMatches` of a union gives it of each side;
DgenREntry's `sat_drop_left`). -/
theorem agf_sat_drop_left {P Q : SepProp} {m : DataMem} (h : m ⊨ P ∗ Q) : m ⊨ Q := by
  obtain ⟨h0, ⟨h1, h2, hd, rfl, -, hQ⟩, hk⟩ := h
  exact ⟨h2, hQ, hk.union_right hd⟩

variable [XHost]

theorem wpS_pure {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {φ : Prop} {M : DataMem → Prop} (h : φ → wpS p Q E s M) : wpS p Q E s (fun m => φ ∧ M m) :=
  fun m ⟨hφ, hm⟩ => h hφ m hm

theorem msRO_split : ∀ (j : Nat) (b : BitVec 64) (ms : List TargetMajor),
    msRO b ms = msRO b (ms.take j) ∗ msRO (b + BitVec.ofNat 64 (64 * j)) (ms.drop j)
  | 0, b, ms => by simp [msRO]
  | _ + 1, b, [] => by simp [msRO]
  | j + 1, b, M :: ms => by
    simp only [List.take_succ_cons, List.drop_succ_cons, msRO]
    rw [msRO_split j (b + 64#64) ms, sepConj_assoc]
    have e : b + 64#64 + BitVec.ofNat 64 (64 * j) = b + BitVec.ofNat 64 (64 * (j + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e]

omit [XHost] in
/-- The word list of a TMAJ with its word 2 apart (`TMAJ_MEMBER`'s word). -/
theorem tm_words (b : BitVec 64) (tm : List (BitVec 64)) (h : 3 ≤ tm.length) :
    (b ↦₆₄ᵣ* tm) = ((b + 16#64) ↦₆₄ᵣ tm.getD 2 0#64) ∗ (b ↦₆₄ᵣ* tm.take 2) ∗ ((b + 24#64) ↦₆₄ᵣ* tm.drop 3) := by
  rw [wordsRO_split b tm 2]
  have hd : tm.drop 2 = tm.getD 2 0#64 :: tm.drop 3 := by
    rw [List.drop_eq_getElem_cons (by omega : 2 < tm.length), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 2 < tm.length)]
    rfl
  rw [hd, pointsToWords64RO_cons, List.length_take, Nat.min_eq_left (by omega : 2 ≤ tm.length)]
  have e1 : b + BitVec.ofNat 64 (8 * 2) = b + 16#64 := rfl
  have e2 : b + 16#64 + 8#64 = b + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [e1, e2, sepConj_left_comm]

variable (T : TierI)

/-- A cut's memory without the argument records and the records made. -/
def MemY (a : IArgs T GA) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 120#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 112#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₆₄* g.w) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

omit [XHost] in
theorem mem_eq (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (k : K)
    (s : MachineData) (g : G T) :
    Mem T P a R ra t k s g = P.sig.xcells a.a ∗ P.made k a g ∗ MemY T a R ra t s g := by
  simp only [Mem, MemY]; ac_rfl

/-- **The argument records opened (agf)** from `Laws`' copy form, `X := Z ∗ xc`: opening is the copy (an
entailment), closing drops copy and `Z` at the level of satisfaction. -/
theorem agf_xc {P : Ph T} {a : IArgs T GA} (L : Laws T P a) :
    ∃ (hdr : List (BitVec 64)) (X : SepProp),
      (P.sig.xcells a.a ⊢ (a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ X) ∧
      (∀ {Q : SepProp} {m : DataMem}, (m ⊨ ((a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ X) ∗ Q) →
        m ⊨ P.sig.xcells a.a ∗ Q) ∧
      RdOK a.a.pa (8 * hdr.length) ∧ hdr.length = shWords ∧ ShK a.a.p hdr ∧ ShNC a.a.p hdr ∧
      ShResSort a.a.p hdr ∧ ShLarge a.a.p hdr ∧ shMembers hdr = a.a.membA := by
  obtain ⟨hdr, Z, hZ, h1, h2, h3, h4, h5, h6, h7⟩ := L.xcells
  refine ⟨hdr, Z ∗ P.sig.xcells a.a, hZ, fun {Q m} hm => ?_, h1, h2, h3, h4, h5, h6, h7⟩
  have e : (((a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ (Z ∗ P.sig.xcells a.a)) ∗ Q) =
      (((a.a.pa ↦₆₄ᵣ* hdr) ∗ msRO a.a.msA a.a.ms ∗ Z) ∗ (P.sig.xcells a.a ∗ Q)) := by
    simp only [sepConj_assoc]
  rw [e] at hm
  exact agf_sat_drop_left hm

/-- A precondition strengthened by an entailment (agf). -/
theorem agf_wpS_pre {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B : SepProp} (h : A ⊢ B) (hw : wpS p Q E s B.Satisfies) : wpS p Q E s A.Satisfies :=
  wpS_conseq (M' := B.Satisfies) (fun _ hm => Satisfies.mono h hm) hw

/-- The argument records with the `j`-th TMAJ (at `b`) opened and its word 2 apart. -/
def xcAny (hdr : List (BitVec 64)) (X : SepProp) (ms : List TargetMajor) (msA pa : BitVec 64) (j : Nat)
    (M : TargetMajor) (tm : List (BitVec 64)) (b : BitVec 64) : SepProp :=
  ((b + 16#64) ↦₆₄ᵣ tm.getD 2 0#64) ∗ (b ↦₆₄ᵣ* tm.take 2) ∗ ((b + 24#64) ↦₆₄ᵣ* tm.drop 3) ∗
    HsRO (tmDs tm) M.ds ∗ HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors ∗ NfsTblRO (tmNfs tm) M.nfs ∗
    (pa ↦₆₄ᵣ* hdr) ∗ msRO msA (ms.take j) ∗ msRO (b + 64#64) (ms.drop (j + 1)) ∗ X

theorem xc_any_open {xc X : SepProp} {hdr : List (BitVec 64)} {ms : List TargetMajor} {msA pa : BitVec 64}
    {j : Nat} (hx : xc ⊢ (pa ↦₆₄ᵣ* hdr) ∗ msRO msA ms ∗ X) (hj : j < ms.length) :
    xc ⊢ ∃∗ tm, ⌜TmOK ms[j] tm ∧ RdOK (msA + BitVec.ofNat 64 (64 * j)) 64⌝ ∗
      xcAny hdr X ms msA pa j ms[j] tm (msA + BitVec.ofNat 64 (64 * j)) := by
  refine entails_trans hx ?_
  rw [msRO_split j msA ms, List.drop_eq_getElem_cons hj]
  simp only [msRO, TmajRO, TmajROw, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun tm => Entails.sepExists_right tm ?_
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine Entails.pure_left fun hφ => Entails.pure_right hφ ?_
  rw [tm_words _ tm (by rw [hφ.1.len]; decide)]
  simp only [xcAny]
  xentU

theorem xc_any_close {X : SepProp} {hdr : List (BitVec 64)} {ms : List TargetMajor} {msA pa : BitVec 64}
    {j : Nat} (hj : j < ms.length) (tm : List (BitVec 64))
    (hφ : TmOK ms[j] tm ∧ RdOK (msA + BitVec.ofNat 64 (64 * j)) 64) :
    xcAny hdr X ms msA pa j ms[j] tm (msA + BitVec.ofNat 64 (64 * j)) ⊢ (pa ↦₆₄ᵣ* hdr) ∗ msRO msA ms ∗ X := by
  rw [msRO_split j msA ms, List.drop_eq_getElem_cons hj]
  simp only [msRO, TmajRO, TmajROw, sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_right tm ?_
  simp only [sepConj_assoc, sepConj_pure_left_comm]
  refine Entails.pure_right hφ ?_
  rw [tm_words _ tm (by rw [hφ.1.len]; decide)]
  simp only [xcAny]
  xentU

theorem sat_close_any {xc X Q : SepProp} {hdr : List (BitVec 64)} {ms : List TargetMajor} {msA pa b : BitVec 64}
    {j : Nat}
    (hcl : ∀ {Q' : SepProp} {m' : DataMem}, (m' ⊨ ((pa ↦₆₄ᵣ* hdr) ∗ msRO msA ms ∗ X) ∗ Q') → m' ⊨ xc ∗ Q')
    (hj : j < ms.length) (tm : List (BitVec 64))
    (hφ : TmOK ms[j] tm ∧ RdOK (msA + BitVec.ofNat 64 (64 * j)) 64) (hb : b = msA + BitVec.ofNat 64 (64 * j))
    {m : DataMem} (hm : m ⊨ xcAny hdr X ms msA pa j ms[j] tm b ∗ Q) : m ⊨ xc ∗ Q := by
  subst hb
  exact hcl (Satisfies.mono (sepConj_mono_left (xc_any_close hj tm hφ)) hm)

/-- `m ⊨ anyHeap ∗ R` from `h : m ⊨ A₁ ∗ (A₂ ∗ (… ∗ R))`, `R` a variable: the chain re-associated to the left, so
that `R` is its last part, then `F7.any_frame` (no search: a failed `exact` on these terms is costly). -/
syntax "xdropA " ident : tactic
macro_rules
  | `(tactic| xdropA $h:ident) =>
    `(tactic| (simp only [← sepConj_assoc] at $h:ident; exact ConLecheX86.Prove.F7.any_frame $h))

/-- The cut labels (the tactic's table reader does not see the labels behind `labOf`). -/
abbrev cutLabs : List String :=
  ["ib_gen_rec_check__any", "ib_gen_rec_check__guard", "ib_gen_rec_check__formers", "ib_gen_rec_check__ft",
    "ib_gen_rec_check__mc", "ib_gen_rec_check__cc", "ib_gen_rec_check__fc", "ib_gen_rec_check__ed"]

theorem r_any {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (L : Laws T P a) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.any g) := by
  xenter hk
  obtain ⟨hC, hR, hP⟩ := hpre
  obtain ⟨hjn, hr12, hr13, hrsi, hnone⟩ := hR
  obtain ⟨hdr, X, hx, hcl, hpaR, hhl, hK, hNC, hRS, hLg, hMem⟩ := agf_xc T L
  xrun hk stops cutLabs
  case h.hf =>
    rename_i hnz
    have hj : g.j < a.a.ms.length := by
      have : s.regs.r13.toBitVec ≠ 0#64 := by simpa using hnz
      have : s.regs.r13.toBitVec.toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq (by simpa using h))
      unfold nCls at hr13 hjn; omega
    refine wpS_conseq (M' := fun m => ∃ tm, m ⊨ ((⌜TmOK a.a.ms[g.j] tm ∧
        RdOK (a.a.msA + BitVec.ofNat 64 (64 * g.j)) 64⌝ ∗
        xcAny hdr X a.a.ms a.a.msA a.a.pa g.j a.a.ms[g.j] tm (a.a.msA + BitVec.ofNat 64 (64 * g.j))) ∗
        P.made .any a g ∗ MemY T a R ra t s g)) ?_ ?_
    · intro m hm
      rw [mem_eq] at hm
      have h1 := Satisfies.mono (sepConj_mono_left (xc_any_open hx hj)) hm
      rw [sepExists_sepConj_left] at h1
      exact sat_exists.1 h1
    · apply wpS_exists; intro tm
      refine wpS_conseq (M' := fun m => (TmOK a.a.ms[g.j] tm ∧ RdOK (a.a.msA + BitVec.ofNat 64 (64 * g.j)) 64) ∧
        m ⊨ (xcAny hdr X a.a.ms a.a.msA a.a.pa g.j a.a.ms[g.j] tm (a.a.msA + BitVec.ofNat 64 (64 * g.j)) ∗
          P.made .any a g ∗ MemY T a R ra t s g)) ?_ ?_
      · intro m hm; rw [sepConj_assoc] at hm; exact sat_pure.1 hm
      apply wpS_pure; rintro ⟨hok, hrd⟩
      refine wpS_conseq (M' := SepProp.Satisfies (xcAny hdr X a.a.ms a.a.msA a.a.pa g.j a.a.ms[g.j] tm
        s.regs.r12.toBitVec ∗ P.made .any a g ∗ MemY T a R ra t s g)) (fun m hm => by rw [hr12]; exact hm) ?_
      have hrd0 := hrd
      rw [← hr12] at hrd
      simp only [xcAny, MemY]
      xrun hk stops cutLabs
      ·
        rename_i hne
        have hsome : (a.a.ms[g.j]).member.isNone = false := by
          have hm' := hok.member
          unfold TmMember at hm'
          revert hm'
          rcases a.a.ms[g.j].member with _ | i
          · intro h
            exact absurd (show BitVec.setWidth 32 (tm.getD 2 0#64) = 4294967295#32 from h) (by simpa using hne)
          · intro _; rfl
        xcut (.any { g with j := g.j + 1 })
        · refine ⟨hC, ⟨?_, ?_, ?_, hrsi, ?_⟩, Prog.any_step T a g (g.j + 1) hP⟩
          · show g.j + 1 ≤ nCls T a; unfold nCls; omega
          · show s.regs.r12.toBitVec + 64#64 = a.a.msA + BitVec.ofNat 64 (64 * (g.j + 1))
            rw [hr12, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          · show (s.regs.r13.toBitVec - 1#64).toNat = nCls T a - (g.j + 1)
            have := s.regs.r13.toBitVec.isLt
            rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
            unfold nCls at hr13 ⊢; omega
          · show ((a.a.ms.take (g.j + 1)).any (·.member.isNone)) = false
            rw [List.take_add_one, List.getElem?_eq_getElem hj, List.any_append, hnone]
            simp [hsome]
        · rw [mem_eq]
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (L.made_any_step t s g hC hP hj))) ?_
          refine sat_close_any hcl hj tm ⟨hok, hrd0⟩ hr12 ?_
          simp only [xcAny, MemY]
          xsep hm
        · simp only [rem, nCls]; omega
      ·
        rename_i heq
        have hnn : (a.a.ms[g.j]).member.isNone = true := by
          have hm' := hok.member
          unfold TmMember at hm'
          revert hm'
          rcases a.a.ms[g.j].member with _ | i
          · intro _; rfl
          · intro h; exact absurd heq h.1
        have hany : a.a.ms.any (·.member.isNone) = true :=
          List.any_eq_true.2 ⟨a.a.ms[g.j], List.getElem_mem hj, hnn⟩
        xcut (.guard g)
        · refine ⟨hC, ?_, Prog.any_guard T a g g rfl hP⟩
          show (1#64 : BitVec 64).toNat = _
          simp [hany]
        · rw [mem_eq]
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (L.made_any_guard t s g hC hP hjn))) ?_
          refine sat_close_any hcl hj tm ⟨hok, hrd0⟩ hr12 ?_
          simp only [xcAny, MemY]
          xsep hm
        · simp only [rank, rem, B]; omega
  ·
    rename_i hz
    have hjN : g.j = a.a.ms.length := by
      have : s.regs.r13.toBitVec.toNat = 0 := by rw [hz]; rfl
      unfold nCls at hr13 hjn; omega
    have hany : a.a.ms.any (·.member.isNone) = false := by
      rw [← hnone, hjN, List.take_length]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hw0, -⟩ := id hC
    xcut (.guard g)
    · refine ⟨hC, ?_, Prog.any_guard T a g g rfl hP⟩
      show s.regs.rsi.toBitVec.toNat = _
      rw [hrsi, hw0, hany, Bool.or_false]
    · rw [mem_eq] at hm ⊢
      exact Satisfies.mono (sepConj_mono_right (sepConj_mono_left (L.made_any_guard t s g hC hP hjn))) hm
    · simp only [rank, rem, B]; omega

set_option linter.unusedVariables false in
theorem r_guard {k : Nat} (hk : XInfixAt code k)
    (hle : (@ConLecheX86.F2.Prove.F11.LargeElim.leC RState T.I _).Meets 0 (Kraken.Labels.label! "ib_large_elim_allowed"))
    (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (L : Laws T P a) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.guard g) := by
  xenter hk
  obtain ⟨hC, hR, hP⟩ := hpre
  obtain ⟨htsp, hbx, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hC
  obtain ⟨-, -, -, -, -, hslack, hneed, -⟩ := id hargs
  obtain ⟨-, -, -, harea⟩ := id hacc
  obtain ⟨hdr, X, hx, hcl, hpaR, hhl, hK, hNC, hRS, hLg, hMem⟩ := agf_xc T L
  obtain ⟨l, hl⟩ := L.resSort
  have hN := L.need
  rw [hs0] at hneed harea
  have hsN : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [mem_eq]
  refine agf_wpS_pre (sepConj_mono_left hx) ?_
  simp only [MemY, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell]
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 hlo8]
  xrun hk stops cutLabs
  xcallHe hle with (⟨g.σ, a.S, a.B, g.σ.store, g.x.img.us, a.lo, a.lim, l, a.a.p, nb' T a, a.a.pa, hdr⟩ :
    ConLecheX86.F2.Prove.F11.LargeElim.Args RState) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F11.LargeElim.leC, ConLecheX86.F2.Prove.F11.LargeElim.Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.F11.LargeElim.leC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨by rw [h14]; exact hS, by rw [h15]; exact hB, hbx, ?_, T.store_eq g.σ,
      ⟨hrep.1.wf2, hrep.1.arena, ConLecheX86.Link.decodeL_ext hext hl, ?_⟩, ⟨hhl, hK, hNC, hRS, hLg⟩, ?_⟩
    · have hr : s.regs.rsi.toBitVec.toNat = if nb' T a then 1 else 0 := hR
      rw [BitVec.toNat_setWidth, hr]
      cases nb' T a <;> rfl
    · show a.lo.toNat + 32 ≤ a.lim.toNat
      have h1 : a.lo.toNat + cStackSlack ≤ a.lim.toNat := hslack
      have h2 : cStackSlack = 1048576 := rfl
      omega
    · show a.lo.toNat + 32 ≤ (s.regs.rsp.toBitVec - 8#64).toNat
      rw [hs8]; omega
  case hacc =>
    refine ⟨RdOK.of_wr hka.1.2.1, (RdOK.of_wr hka.1.1).sub 56 8 (by omega), hpaR, ?_⟩
    have h1 := harea.below (n := 128) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8 by rw [htsp]; bv_omega] at h1
  case hstk =>
    have h1 := harea.below (n := 128) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8 by rw [htsp]; bv_omega] at h1
    exact h1.guard (slack := 0) (by show a.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [hs8]; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdropA hm'
  case hret =>
    intro s' hres
    simp only [ConLecheX86.F2.Prove.F11.LargeElim.leC, afterCall, MachineData.noMem] at hres
    obtain ⟨b, hb, hrax⟩ := hres
    simp only [ConLecheX86.F2.Prove.F11.LargeElim.leC, ConLecheX86.F2.Prove.F11.LargeElim.Cells]
    xrun hk stops cutLabs
    · xend
      exact ConLecheX86.F2.Prove.F11.ibC.out_end T ConLecheX86.Prove.Exit.GiveUp.reject h14 h15 rfl hkept (by xdropA hm)
    · rename_i hnz
      have hbt : b = true := by
        cases b
        · exfalso; rw [hrax] at hnz; simp at hnz
        · rfl
      subst hbt
      xcut (.formers g)
      · exact ⟨⟨htsp, hbx, hbp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
          hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩, trivial, Prog.guard_formers T a g g hP hb⟩
      · rw [mem_eq]
        refine hcl ?_
        refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (L.made_guard_formers t s g hC (Prog.guard_formers T a g g hP hb)))) ?_
        simp only [MemY, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, KnotWords, LimitCell]
        rw [ConLecheX86.Prove.Lvl.Zeroness.split8 hlo8]
        xsep hm
      · simp only [rank, rem, B]; omega

omit [XHost] in
/-- A list of 11 words as its 11 words. -/
theorem list11 {w : List (BitVec 64)} (h : w.length = 11) :
    w = [w.getD 0 0#64, w.getD 1 0#64, w.getD 2 0#64, w.getD 3 0#64, w.getD 4 0#64, w.getD 5 0#64, w.getD 6 0#64,
      w.getD 7 0#64, w.getD 8 0#64, w.getD 9 0#64, w.getD 10 0#64] := by
  match w, h with
  | [_, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem wpS_pure3 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B C F : SepProp} {φ : Prop} (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ (C ∗ F))))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ (B ∗ ((⌜φ⌝ ∗ C) ∗ F)))) := by
  refine wpS_conseq (M' := fun m => φ ∧ m ⊨ (A ∗ (B ∗ (C ∗ F)))) ?_ (wpS_pure h)
  intro m hm
  rw [sepConj_assoc, sepConj_pure_left_comm, sepConj_pure_left_comm] at hm
  exact sat_pure.1 hm

omit [XHost] in
/-- [37-38]: `movl` then `shlq $2`: four times the u32. -/
theorem shl2_toNat (y : BitVec 32) : (BitVec.setWidth 64 y <<< 2).toNat = 4 * y.toNat := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := y.isLt
  omega

set_option linter.unusedVariables false in
theorem r_formers {k : Nat} (hk : XInfixAt code k)
    (hia : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (L : Laws T P a) :
    (cuts T P a R ra t).Region ((C T P).Outcome 0 a R ra t) (.formers g) := by
  xenter hk
  obtain ⟨hC, hR, hP⟩ := hpre
  obtain ⟨htsp, hbx, hbp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hwl, hw0, hw1, hw2, hw3,
    hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ := id hC
  obtain ⟨-, -, -, -, -, hslack, hneed, -⟩ := id hargs
  obtain ⟨-, hra, -, harea⟩ := id hacc
  obtain ⟨hdr, X, hx, hcl, hpaR, hhl, hK, hNC, hRS, hLg, hMem⟩ := agf_xc T L
  have hN := L.need
  have hl9 : hdr.length = 9 := hhl
  rw [hs0] at hneed harea
  have hsN : s.regs.rsp.toBitVec.toNat + 120 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 120) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := t.regs.rsp.toBitVec.isLt
    omega
  have hlo8 : a.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by omega
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hts : t.regs.rsp.toBitVec - 120#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 120) (by omega)
  rw [hts] at hsr hsw
  have hw11 := list11 hwl
  rw [mem_eq]
  refine agf_wpS_pre (sepConj_mono_left hx) ?_
  simp only [MemY]
  rw [ConLecheX86.Prove.Lvl.Zeroness.split8 hlo8, ← hbx]
  rw [← hbx] at hpaR
  rw [congrArg (s.regs.rsp.toBitVec ↦₆₄* ·) hw11]
  simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
  xrun hk stops cutLabs
  xcallHe hia with (⟨a.rb, g.rt, a.rl⟩ : AllocArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [ibAllocC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [memRegion_zero, h14, hS]
    xent
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
  case hdf => exact hdf
  case hargs => exact hroom
  case hacc =>
    show IbRoomAcc _ _ _
    rw [F7.callEntry_r14, h14, hS]
    refine ⟨hra.1, hra.2.1, hra.2.2.1, WrOK.within hra.2.2.2 ?_⟩
    dsimp only
    have := hroom.le2
    rw [BitVec.toNat_sub]; omega
  case hstk =>
    have h1 := harea.below (n := 128) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 128 = s.regs.rsp.toBitVec - 8 by rw [htsp]; bv_omega] at h1
    exact h1.guard (slack := 0) (by show a.lo.toNat + 0 ≤ (s.regs.rsp.toBitVec - 8#64).toNat; rw [hs8]; omega)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · xdropA hm'
  case hret =>
    intro s' hres
    have hrax : s'.regs.rax.toBitVec = g.rt := hres.1
    have hk32 : (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)).toNat = a.a.p.k := by
      rw [BitVec.ushiftRight_zero]; exact hK
    have hklt : a.a.p.k < 2 ^ 32 := hk32 ▸ BitVec.isLt _
    have hrdi : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0)) <<< 2).toNat = 4 * a.a.p.k := by
      rw [shl2_toNat, hk32]
    simp only [ibAllocC]
    refine wpS_pure3 (fun hal1 => ?_)
    have hfit : 4 * a.a.p.k ≤ a.rl.toNat - g.rt.toNat := by
      have h1 := hal1.1
      simp only [callEntry, Reg64s.get64, Reg64s.set64] at h1
      rw [hrdi] at h1
      exact h1
    have hr8 : g.rt.toNat + round8 (4 * a.a.p.k) ≤ a.rl.toNat := by
      have := hroom.al_top; have := hroom.al_lim; have := hroom.le2
      unfold round8; omega
    have hnew : (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))).toNat = g.rt.toNat + round8 (4 * a.a.p.k) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.rl.isLt
      omega
    have hset : g.w.set 4 g.rt = [g.w.getD 0 0#64, g.w.getD 1 0#64, g.w.getD 2 0#64, g.w.getD 3 0#64, g.rt,
        g.w.getD 5 0#64, g.w.getD 6 0#64, g.w.getD 7 0#64, g.w.getD 8 0#64, g.w.getD 9 0#64, g.w.getD 10 0#64] := by
      conv => lhs; rw [hw11]
      rfl
    simp only [callEntry, Reg64s.get64, Reg64s.set64]
    rw [hrdi, h14, hS, memRegion_zero]
    have hCft : ∀ s2 : MachineData, s2.regs.rsp = s.regs.rsp → s2.regs.rbx = s.regs.rbx →
        s2.regs.rbp = s.regs.rbp → s2.regs.r14 = s.regs.r14 → s2.regs.r15 = s.regs.r15 → s2.df = false →
        Kept t s2 → Common T P a t s2 (gFt T a g) := by
      intro s2 e1 e2 e3 e4 e5 e6 e7
      refine ⟨by rw [e1]; exact htsp, by rw [e2]; exact hbx, by rw [e3]; exact hbp, by rw [e4]; exact h14,
        by rw [e5]; exact h15, e6, e7, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, ?_, ?_, ?_, ?_, ?_,
        hrep, hgeo, hka, hext, hφ, hext_pk, ?_, ?_⟩
      · show (g.w.set 4 g.rt).length = 11; rw [hset]; rfl
      · show ((g.w.set 4 g.rt).getD 0 0#64).toNat = _; rw [hset]; exact hw0
      · show (g.w.set 4 g.rt).getD 1 0#64 = _; rw [hset]; exact hw1
      · show (g.w.set 4 g.rt).getD 2 0#64 = _; rw [hset]; exact hw2
      · show (g.w.set 4 g.rt).getD 3 0#64 = _; rw [hset]; exact hw3
      · show a.rt.toNat ≤ (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))).toNat
        rw [hnew]; omega
      · show IbRoomOK a.rb (g.rt + BitVec.ofNat 64 (round8 (4 * a.a.p.k))) a.rl
        have := hroom.al_top; have := hroom.le1
        refine ⟨?_, ?_, ?_, hroom.al_lim⟩
        · rw [hnew]; omega
        · rw [hnew]; exact hr8
        · rw [hnew]; unfold round8; omega
    xrun hk stops cutLabs
    xcut (.ft (gFt T a g))
    · refine ⟨hCft _ rfl rfl rfl h14.symm rfl rfl hkept, ⟨Nat.zero_le _, ?_, ?_, ?_⟩, Prog.formers_ft T a g (gFt T a g) rfl hP⟩
      · show hdr.getD 6 0#64 = a.a.membA + BitVec.ofNat 64 (40 * 0)
        rw [← hMem]; simp
      · show s'.regs.rax.toBitVec = (g.w.set 4 g.rt).getD 4 0#64 + BitVec.ofNat 64 (4 * 0)
        rw [hrax, hset]; simp
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = kM T a - 0
        rw [BitVec.toNat_setWidth, hk32]; unfold kM; omega
    · rw [mem_eq]
      refine hcl ?_
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left
        (L.made_formers_ft t s s g hC hP (hCft s rfl rfl rfl rfl rfl hdf hkept) hr8))) ?_
      simp only [MemY, gFt]
      rw [hset, ConLecheX86.Prove.Lvl.Zeroness.split8 hlo8, ← hbx]
      simp only [pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
      rw [hrax] at hm
      xsep hm
    · simp only [rank, rem, B, kM, gFt]; omega

end ConLecheX86.F2.Prove.F11.Dgen.RAgf
