import ConLecheX86.Prove.F11.G4T.Common
import X86WP.Loop.Tactic
import Kraken.X64.Parser
import X86WP.Core
import ConLecheX86Text.F11G4T1
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.Prove.F7.KCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.G4T.FSpec ConLecheX86.Prove.F11.G4T.FCallees ConLecheX86.Prove.F11.G4T.CtorAt
open ConLecheX86.Prove.F11.Leaf (EnvLink instLPXK ilpSig ILA KsLoc famTeleXK ftSig FTA IbFrom IbFromAcc
  EnvListAt)
open ConLecheX86.Prove.Env (envFindC FindArgs EnvImg EnvCells CRecAt CRecOK)

namespace ConLecheX86.Prove.F11.G4T.FormerTy


/-! ## The model's arms -/

section Model

variable (T : TierI)

end Model

/-! ## The argument records, opened and closed -/

section Records

variable [XHost]

/-- The pure facts of `fySig.xcells`. -/
def XF (x : FyA) : Prop :=
  x.hdr.length = shWords ∧ ShK x.p x.hdr ∧ MsTypes x.p x.mw ∧ RdOK x.ap (8 * shWords) ∧
    RdOK (shMembers x.hdr) (8 * x.mw.length)

/-- The cells of `fySig.xcells` with the TMAJ opened at its words `tm`. -/
def XO (x : FyA) (tm : List (BitVec 64)) : SepProp :=
  (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ (x.aM ↦₆₄ᵣ* tm) ∗ tmRest x.M tm

theorem xf_open (x : FyA) :
    (⌜XF x⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ TmajRO x.aM x.M) ⊢
      ∃∗ tm, ⌜XF x ∧ TmOK x.M tm ∧ RdOK x.aM 64⌝ ∗ XO x tm := by
  refine Entails.pure_left fun hX => ?_
  rw [tmajRO_eq, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Entails.sepExists_elim fun tm => ?_
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
  refine Entails.pure_left fun hT => ?_
  refine Entails.sepExists_right tm (Entails.pure_right ⟨hX, hT.1, hT.2⟩ ?_)
  simp only [XO]
  xent

theorem xf_close {x : FyA} {tm : List (BitVec 64)} (hX : XF x) (h1 : TmOK x.M tm) (h2 : RdOK x.aM 64) :
    XO x tm ⊢ ⌜XF x⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ TmajRO x.aM x.M := by
  refine Entails.pure_right hX ?_
  rw [tmajRO_eq]
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (Entails.sepExists_intro tm)))
  refine Entails.trans ?_ (sepConj_mono_right (sepConj_mono_right (Entails.pure_right ⟨h1, h2⟩ (Entails.refl _))))
  simp only [XO]
  xent

theorem sat_openF {A K W I mr R : SepProp} {x : FyA} {m : Mem 64}
    (hm : m ⊨ A ∗ ((K ∗ W ∗ I ∗ (⌜XF x⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗ TmajRO x.aM x.M) ∗
      mr) ∗ R)) :
    ∃ tm, (XF x ∧ TmOK x.M tm ∧ RdOK x.aM 64) ∧ m ⊨ A ∗ ((K ∗ W ∗ I ∗ XO x tm ∗ mr) ∗ R) := by
  have hm1 := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (xf_open x))))))) hm
  obtain ⟨h, hh, hk⟩ := hm1
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh
  obtain ⟨tm, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, sepConj_pure_left_comm,
    sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨tm, hh.1, h, hh.2, hk⟩

theorem wpS_openF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A K W I mr R : SepProp} {x : FyA}
    (h : ∀ tm, XF x ∧ TmOK x.M tm ∧ RdOK x.aM 64 →
      wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ XO x tm ∗ mr) ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ ((K ∗ W ∗ I ∗ (⌜XF x⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗
      TmajRO x.aM x.M) ∗ mr) ∗ R))) :=
  fun m hm => let ⟨tm, hf, hm'⟩ := sat_openF hm; h tm hf m hm'

/-- The memory at the return: the three saved words and the return cell back in the stack area, the records
closed. -/
theorem fin_entF {x : FyA} {tm : List (BitVec 64)} (hX : XF x) (h1 : TmOK x.M tm) (h2 : RdOK x.aM 64)
    {r lo : BitVec 64} (h24 : lo.toNat + 24 ≤ r.toNat) {v0 v1 v2 v3 : BitVec 64} {K W I R : SepProp} :
    (((r - 24#64) ↦₆₄ v0) ∗ ((r - 16#64) ↦₆₄ v1) ∗ ((r - 8#64) ↦₆₄ v2) ∗ (r ↦₆₄ v3) ∗ K ∗ W ∗ I ∗ XO x tm ∗
      memRegion lo ((r - 24#64).toNat - lo.toNat) ∗ R) ⊢
      memRegion r 8 ∗ ((K ∗ W ∗ I ∗ (⌜XF x⌝ ∗ (x.ap ↦₆₄ᵣ* x.hdr) ∗ (shMembers x.hdr ↦₆₄ᵣ* x.mw) ∗
        TmajRO x.aM x.M) ∗ memRegion lo (r.toNat - lo.toNat)) ∗ R) := by
  rw [frame3 h24]
  refine Entails.trans (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (xf_close hX h1 h2))))))))) ?_
  xent

end Records

section Env

variable [XHost]

open ConLecheX86.Prove.Env (EnvImg EnvCells EnvRep EnvAcc ListAt)

/-- The environment's state words: `EnvCells` but its four areas. -/
def EnvHead (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb)

/-- `EnvCells` with ENV's words in front. -/
theorem envCells_eb (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.eb ↦₆₄* e.ews) ∗
      (EnvHead S e ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)) :=
  SepProp.Entails.antisymm (by unfold EnvCells EnvHead; xent) (by unfold EnvCells EnvHead; xent)

theorem envCells_rb (S : BitVec 64) (e : EnvImg) :
    EnvCells S e = (e.rb ↦₆₄* e.rws) ∗
      (EnvHead S e ∗ (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)) :=
  SepProp.Entails.antisymm (by unfold EnvCells EnvHead; xent) (by unfold EnvCells EnvHead; xent)

omit [XHost] in
/-- The list's count: the low half of its first word. -/
theorem list_count {ws : List (BitVec 64)} {lim p : Nat} {ks : List Handle} (h : ListAt ws lim p ks) :
    ((ws.getD p 0#64).setWidth 32).toNat = ks.length := by
  have h2 : ConLecheX86.Prove.Env.u32At ws p 0 = ks.length := h.2.1
  unfold ConLecheX86.Prove.Env.u32At ConLecheX86.Prove.Store.fld at h2
  rw [BitVec.toNat_setWidth]; simpa using h2

omit [XHost] in
theorem sub_div8 {A b : BitVec 64} {p : Nat} (h : A.toNat = b.toNat + 8 * p) : (A - b).toNat = 8 * p := by
  rw [BitVec.toNat_sub]; have := A.isLt; have := b.isLt; omega

end Env

theorem ms_type_val {mw : List (BitVec 64)} {i : Nat} {x : BitVec 64} (hx : x.toNat = 40 * i) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (mw.getD ((x.toNat + 4) / 8) 0#64 >>> (8 * ((x.toNat + 4) % 8))))).toNat =
      (msType mw i).toNat := by
  rw [hx, zx32_toNat, show (40 * i + 4) / 8 = 5 * i by omega, show (40 * i + 4) % 8 = 4 by omega]

theorem formers_get {p : BlockShape} {i : Nat} (h : i < p.members.length) :
    p.formers[i]? = some (p.members[i]).cvT := by
  simp [BlockShape.formers, List.getElem?_map, List.getElem?_eq_getElem h]

theorem formers_none {p : BlockShape} {i : Nat} (h : p.members.length ≤ i) : p.formers[i]? = none := by
  simp [BlockShape.formers, List.getElem?_map, List.getElem?_eq_none h]

/-! ## The cuts -/

variable [XHost] (T : TierI)

inductive Cut | entry | out (tm : List (BitVec 64))

/-- A post `∃ f, ⌜P f⌝ ∗ B f` in the middle of a precondition: one `f` at a time. -/
theorem wpS_exF {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A F : SepProp} {P : Nat → Prop} {B : Nat → SepProp}
    (h : ∀ f, P f → wpS p Q E s (Satisfies (A ∗ (B f ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ ((∃∗ f, ⌜P f⌝ ∗ B f) ∗ F))) := fun m hm => by
  obtain ⟨hh0, hh, hk⟩ := hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hh
  obtain ⟨f, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh
  exact h f hh.1 m ⟨hh0, hh.2, hk⟩

end ConLecheX86.Prove.F11.G4T.FormerTy
