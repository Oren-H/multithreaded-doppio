import ConLecheX86.F2.Prove.F11.FvAtMStable
import ConLecheX86.F2.Prove.F11.RfvCode
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Acc2
import X86WP.Loop.Tactic
import X86WP.Mech.Conseq
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvWay
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Store.HotLemmas2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.Rfv.FvAtM
open ConLecheX86.F2.Prove.Walk.Wn (NumSt Place IsPlace)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Says)
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv

open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace

/-- The fragment of `ib_fv_map_at`: its entry block and its five local blocks (the tail jump's target
`ib_nest_hole_img` is outside: an exit). -/
def fvCode : Program := b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19

/-! ## Opening assertions with pure parts -/

theorem frame_open {α : Sort _} {A P : SepProp} {φ : α → Prop} {G : α → SepProp}
    (hP : P ⊢ ∃∗ w, ⌜φ w⌝ ∗ G w) : A ∗ P ⊢ ∃∗ w, ⌜φ w⌝ ∗ (A ∗ G w) := by
  intro h hh
  have h1 := sepConj_mono_right hP h hh
  rw [sepConj_sepExists] at h1
  obtain ⟨w, hw⟩ := h1
  refine ⟨w, ?_⟩
  dsimp only at hw ⊢
  rw [sepConj_pure_left_comm] at hw
  exact hw

theorem sat_open3 {α : Sort _} {A B P R : SepProp} {φ : α → Prop} {G : α → SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ (P ∗ R)) (hP : P ⊢ ∃∗ w, ⌜φ w⌝ ∗ G w) : ∃ w, φ w ∧ m ⊨ A ∗ B ∗ (G w ∗ R) := by
  have h1 : m ⊨ A ∗ B ∗ ((∃∗ w, ⌜φ w⌝ ∗ G w) ∗ R) :=
    Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hP))) hm
  obtain ⟨h, hh, hk⟩ := h1
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨w, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜φ w⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨w, hh.1, h, hh.2, hk⟩

/-- The memory after a maker's call: its post's three ghost values under a pure fact, opened. -/
theorem sat_open3x {α β γ : Type} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    {m : DataMem} (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F)) :
    ∃ a b c, φ a b c ∧ m ⊨ A ∗ B ∗ (C a b c ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, b, c, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a b c⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, b, c, hh.1, h, hh.2, hk⟩

variable [XHost]

theorem fvCode_infix {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) :
    XInfixAt fvCode (k + (t0 ++ b0 ++ b1 ++ b2 ++ b2n1 ++ b3 ++ b3F ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b13o ++ b13a).length) := by
  have e : ConLecheX86.F2.Prove.F11.RfvCode.code = (t0 ++ b0 ++ b1 ++ b2 ++ b2n1 ++ b3 ++ b3F ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b13o ++ b13a) ++
      (fvCode ++ (b20 ++ b21 ++ b22 ++ b23 ++ b24 ++ b25 ++ b26 ++ b27)) := by
    simp only [ConLecheX86.F2.Prove.F11.RfvCode.code, fvCode, List.append_assoc]
  rw [e] at hk
  exact (XInfixAt.append_right hk).append_left

theorem wpS_open3x {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ F)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) :=
  fun m hm => let ⟨a, b, c, hφ, hm'⟩ := sat_open3x hm; h a b c hφ m hm'

theorem wpS_open3 {α : Sort _} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B P R : SepProp} {φ : α → Prop} {G : α → SepProp}
    (hP : P ⊢ ∃∗ w, ⌜φ w⌝ ∗ G w) (h : ∀ w, φ w → wpS p Q E s (Satisfies (A ∗ B ∗ (G w ∗ R)))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ (P ∗ R))) :=
  fun m hm => let ⟨w, hw, hm'⟩ := sat_open3 hm hP; h w hw m hm'

theorem rc_open {V : Tables2} {S B M : BitVec 64} {x : RA V} {img : StoreImg2} {vi : V.Img}
    {ws : NumSt} {f : FvMap} (hF : x.F = f) {α : Sort _} {φ : α → Prop} {G : α → SepProp}
    (hP : FvRO M f ⊢ ∃∗ w, ⌜φ w⌝ ∗ G w) :
    RCells S B M x img vi ws ⊢ ∃∗ w, ⌜φ w⌝ ∗
      (StoreCells2 B S img ∗ V.cells S vi ∗ NWalk S x.lim ws ∗ G w) := by
  unfold RCells; rw [hF]
  exact frame_open (frame_open (frame_open hP))

theorem rc_close {V : Tables2} {S B M : BitVec 64} {x : RA V} {img : StoreImg2} {vi : V.Img}
    {ws : NumSt} {f : FvMap} (hF : x.F = f) {G : SepProp} (hG : G ⊢ FvRO M f) :
    StoreCells2 B S img ∗ V.cells S vi ∗ NWalk S x.lim ws ∗ G ⊢ RCells S B M x img vi ws := by
  unfold RCells; rw [hF]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hG))

/-! ## The record, opened per kind (its five words as a literal list) -/

structure KW where
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64
  dv : List (BitVec 32)
  hv : List (BitVec 32)

def KeyOK (M : BitVec 64) (ds holes : List Handle) (w : KW) : Prop :=
  w.a2.toNat = ds.length ∧ w.a4.toNat = holes.length ∧ RdOK M 40 ∧
  w.dv.map BitVec.toNat = ds ∧ RdOK w.a1 (4 * w.dv.length) ∧
  w.hv.map BitVec.toNat = holes ∧ RdOK w.a3 (4 * w.hv.length)

def KeyCells (M : BitVec 64) (w : KW) : SepProp :=
  (M ↦₆₄ᵣ* [1#64, w.a1, w.a2, w.a3, w.a4]) ∗ (w.a1 ↦₃₂ᵣ* w.dv) ∗ (w.a3 ↦₃₂ᵣ* w.hv)

theorem key_open (M : BitVec 64) (ds holes : List Handle) :
    FvRO M (.keyMap ds holes) ⊢ ∃∗ w, ⌜KeyOK M ds holes w⌝ ∗ KeyCells M w := by
  intro h hh
  obtain ⟨mw, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hlen, h0, h2, h4, hrd⟩, hh⟩ := hh
  rcases mw with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2 h4 hh
  subst h0
  simp only [HsRO, sepConj_sepExists, sepExists_sepConj] at hh
  obtain ⟨hv, dv, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm (_ ↦₃₂ᵣ* dv), pure_sepConj_pure_assoc,
    sepConj_pure_left_comm, pure_sepConj] at hh
  obtain ⟨⟨⟨hd1, hd2⟩, hh1, hh2⟩, hh⟩ := hh
  refine ⟨⟨m1, m2, m3, m4, dv, hv⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h2, h4, hrd, hd1, hd2, hh1, hh2⟩, hh⟩

theorem key_close {M : BitVec 64} {ds holes : List Handle} {w : KW} (hw : KeyOK M ds holes w) :
    KeyCells M w ⊢ FvRO M (.keyMap ds holes) := by
  obtain ⟨h2, h4, hrd, hd1, hd2, hh1, hh2⟩ := hw
  intro h hh
  refine ⟨[1#64, w.a1, w.a2, w.a3, w.a4], ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨rfl, rfl, h2, h4, hrd⟩, ?_⟩
  exact sepConj_mono_right (sepConj_mono (Entails.sepExists_right w.dv (pure_intro ⟨hd1, hd2⟩))
      (Entails.sepExists_right w.hv (pure_intro ⟨hh1, hh2⟩))) h hh

/-- The canon map's record: words 1-4 and the u32 list at word 1. -/
structure CW where
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64
  pv : List (BitVec 32)

def CanonOK (M : BitVec 64) (pfvs : List Handle) (w : CW) : Prop :=
  w.a2.toNat = pfvs.length ∧ RdOK M 40 ∧ w.pv.map BitVec.toNat = pfvs ∧ RdOK w.a1 (4 * w.pv.length)

def CanonCells (M : BitVec 64) (w : CW) : SepProp :=
  (M ↦₆₄ᵣ* [3#64, w.a1, w.a2, w.a3, w.a4]) ∗ (w.a1 ↦₃₂ᵣ* w.pv)

theorem canon_open (M : BitVec 64) (pfvs : List Handle) :
    FvRO M (.canon pfvs) ⊢ ∃∗ w, ⌜CanonOK M pfvs w⌝ ∗ CanonCells M w := by
  intro h hh
  obtain ⟨mw, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hlen, h0, h2, hrd⟩, hh⟩ := hh
  rcases mw with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h2 hh
  subst h0
  simp only [HsRO, sepConj_sepExists] at hh
  obtain ⟨pv, hh⟩ := hh
  dsimp only at hh
  rw [sepConj_pure_left_comm, pure_sepConj] at hh
  obtain ⟨⟨hp1, hp2⟩, hh⟩ := hh
  refine ⟨⟨m1, m2, m3, m4, pv⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h2, hrd, hp1, hp2⟩, hh⟩

theorem canon_close {M : BitVec 64} {pfvs : List Handle} {w : CW} (hw : CanonOK M pfvs w) :
    CanonCells M w ⊢ FvRO M (.canon pfvs) := by
  obtain ⟨h2, hrd, hp1, hp2⟩ := hw
  intro h hh
  refine ⟨[3#64, w.a1, w.a2, w.a3, w.a4], ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨rfl, rfl, h2, hrd⟩, ?_⟩
  exact sepConj_mono_right (Entails.sepExists_right w.pv (pure_intro ⟨hp1, hp2⟩)) h hh

/-- The erase map's record: words 1-4. -/
structure EW where
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64

def EraseCells (M : BitVec 64) (w : EW) : SepProp := M ↦₆₄ᵣ* [2#64, w.a1, w.a2, w.a3, w.a4]

theorem erase_open (M : BitVec 64) : FvRO M .erase ⊢ ∃∗ w, ⌜RdOK M 40⌝ ∗ EraseCells M w := by
  intro h hh
  obtain ⟨mw, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hlen, h0, hrd⟩, hh⟩ := hh
  rcases mw with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getD_cons_zero] at h0
  subst h0
  refine ⟨⟨m1, m2, m3, m4⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨hrd, hh⟩

theorem erase_close {M : BitVec 64} {w : EW} (hw : RdOK M 40) : EraseCells M w ⊢ FvRO M .erase := by
  intro h hh
  refine ⟨[2#64, w.a1, w.a2, w.a3, w.a4], ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨rfl, rfl, hw⟩, hh⟩

/-- The hole map's record: words 1-4 (the NCTX at word 1, the PROG at word 2). -/
structure HW where
  a1 : BitVec 64
  a2 : BitVec 64
  a3 : BitVec 64
  a4 : BitVec 64

def HoleOK (M : BitVec 64) (n : Nat) (w : HW) : Prop := w.a3.toNat = n ∧ RdOK M 40

def HoleCells (M : BitVec 64) (ctx : NestCtx) (prog : List NestHole) (w : HW) : SepProp :=
  (M ↦₆₄ᵣ* [0#64, w.a1, w.a2, w.a3, w.a4]) ∗ NctxRO w.a1 ctx ∗ HolesRO (w.a2 + 8#64) prog

theorem hole_open (M : BitVec 64) (ctx : NestCtx) (prog : List NestHole) (n : Nat) :
    FvRO M (.holeImg ctx prog n) ⊢ ∃∗ w, ⌜HoleOK M n w⌝ ∗ HoleCells M ctx prog w := by
  intro h hh
  obtain ⟨mw, hh⟩ := hh
  dsimp only at hh
  rw [pure_sepConj] at hh
  obtain ⟨⟨hlen, h0, h3, hrd⟩, hh⟩ := hh
  rcases mw with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h3 hh
  subst h0
  refine ⟨⟨m1, m2, m3, m4⟩, ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨h3, hrd⟩, hh⟩

theorem hole_close {M : BitVec 64} {ctx : NestCtx} {prog : List NestHole} {n : Nat} {w : HW}
    (hw : HoleOK M n w) : HoleCells M ctx prog w ⊢ FvRO M (.holeImg ctx prog n) := by
  obtain ⟨h3, hrd⟩ := hw
  intro h hh
  refine ⟨[0#64, w.a1, w.a2, w.a3, w.a4], ?_⟩
  dsimp only
  rw [pure_sepConj]
  exact ⟨⟨rfl, rfl, h3, hrd⟩, hh⟩

inductive Cut | entry

def cuts (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ib_fv_map_at"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ s.regs.rdi = t.regs.rdi ∧ (fvAtC V dm dd).args x s ∧
        (fvAtC V dm dd).acc x s ∧ StackOK dd s ∧ dd < 2 ^ 64
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗ ((fvAtC V dm dd).pre x t.noMem ∗ R))
  meas
    | .entry => fun _ => 0

/-! ## The stack of the erase arm's calls, and the tail jump's call state -/

omit [XHost] in
/-- The top 16 bytes of a reservation `dd` (the pushed word, a callee's return cell) and the `dd - 16` below. -/
theorem grant_pad (r : BitVec 64) {dd : Nat} (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    memRegion (r - BitVec.ofNat 64 dd) dd =
      memRegion (r - 8#64) 8 ∗ (memRegion (r - 16#64) 8 ∗
        memRegion (r - 16#64 - BitVec.ofNat 64 (dd - 16)) (dd - 16)) := by
  obtain ⟨dg, rfl⟩ : ∃ dg, dd = dg + 16 := ⟨dd - 16, by lia⟩
  rw [show dg + 16 - 16 = dg by lia]
  rw [memRegion_split_top (n := 8) (by lia) hd, show dg + 16 - 8 = dg + 8 by lia]
  have ha : r - BitVec.ofNat 64 (dg + 16) = (r - 8#64) - BitVec.ofNat 64 (dg + 8) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [ha, memRegion_split_top (r := r - 8#64) (n := 8) (by lia) (by lia), show dg + 8 - 8 = dg by lia]
  have hb : r - 8#64 - BitVec.ofNat 64 8 = r - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hc : r - 8#64 - BitVec.ofNat 64 (dg + 8) = r - 16#64 - BitVec.ofNat 64 dg := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hb, hc]

/-- A callee's stack 16 bytes below the entry (`pushq; callq`): its reservation `dd - 16` and return cell lie in
the reservation `dd`. -/
theorem stack16 {dd : Nat} {r : BitVec 64} (h : StackAt dd r) (h16 : 16 ≤ dd) (hd : dd < 2 ^ 64) :
    StackAt (dd - 16) (r - 16#64) := by
  obtain ⟨dg, rfl⟩ : ∃ dg, dd = dg + 16 := ⟨dd - 16, by lia⟩
  rw [show dg + 16 - 16 = dg by lia]
  have e : r - 16#64 - BitVec.ofNat 64 dg = r - BitVec.ofNat 64 (dg + 16) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 dg = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine ⟨h.1.within ?_, h.2.within ?_⟩ <;> rw [e, BitVec.sub_self, BitVec.toNat_zero] <;> lia

omit [XHost] in
/-- A tail jump's entry state is a call state of the callee with the caller's reservation `d`. -/
theorem callD_of_sat {P : SepProp} {ra : Int64} {s : MachineData} {d : Nat} (hd : d ≤ 2 ^ 64)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 8) (hdf : s.df = false)
    (hm : s.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗ P) :
    Kraken.X64.SysV.Call d (SepProp.Satisfies P) ra s :=
  ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => sat_split_region hd hm')
    (sat_split_retCell hm)⟩

/-! ## Handles below `2^32` -/

omit [XHost] in
theorem lt32N {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : Node}
    (hv : st.node? h = some v) : h < 2 ^ 32 := by
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  lia

omit [XHost] in
theorem lt32E {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : h < 2 ^ 32 :=
  let ⟨_, hv⟩ := live_of_decodeE hd; lt32N hok hv

omit [XHost] in
theorem lt32L {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat}
    (hd : (st.decodeL h).isSome) : h < 2 ^ 32 := by
  have hne : st.viewL? h ≠ none := by
    intro h0
    rw [Store.decodeL, h0] at hd
    simp at hd
  unfold Store.viewL? at hne
  split at hne
  · exact lt32N hok ‹_›
  · exact absurd rfl hne

omit [XHost] in
theorem any_of {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

abbrev FvOut (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (st : MachineState) : Prop :=
  ConLecheX86.F2.Prove.Walk.Whole.OutcomeW (fvAtC V dm dd) (RBack fvRun dd) dd x R ra t st

theorem fv_exh {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {m : DataMem} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hdf : s.df = false)
    (hk : Kept t s) (hm : m ⊨ anyHeap ∗ R) :
    FvOut V dm dd x R ra t ⟨{ s with dmem := m }, Kraken.Labels.label! "cl_exhausted"⟩ :=
  Or.inl (Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hk⟩, hm⟩)

theorem fv_ret {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hd : dd < 2 ^ 64) (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    {o : Option Handle} {st' : Store} {img' : StoreImg2} {vi' : V.Img} {ws' : NumSt}
    (h1 : fvAt (ConLecheX86.Prove.F11.Replace.FvMap.atLevel x.F t.regs.r12.toBitVec.toNat) t.regs.rdi.toBitVec.toNat x.st = some (o, st'))
    (h2 : st.regs.rax.toBitVec.toNat = optH o) (h3 : RAfter t.regs.r14.toBitVec x st' img' vi' ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 dd) dd ∗
        (RCells t.regs.r14.toBitVec t.regs.r15.toBitVec t.regs.rbx.toBitVec x img' vi' ws' ∗ R)) :
    FvOut V dm dd x R ra t ⟨st, ra⟩ := by
  refine Or.inl (Or.inl ⟨rfl, ⟨by rw [hrsp]; rfl, hdf, hsaved, sysv_ret_mem (by lia) ?_⟩, hkept, trivial⟩)
  refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  exact Entails.sepExists_right o (Entails.sepExists_right st' (Entails.sepExists_right img'
    (Entails.sepExists_right vi' (Entails.sepExists_right ws' (pure_intro ⟨h1, h2, h3⟩)))))

omit [XHost] in
theorem rafter_same {V : Tables2} {dm dd : Nat} {x : RA V} {t : MachineData} {S : BitVec 64}
    (he : REntry dm dd x t) (hv : V.acc S x.vi) : RAfter S x x.st x.img x.vi x.nst := by
  obtain ⟨a1, a2, _, _, _, a6, _⟩ := he
  exact ⟨a1, a2, hv, Grow2.refl _, a6, rfl⟩

omit [XHost] in
theorem getElem?_of_map {dv : List (BitVec 32)} {ds : List Nat} (hd : dv.map BitVec.toNat = ds) {i : Nat}
    (hi : i < dv.length) : ds[i]? = some (dv.getD i 0#32).toNat := by
  subst hd
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## The tail jump into `ib_nest_hole_img` -/

/-- The posts: `holeC`'s at the jump state `s` is `fvAtC`'s at the entry `t` for a hole map (`fvAt` at a hole map's
level is `holeS`), when the jump keeps `rbx r12 r14 r15 rdi`. -/
theorem post_hole {V : Tables2} {dm dd : Nat} {x : RA V} {t s u : MachineData} {ctx : NestCtx}
    {prog : List NestHole} {N : Nat} (hF : x.F = .holeImg ctx prog N) (hbx : s.regs.rbx = t.regs.rbx)
    (h12 : s.regs.r12 = t.regs.r12) (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15)
    (hdi : s.regs.rdi = t.regs.rdi) :
    (holeC V dm dd).post x s.noMem u ⊢ (fvAtC V dm dd).post x t.noMem u := by
  intro h hh
  obtain ⟨o, st', img', vi', ws', hh⟩ := hh
  refine ⟨o, st', img', vi', ws', ?_⟩
  dsimp only at hh ⊢
  rw [pure_sepConj] at hh ⊢
  obtain ⟨⟨h1, h2, h3⟩, hh⟩ := hh
  have hl : ∀ n, ConLecheX86.Prove.F11.Replace.FvMap.atLevel (.holeImg ctx prog N) n = .holeImg ctx prog n := fun _ => rfl
  refine ⟨⟨?_, h2, ?_⟩, ?_⟩
  · rw [hF, hl, fvAt_hole, ← h12, ← hdi]; exact h1 ctx prog N hF
  · rw [← h14]; exact h3
  · rw [← h14, ← h15, ← hbx]; exact hh

/-- **The tail jump's outcome**: an outcome of `ib_nest_hole_img` entered at the jump state `s` is one of
`ib_fv_map_at` entered at `t`. -/
theorem hole_out {V : Tables2} {dm dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {st : MachineState} {ctx : NestCtx} {prog : List NestHole} {N : Nat} (hF : x.F = .holeImg ctx prog N)
    (hsp : s.regs.rsp = t.regs.rsp) (hsaved : Kraken.X64.SysV.SavedRegs t s) (hkept : Kept t s)
    (hdi : s.regs.rdi = t.regs.rdi) (h : ConLecheX86.F2.Prove.Walk.Whole.OutcomeW (holeC V dm dd) (RBack fvRun dd) dd x R ra s st) :
    FvOut V dm dd x R ra t st := by
  refine h.elim (fun h => Or.inl ?_) fun h => Or.inr (h.tail hsp hsaved.1 hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hkept (by funext st0; simp only [fvRun, hsaved.2.2.1, hdi]))
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  have kt : ∀ {u : MachineData}, Kept s u → Kept t u := fun hk =>
    ⟨hk.1.trans hkept.1, hk.2.1.trans hkept.2.1, hk.2.2.1.trans hkept.2.2.1, hk.2.2.2.trans hkept.2.2.2⟩
  rcases h with ⟨hpc, ⟨hrsp, hdf, hsv, hm⟩, hk, -⟩ | ⟨⟨hg, h14', h15', hdf', hk'⟩, hm⟩
  · refine Or.inl ⟨hpc, ⟨by rw [hrsp, hsp], hdf, ?_, ?_⟩, kt hk, trivial⟩
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hsv
      exact ⟨b1.trans hbx, b2.trans hbp, b3.trans h12, b4.trans h13, b5.trans h14, b6.trans h15⟩
    · rw [hsp] at hm
      exact Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hm' => Std.ExtHashMap.sep_mono (fun _ h => h)
        (fun _ hm'' => Satisfies.mono (sepConj_mono_left (post_hole hF hbx h12 h14 h15 hdi)) hm'') hm') hm
  · exact Or.inr ⟨⟨hg, h14'.trans h14, h15'.trans h15, hdf', kt (u := st.data.noMem) hk'⟩, hm⟩

end ConLecheX86.F2.Prove.F11.Rfv.FvAtM
