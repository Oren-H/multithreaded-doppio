import ConLecheX86.F2.Prove.F11.G4T.MajorOfMem
import ConLecheX86.F2.Prove.F11.G4T.MajorOfCuts
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4T.MSpec
import ConLecheX86.F2.Prove.F11.G4T.MajorOfModel
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4T ConLecheX86.Prove.F11.G4T.IbTargetMajorOf

open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorOf (code)

/-! ## The stack frame: 104 bytes below the return address, as 8-byte cells -/

theorem frame13 {lo r : BitVec 64} (h : lo.toNat + 104 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion (r - 104#64) 8 ∗ memRegion (r - 96#64) 8 ∗
      memRegion (r - 88#64) 8 ∗ memRegion (r - 80#64) 8 ∗ memRegion (r - 72#64) 8 ∗ memRegion (r - 64#64) 8 ∗
      memRegion (r - 56#64) 8 ∗ memRegion (r - 48#64) 8 ∗ memRegion (r - 40#64) 8 ∗ memRegion (r - 32#64) 8 ∗
      memRegion (r - 24#64) 8 ∗ memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 ∗
      memRegion lo ((r - 104#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have hsub : (r - 104#64).toNat = r.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [memRegion_split_below (n := 104) h, hsub]
  have st : ∀ k : Nat, k + 8 ≤ 104 → r - BitVec.ofNat 64 (k + 8) + BitVec.ofNat 64 8 = r - BitVec.ofNat 64 k := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [show r - BitVec.ofNat 64 104 = r - 104#64 from rfl,
    region_cut (r - 104#64) (r - 96#64) 8 96 104 (st 96 (by decide)) rfl (by decide),
    region_cut (r - 96#64) (r - 88#64) 8 88 96 (st 88 (by decide)) rfl (by decide),
    region_cut (r - 88#64) (r - 80#64) 8 80 88 (st 80 (by decide)) rfl (by decide),
    region_cut (r - 80#64) (r - 72#64) 8 72 80 (st 72 (by decide)) rfl (by decide),
    region_cut (r - 72#64) (r - 64#64) 8 64 72 (st 64 (by decide)) rfl (by decide),
    region_cut (r - 64#64) (r - 56#64) 8 56 64 (st 56 (by decide)) rfl (by decide),
    region_cut (r - 56#64) (r - 48#64) 8 48 56 (st 48 (by decide)) rfl (by decide),
    region_cut (r - 48#64) (r - 40#64) 8 40 48 (st 40 (by decide)) rfl (by decide),
    region_cut (r - 40#64) (r - 32#64) 8 32 40 (st 32 (by decide)) rfl (by decide),
    region_cut (r - 32#64) (r - 24#64) 8 24 32 (st 24 (by decide)) rfl (by decide),
    region_cut (r - 24#64) (r - 16#64) 8 16 24 (st 16 (by decide)) rfl (by decide),
    region_cut (r - 16#64) (r - 8#64) 8 8 16 (st 8 (by decide)) rfl (by decide)]
  simp only [sepConj_assoc]

/-- A give-up's memory: the frame `R` beside anything. -/
theorem any_rest {P Q R : SepProp} {m : DataMem} (h : P ⊢ R ∗ Q) (hm : m ⊨ P) : m ⊨ anyHeap ∗ R := by
  have h1 := SepProp.Satisfies.mono h hm
  rw [SepProp.sepConj_comm] at h1
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) h1

/-- A call's pure answer, taken out of the memory `wpS_callHe` hands to the continuation. -/
theorem wpS_takePure [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B C D : SepProp} {φ : Prop} (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C ∗ D)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D))) := by
  have e : (A ∗ B ∗ ((⌜φ⌝ ∗ C) ∗ D)) = ⌜φ⌝ ∗ (A ∗ B ∗ (C ∗ D)) := by
    rw [sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm, sepConj_pure_left_comm]
  intro m ⟨hh, hp, hk⟩
  rw [e, pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- A call's answer with a witness and a pure fact, taken out of the memory. -/
theorem wpS_takeEx [XHost] {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B D : SepProp} {C : α → SepProp} {φ : α → Prop}
    (h : ∀ v, φ v → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C v ∗ D)))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ v, ⌜φ v⌝ ∗ C v) ∗ D))) := by
  intro m ⟨hh, hp, hk⟩
  simp only [sepExists_sepConj_left, sepExists_sepConj_right] at hp
  obtain ⟨v, hv⟩ := hp
  exact wpS_takePure (h v) m ⟨hh, hv, hk⟩

theorem round8_64 : round8 64 = 64 := rfl

/-- Owned bytes made into a W_IB list of u32 cells inside a `wpS` memory. -/
theorem wpS_ibl [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {X F : SepProp} {a : BitVec 64} {n : Nat} (hb : 4 * n ≤ 2 ^ 64)
    (hX : X ⊢ memRegion a (4 * n) ∗ F)
    (h : ∀ vs : List (BitVec 32), vs.length = n → wpS p Q E s (SepProp.Satisfies (IbList a vs ∗ F))) :
    wpS p Q E s (SepProp.Satisfies X) := by
  intro m hm
  have h1 := SepProp.Satisfies.mono (SepProp.entails_trans hX (sepConj_mono_left (region_ibl a n hb))) hm
  rw [sepExists_sepConj_left] at h1
  obtain ⟨hh, ⟨vs, hv⟩, hk⟩ := h1
  dsimp only at hv
  rw [sepConj_assoc, pure_sepConj] at hv
  exact h vs hv.1 m ⟨hh, hv.2, hk⟩

theorem round8_le (n : Nat) : n ≤ round8 n := by unfold round8; lia

theorem round8_lt (n : Nat) : round8 n < n + 8 := by unfold round8; lia

/-- An allocation of `n ≤ lim - top` bytes keeps the room's invariant at the new top. -/
theorem room_ok_alloc {base top lim : BitVec 64} {n : Nat} (h : IbRoomOK base top lim)
    (hn : n ≤ lim.toNat - top.toNat) :
    IbRoomOK base (top + BitVec.ofNat 64 (round8 n)) lim ∧
      (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hl := lim.isLt
  have hr : top.toNat + round8 n ≤ lim.toNat := by unfold round8; lia
  have e : (top + BitVec.ofNat 64 (round8 n)).toNat = top.toNat + round8 n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : round8 n < 2 ^ 64 := by lia
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by lia)]
  refine ⟨⟨by rw [e]; lia, by rw [e]; lia, ?_, h4⟩, e⟩
  rw [e]; unfold round8; lia

/-- The room's access facts at a higher top. -/
theorem room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; lia

/-- The spine's length is at most the handle (each app node takes two words below its parent). -/
theorem numArgsS_le {st : Store} (hwf : st.WF2) : ∀ (N : Nat) {h : Handle} {n k : Nat}, h < N →
    Red.numArgsS st h n = some k → k ≤ n + h
  | 0, _, _, _, hh, _ => absurd hh (Nat.not_lt_zero _)
  | N + 1, h, n, k, hh, hk => by
    cases hv : st.viewE? h with
    | none => rw [Red.numArgsS, hv] at hk; cases hk
    | some v =>
      by_cases hap : ∃ f a, v = .app f a
      · obtain ⟨f, a, rfl⟩ := hap
        by_cases hf : f < h
        · rw [F5.Spine.numArgsS_app hv hf] at hk
          have := numArgsS_le hwf N (Nat.lt_of_lt_of_le hf (Nat.le_of_lt_succ hh)) hk
          have := app_fn_gap hwf.toWF hv
          simp only [Handle] at *
          lia
        · rw [Red.numArgsS, hv] at hk; simp [hf] at hk
      · have hna : ∀ f a, v ≠ .app f a := fun f a e => hap ⟨f, a, e⟩
        rw [F5.Spine.numArgsS_other hv hna] at hk
        cases hk; lia

/-! ## The cuts -/

inductive Cut
  | entry | find (g : Sp) | outside (g : Sp) | cmp (g : Sp) (j : Nat) (vs : List (BitVec 32))
  | memok (g : Sp) (j : Nat) (vs : List (BitVec 32))

variable [XHost] (T : TierI) (L : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V)

def FindRegs (a : IArgs T Args) (g : Sp) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.r13.toBitVec.toNat = g.args.length ∧ s.regs.rax.toBitVec.toNat = g.hd ∧
    s.regs.rcx.toBitVec.toNat = g.I ∧ s.regs.rdi.toBitVec.toNat = a.a.p.k ∧
    s.regs.rdx.toBitVec.toNat ≤ a.a.p.k ∧
    s.regs.rsi.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * s.regs.rdx.toBitVec.toNat) ∧
    (∀ j (hj : j < s.regs.rdx.toBitVec.toNat) (hk : j < a.a.p.members.length), (a.a.p.members[j]).cvT.name ≠ g.I) ∧
    SpOK a.σ.store a.a.mty g ∧ g.I < 2 ^ 32 ∧ IbRoomOK a.rb (topA a.rt g.args.length) a.rl ∧
    (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length)

def CmpRegs (a : IArgs T Args) (g : Sp) (j : Nat) (vs : List (BitVec 32)) (s : MachineData) : Prop :=
  s.regs.rbx.toBitVec = a.a.pA ∧ s.regs.rbp.toBitVec = a.rt ∧ s.regs.r12.toBitVec = a.rt + 64#64 ∧
    s.regs.r13.toBitVec.toNat = g.args.length ∧ s.regs.rcx.toBitVec.toNat = g.I ∧
    s.regs.rdx.toBitVec.toNat = j ∧ s.regs.rsi.toBitVec = shMembers a.a.hdr + BitVec.ofNat 64 (40 * j) ∧
    s.regs.r8.toBitVec.toNat = g.us ∧ s.regs.r9.toBitVec.toNat = a.a.p.nP ∧ s.regs.r10.toBitVec = a.a.fvA ∧
    s.regs.r11.toBitVec.toNat ≤ a.a.p.nP ∧
    (∀ i, i < s.regs.r11.toBitVec.toNat → g.args.getD i 0 = a.a.fvs.getD i 0) ∧
    a.a.p.memberNames.findIdx? (· == g.I) = some j ∧ g.us = a.a.lv ∧ a.a.p.nP ≤ g.args.length ∧
    SpOK a.σ.store a.a.mty g ∧ g.I < 2 ^ 32 ∧ IbRoomOK a.rb (topA a.rt g.args.length) a.rl ∧
    (topA a.rt g.args.length).toNat = a.rt.toNat + 64 + round8 (4 * g.args.length) ∧
    vs.map BitVec.toNat = a.a.fvs ∧ RdOK a.a.fvA (4 * vs.length)

def CmpMem (a : IArgs T Args) (ra : Int64) (t : MachineData) (g : Sp) (vs : List (BitVec 32)) (R : SepProp)
    (b : BitVec 64) : SepProp :=
  FrameF ra t b ∗ memRegion (b + 56#64) 8 ∗ ((b + 48#64) ↦₆₄ BitVec.ofNat 64 a.a.mty) ∗
    memRegion (b + 40#64) 8 ∗ memRegion (b + 32#64) 8 ∗ ((b + 24#64) ↦₆₄ BitVec.ofNat 64 g.hd) ∗
    ((b + 16#64) ↦₆₄ a.a.fvA) ∗ ((b + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.pfvs.length) ∗ (b ↦₆₄ a.a.pfA) ∗
    memRegion a.lo (b.toNat - a.lo.toNat) ∗
    F7.KCells T.V a.S a.B a.x ∗ KnotWords a.S a.lim a.φ false ∗ IbRoom a.S a.rb (topA a.rt g.args.length) a.rl ∗
    (a.a.pA ↦₆₄ᵣ* a.a.hdr) ∗ (shMembers a.a.hdr ↦₆₄ᵣ* a.a.mw) ∗ (a.a.fvA ↦₃₂ᵣ* vs) ∗
    memRegion a.rt 64 ∗ IbList (a.rt + 64#64) (g.args.map (BitVec.ofNat 32)) ∗
    memRegion (a.rt + 64#64 + BitVec.ofNat 64 (4 * g.args.length))
      (round8 (4 * g.args.length) - 4 * g.args.length) ∗ R

def MemokPre (nd : Nat) (a : IArgs T Args) (t : MachineData) (g : Sp) (j : Nat) (vs : List (BitVec 32))
    (s : MachineData) : Prop :=
  Base T L nd a t s ∧ CmpRegs T a g j vs s ∧ s.regs.r11.toBitVec.toNat = a.a.p.nP

def MemokRegion (nd : Nat) : Prop :=
  ∀ (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) (g : Sp) (j : Nat) (vs : List (BitVec 32))
    (s : MachineData),
    MemokPre T L nd a t g j vs s → SepProp.Satisfies (CmpMem T a ra t g vs R s.regs.rsp.toBitVec) s.dmem →
      Runs (Kraken.Labels.label! "ib_target_major_of__memok") s ((majorOfC T L nd).Outcome 0 a R ra t)

def cuts (nd : Nat) (a : IArgs T Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "ib_target_major_of"
    | .find _ => "ib_target_major_of__find"
    | .outside _ => "ib_target_major_of__outside"
    | .cmp _ _ _ => "ib_target_major_of__cmp"
    | .memok _ _ _ => "ib_target_major_of__memok"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (majorOfC T L nd).args a s ∧ (majorOfC T L nd).acc a s
    | .find g => fun s => Base T L nd a t s ∧ FindRegs T a g s
    | .outside g => fun s => OutPre T L nd a t g s
    | .cmp g j vs => fun s => Base T L nd a t s ∧ CmpRegs T a g j vs s
    | .memok g j vs => fun s => MemokPre T L nd a t g j vs s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((majorOfC T L nd).pre a t.noMem ∗ R))
    | .find g => fun s => SepProp.Satisfies (FindMem T a ra t g R s.regs.rsp.toBitVec)
    | .outside g => fun s => OutMem T a R ra t g s
    | .cmp g _ vs => fun s => SepProp.Satisfies (CmpMem T a ra t g vs R s.regs.rsp.toBitVec)
    | .memok g _ vs => fun s => SepProp.Satisfies (CmpMem T a ra t g vs R s.regs.rsp.toBitVec)
  meas
    | .entry => fun _ => 2 ^ 70
    | .find g => fun s => 2 ^ 68 + (a.a.p.k - s.regs.rdx.toBitVec.toNat)
    | .outside _ => fun _ => 0
    | .cmp _ _ _ => fun s => 2 ^ 66 + (a.a.p.nP - s.regs.r11.toBitVec.toNat)
    | .memok _ _ _ => fun _ => 0

/-- **A give-up of the function itself** (`ibC.out_end`'s proof at `majorOfC`, an `ibEC`: the same `ends`). -/
theorem majorOf_out_end {nd : Nat} {a : IArgs T Args} {F : SepProp} {ra : Int64} {t st : MachineData} {pc : Int64}
    (ha : ConLecheX86.Prove.Exit.GiveUp pc) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ anyHeap ∗ F) :
    (majorOfC T L nd).Outcome 0 a F ra t ⟨st, pc⟩ :=
  Or.inr ⟨⟨ha, h14, h15, hdf, hkept⟩, hm⟩

/-- The children of a live constant node: its name and its level list, below it. -/
theorem const_kids {st : Store} (hwf : st.WF2) {h n us : Nat} (hv : st.viewE? h = some (.const n us)) :
    n < h ∧ us < h := by
  have hn := F5.Spine.node_of_viewE hv
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hn
  have hd := hwf.decodes h ent hent
  rw [hev] at hd
  change (st.decodeE h).isSome at hd
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hd
  rw [Store.decodeE.eq_def, hv] at hE
  simp only at hE
  obtain ⟨N, L, hN, hL, -⟩ := ConLecheX86.Link.opt2_eq_some.mp hE
  simp only [ConLecheX86.Model.below] at hN hL
  split at hN
  · split at hL
    · exact ⟨‹_›, ‹_›⟩
    · cases hL
  · cases hN

/-- The frame's addresses at `b = r - 104` in the forms the entry's stores left (`r` the entry's `rsp`). -/
theorem fb_addrs (r : BitVec 64) :
    r - 104#64 + 104#64 = r ∧ r - 104#64 + 96#64 = r - 8#64 ∧ r - 104#64 + 88#64 = r - 16#64 ∧
    r - 104#64 + 80#64 = r - 24#64 ∧ r - 104#64 + 72#64 = r - 32#64 ∧ r - 104#64 + 64#64 = r - 40#64 ∧
    r - 104#64 + 56#64 = r - 48#64 ∧ r - 104#64 + 48#64 = r - 56#64 ∧ r - 104#64 + 40#64 = r - 64#64 ∧
    r - 104#64 + 32#64 = r - 72#64 ∧ r - 104#64 + 24#64 = r - 80#64 ∧ r - 104#64 + 16#64 = r - 88#64 ∧
    r - 104#64 + 8#64 = r - 96#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

end ConLecheX86.F2.Prove.F11.G4T.IbTargetMajorOf
