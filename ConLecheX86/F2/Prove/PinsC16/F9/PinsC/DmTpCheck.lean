import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.Prove.F9.PinsC.BiSlots
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.M4a.NamesLink
import ConLecheX86.M4a.PinnedLink
import X86WP.Loop.Tactic
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser
import ConLecheX86.Prove.F9.PinsC.InternHit
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsBase2R
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
import ConLecheX86.F2.Prove.F7.MipEntry
import ConLecheX86.F2.Prove.F7.MipFast

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of frame32 wpS_open1)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open_if_ns ConLecheX86.F2.Prove.F9.PinsC

/-! ## The code -/

def b0 : Program := ⸨prog|
dm_tp_check:
  pushq %rbx
  pushq %r12
  pushq %r13
  movq %rdi, %rbx
  cmpq $4, 16(%rbx)
  ja cl_exhausted
  xorl %r12d, %r12d⸩

def b1 : Program := ⸨prog|
dm_tp_check__loop:
  cmpq 16(%rbx), %r12
  jae dm_tp_check__yes
  movq 96(%rbx,%r12,8), %r13
  movl %r13d, %edi
  callq env_find
  testq %rax, %rax
  je dm_tp_check__absent
  movl 16(%rax), %edi
  jmp dm_tp_check__defeq⸩

def b2 : Program := ⸨prog|
dm_tp_check__absent:
  movl 8480(%r14), %edi⸩

def b3 : Program := ⸨prog|
dm_tp_check__defeq:
  movq %r13, %rsi
  shrq $32, %rsi
  xorl %edx, %edx
  callq defeq
  testl %eax, %eax
  je dm_tp_check__no
  addl $1, %r12d
  jmp dm_tp_check__loop⸩

def b4 : Program := ⸨prog|
dm_tp_check__yes:
  movl $1, %eax
  jmp dm_tp_check__out⸩

def b5 : Program := ⸨prog|
dm_tp_check__no:
  xorl %eax, %eax⸩

def b6 : Program := ⸨prog|
dm_tp_check__out:
  popq %r13
  popq %r12
  popq %rbx
  retq⸩

def code : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6

/-! ## The model side: `checkTypePinsH` one pin at a time -/

section Model

variable {C : CoreI}

theorem ctp_cons {V : EnvV} {hn ht : Handle} {rest : List (Handle × Handle)} {c c1 c2 : C.CS} {sty : Handle}
    {b : Bool} (h1 : NatPins.typePinStoredHF2 C V hn c = .ok (sty, c1)) (h2 : C.defeq V 0 sty ht c1 = .ok (b, c2)) :
    NatPins.checkTypePinsHF2 C V ((hn, ht) :: rest) c =
      if b then NatPins.checkTypePinsHF2 C V rest c2 else .ok (false, c2) := by
  show (do
    let sty ← NatPins.typePinStoredHF2 C V hn
    if ← C.defeq V 0 sty ht then NatPins.checkTypePinsHF2 C V rest else pure false) c = _
  simp only [bind, StateT.bind, Except.bind, h1, h2]
  cases b <;> rfl

theorem tps_found {V : EnvV} {hn : Handle} {c : C.CS} {ci : CInfoH} (h : V.findV (C.store c) hn = some ci) :
    NatPins.typePinStoredHF2 C V hn c = .ok (ci.cv.type, c) := by
  show (do
    match ← NatPins.findHd C V hn with
    | some ci => pure ci.cv.type
    | none => NatPins.exprHF2 C (.sort .zero)) c = _
  simp only [bind, StateT.bind, Except.bind, NatPins.findHd, NatPins.getSt, h]
  rfl

theorem tps_absent {V : EnvV} {hn : Handle} {c : C.CS} {h : Handle} (hf : V.findV (C.store c) hn = none)
    (hi : NatPins.internExprTF2 (.sort .zero) (C.store c) = some (h, C.store c)) :
    NatPins.typePinStoredHF2 C V hn c = .ok (h, C.withStore c (C.store c)) := by
  show (do
    match ← NatPins.findHd C V hn with
    | some ci => pure ci.cv.type
    | none => NatPins.exprHF2 C (.sort .zero)) c = _
  simp only [bind, StateT.bind, Except.bind, NatPins.findHd, NatPins.getSt, hf]
  change CoreI.liftStore C (NatPins.internExprTF2 (.sort .zero)) c = _
  simp only [CoreI.liftStore, hi]

end Model

theorem internExprT_sortZero_hit {st : Store} (hwf : st.WF2) {h : Handle}
    (hd : st.decodeE h = some (.sort .zero)) :
    NatPins.internExprTF2 (.sort .zero) st = some (h, st) := by
  obtain ⟨uh, hv, -, hu⟩ := ConLecheX86.Link.decodeE_sort_inv hd
  have hvl : st.viewL? uh = some .zero := ConLecheX86.Link.decodeL_inv hu
  have hl : st.mkLZero2 = some (uh, st) := by
    unfold Store.mkLZero2 Store.internL2 Store.intern2
    rw [(hwf.index _ _).mpr (ConLecheX86.Link.node?_of_viewL hvl)]
  have hk : st.mkSort2 uh = some (h, st) := by
    unfold Store.mkSort2 Store.internE2 Store.intern2
    rw [(hwf.index _ _).mpr (ConLecheX86.Link.node?_of_viewE hv)]
  simp only [NatPins.internExprTF2, NatPins.internExprGoF2, NatPins.internLevelTF2, hl, hk]

/-! ## Shared lemmas -/

theorem wpS_ent [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P P' : SepProp} (h : P ⊢ P') (k : wpS p Q E s (Satisfies P')) : wpS p Q E s (Satisfies P) :=
  fun m hm => k m (Satisfies.mono h hm)

theorem blk_off (W : BitVec 64) (k f w : Nat) (hk : k < 8) (hf : f < 11) (hw : w < 16)
    (hW : W.toNat + 8388608 < 2 ^ 64) :
    (ConLecheX86.Prove.F9.PinsC.C16.blkAddr W k f + BitVec.ofNat 64 (8 * w) - W).toNat = 8 * (256 * k + 16 + 16 * f + w) := by
  have hWl := W.isLt
  simp only [ConLecheX86.Prove.F9.PinsC.C16.blkAddr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- A load fact stated by the proof: the stepping goes on with it in the context. -/
theorem wpS_rd [XHost] {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {ea : BitVec 64} {w : Width} {v : w.type} (hrd : X86WP.MemRd (Satisfies P) ea w v)
    (h : X86WP.MemRd (Satisfies P) ea w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hrd

theorem blk_facts {ps : Pins.PinSt} {recs : List (BitVec 64)} {k f : Nat} {q : Pins.PinSetH}
    (hrok : ConLecheX86.Prove.F9.PinsC.C16.PinRecsOK ps recs) (hq : ps.parsed[k]? = some q) (hk : k < 8) (hf : f < 11) :
    recs.getD (256 * k + 16 + 16 * f + 2) 0#64 = BitVec.ofNat 64 (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length ∧ (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length ≤ 4 ∧
      (∀ i (hi : i < (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f).length),
        recs.getD (256 * k + 16 + 16 * f + 12 + i) 0#64 = pack (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f)[i].1 (ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f)[i].2) ∧
      recs.length = 2048 := by
  obtain ⟨hlen, hsz, hrec⟩ := hrok
  have hks : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; exact absurd hq (by simp)
  have hpk : ps.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hks] at hq; exact Option.some.inj hq
  have hR := hrec k hks
  rw [hpk] at hR
  obtain ⟨-, -, -, -, hops⟩ := hR
  obtain ⟨-, -, hntp, -, ht4, -, htp⟩ := hops f hf
  exact ⟨hntp, ht4, htp, hlen⟩

theorem ult_ofNat (j : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    j.ult (BitVec.ofNat 64 n) = decide (j.toNat < n) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The type pins of a parsed variant decode (the pin invariant): a name, an expression. -/
theorem tp_dec {st : Store} {ps : Pins.PinSt} {k f : Nat} {q : Pins.PinSetH} {hn ht : Handle}
    (hI : PinInv st ps) (hq : ps.parsed[k]? = some q) (hj : (hn, ht) ∈ ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f) :
    (∃ n, st.decodeN hn = some n) ∧ (∃ e, st.decodeE ht = some e) := by
  obtain ⟨-, hsz, hdec⟩ := hI
  have hks : k < ps.parsed.size := by
    rcases Nat.lt_or_ge k ps.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; exact absurd hq (by simp)
  have hpk : ps.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hks] at hq; exact Option.some.inj hq
  have hd := hdec k hks
  rw [hpk, List.getElem?_eq_getElem (by lia)] at hd
  unfold ConLecheX86.Model.Pins.decSet at hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hd
  obtain ⟨-, -, -, -, -, -, tps, htps, -⟩ := hd
  have hmem : ConLecheX86.Prove.F9.PinsC.C16.tpsOf q f ∈ q.typePins := by
    unfold ConLecheX86.Prove.F9.PinsC.C16.tpsOf at hj ⊢
    rw [List.getD_eq_getElem?_getD] at hj ⊢
    cases hl : q.typePins[f]? with
    | none => rw [hl] at hj; simp at hj
    | some l => simp only [Option.getD_some]; exact List.mem_of_getElem? hl
  obtain ⟨l', hl⟩ := mapM_some_mem htps hmem
  obtain ⟨p', hp⟩ := mapM_some_mem hl hj
  obtain ⟨a, b, ha, hb, -⟩ := opt2_eq_some.1 hp
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

theorem nnode_of_decodeN {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ v, st.node? h = some (.n v) := by
  have := decodeN_inv hd
  cases n with
  | anonymous => exact ⟨_, node?_of_viewN this⟩
  | str p x => obtain ⟨_, _, hv, -⟩ := this; exact ⟨_, node?_of_viewN hv⟩
  | num p k => obtain ⟨_, hv, -⟩ := this; exact ⟨_, node?_of_viewN hv⟩

theorem nodes_of_decodeN {st : Store} {h : Handle} {n : Name} (hd : st.decodeN h = some n) :
    ∃ ent, st.nodes[h]? = some ent :=
  Option.isSome_iff_exists.1 (isSome_nodes_of_decodeN (by rw [hd]; rfl))

theorem nodes_of_decodeE {st : Store} {h : Handle} {e : Expr} (hd : st.decodeE h = some e) :
    ∃ ent, st.nodes[h]? = some ent :=
  Option.isSome_iff_exists.1 (isSome_nodes_of_decodeE (by rw [hd]; rfl))

theorem pack_lo_toNat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (pack x y))).toNat = x := by
  simp only [pack, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia

theorem pack_hi_toNat {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (pack x y >>> 32).toNat = y := by
  simp only [pack, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; lia

theorem storeStepQ_refl (st : Store) (img : StoreImg2) : StoreStepQ st st img img :=
  ⟨Store.Ext.refl _, ⟨rfl, fun _ _ => rfl, Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩,
    fun _ _ h1 h2 => (by rw [h1] at h2; cases h2), rfl, rfl, rfl, ConLecheX86.Prove.View.StoreStepR.refl _, id⟩

theorem lit_r14 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a15 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r14 = v := h

theorem lit_r15 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a16 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r15 = v := h

theorem lit_rsp {v : BitVec 64} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h : a7.toBitVec = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rsp.toBitVec = v := h

theorem lit_rbx {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a2 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rbx = v := h

theorem lit_rbp {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a8 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rbp = v := h

theorem lit_r12 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a13 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r12 = v := h

theorem lit_r13 {v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64} {z st df dm}
    (h : a14 = v) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.r13 = v := h

theorem lit_rdi {n : Nat} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : UInt64}
    {z st df dm} (h : a6.toBitVec.toNat = n) :
    (MachineData.mk (Reg64s.mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16) z st df dm).regs.rdi.toBitVec.toNat = n := h

theorem lit_df {v : Bool} {R z st df dm} (h : df = v) :
    (MachineData.mk R z st df dm).df = v := h

theorem lit_kept {t : MachineData} {R z st df dm}
    (h : Kept t (MachineData.mk R z st df dm)) :
    Kept t (MachineData.mk R z st df dm) := h

/-! ## The call of `env_find` over an abstract state -/

/-- The ghost with its fuel down. -/
def qf {T : Tables2} (y : QX T) (f : Nat) : QX T := { y with f := f }

theorem qrep_qf {T : Tables2} {y : QX T} {f : Nat} (h : QRep y) (hf : f ≤ y.f) : QRep (qf y f) :=
  ⟨h.img, h.tab, h.env, h.okv, h.pins, Nat.lt_of_le_of_lt hf h.fuel, h.slack, h.wlen, h.wfit, h.stamps, h.lit, h.closed, h.res⟩

/-- The stack area at a call: its return cell taken off the top. -/
theorem area_call {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat) = memRegion lo ((r - 8#64).toNat - lo.toNat) ∗ memRegion (r - 8#64) 8 :=
  ConLecheX86.Prove.F9.Decl.stack_split (n := 8) h

theorem off_const (a : BitVec 64) (b c : Nat) (hcb : c ≤ b) (hb : b < 2 ^ 64) :
    (a + BitVec.ofNat 64 b - (a + BitVec.ofNat 64 c)).toNat = b - c := by
  have ha := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- An H slot widened to 64 bits is the slot's number. -/
theorem dt_sw_hof (hs : List (BitVec 32)) (i : Nat) :
    (BitVec.setWidth 64 (hs.getD i 0#32)).toNat = hslot hs i := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]; rfl

/-! ## The record `env_find` found -/

/-- The environment's cells with ENV's word list in front. -/
def EnvRestE (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws) ∗ (e.rb ↦₆₄* e.rws)

def EnvRestR (S : BitVec 64) (e : EnvImg) : SepProp :=
  ((S + 1248#64) ↦₆₄ e.eb) ∗ ((S + 1256#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.et))) ∗
    ((S + 1264#64) ↦₆₄ (e.eb + BitVec.ofNat 64 (8 * e.ews.length))) ∗
    ((S + 536#64) ↦₆₄ BitVec.ofNat 64 e.n) ∗ ((S + 544#64) ↦₆₄ (e.rb + BitVec.ofNat 64 (8 * e.rt))) ∗
    ((S + 1392#64) ↦₆₄ e.rb) ∗ ((S + 1400#64) ↦₆₄ e.ob) ∗ ((S + 1448#64) ↦₆₄ e.mb) ∗
    (e.eb ↦₆₄* e.ews) ∗ (e.ob ↦₆₄* e.ows) ∗ (e.mb ↦₆₄* e.mws)

theorem envE_eq (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.eb ↦₆₄* e.ews) ∗ EnvRestE S e := by
  unfold EnvCells EnvRestE; ac_rfl

theorem envR_eq (S : BitVec 64) (e : EnvImg) : EnvCells S e = (e.rb ↦₆₄* e.rws) ∗ EnvRestR S e := by
  unfold EnvCells EnvRestR; ac_rfl

theorem crec_of [XHost] {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} {c : CInfoH}
    {rax rdx : BitVec 64} (hr : Env.EnvRep st V img e) (ha : EnvAcc e) (h : CRecAt e c rax rdx) (S : BitVec 64) :
    ∃ (Ab : BitVec 64) (ws : List (BitVec 64)) (Rest : SepProp) (o lim : Nat),
      EnvCells S e = (Ab ↦₆₄* ws) ∗ Rest ∧ rax = Ab + BitVec.ofNat 64 (8 * o) ∧ rdx = Ab ∧ CRecOK ws lim o c ∧
      lim ≤ ws.length ∧ Ab.toNat + 8 * ws.length ≤ 2 ^ 64 ∧ RdOK Ab (8 * ws.length) := by
  obtain ⟨o, ⟨h1, h2, hc⟩ | ⟨h1, h2, hc⟩⟩ := h
  · exact ⟨e.eb, e.ews, EnvRestE S e, o, e.et, envE_eq S e, h1, h2, hc, hr.et_le, hr.eb_geom.2, RdOK.of_wr ha.1⟩
  · exact ⟨e.rb, e.rws, EnvRestR S e, o, e.rt, envR_eq S e, h1, h2, hc, hr.rt_le, (Nat.le_of_lt hr.rb_geom.2),
      RdOK.of_wr ha.2.2.2⟩

/-- **A call of `env_find`** at an ABSTRACT state `s`: every side goal is a hypothesis about `s`; the continuation
gets an abstract state `s2` with the kept registers, `rax` and `rdx` as `Env.envFindC` says, the ghost with its fuel
down, the same shape back. -/
theorem pcall_ef [XHost] {T : Tables2} {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s t : MachineData} {P F : SepProp} {r : BitVec 64}
    {vbx vbp v12 v13 : UInt64}
    (htgt : ∀ m, Satisfies P m → ∀ pr,
      @TargetIs _ (.mk aw) tgt { s with dmem := m } pr (Kraken.Labels.label! "env_find").toBitVec)
    (hef : Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) {y : QX T} {n : Handle}
    (hsp : s.regs.rsp.toBitVec = r) (hbx : s.regs.rbx = vbx) (hbp : s.regs.rbp = vbp)
    (h12 : s.regs.r12 = v12) (h13 : s.regs.r13 = v13)
    (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkt : Kept t s)
    (h14S : t.regs.r14.toBitVec = y.S) (h15B : t.regs.r15.toBitVec = y.B)
    (hdf : s.df = false) (hdi : s.regs.rdi.toBitVec.toNat = n)
    (hmem : P ⊢ QCells y ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F)
    (hal : r.toNat % 16 = 0) (hn : ∃ v, y.st.node? n = some (.n v))
    (hrep : QRep y) (hroom : y.lo.toNat + 8 ≤ r.toNat)
    (hacc : QAcc y) (harea : StackArea y.lo r)
    (hend : ∀ (a' : Int64) (s' : MachineData), GiveUpAt t a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ ((T.cells y.S y.tv ∗ LimitCell y.S y.lim ∗ HCells y.S y.hs ∗ WalkArea y.S y.gen y.wb y.ws ∗
        ConLecheX86.Prove.Store.LitCell y.S y.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells y.S y.num) ∗
        memRegion y.lo ((r - 8#64).toNat - y.lo.toNat) ∗ F)) → E a' s')
    (hk : ∀ (s2 : MachineData) (f' : Nat), f' ≤ y.f →
      s2.regs.rsp.toBitVec = r → s2.regs.rbx = vbx → s2.regs.rbp = vbp → s2.regs.r12 = v12 →
      s2.regs.r13 = v13 → s2.regs.r14 = t.regs.r14 → s2.regs.r15 = t.regs.r15 → Kept t s2 → s2.df = false →
      (match y.V.findV y.st n with
        | none => s2.regs.rax.toBitVec = 0#64
        | some c => CRecAt y.e c s2.regs.rax.toBitVec s2.regs.rdx.toBitVec) →
      wpS rest Q E s2 (Satisfies (QCells (qf y f') ∗ memRegion y.lo (r.toNat - y.lo.toNat) ∗ F))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (Satisfies P) := by
  subst hsp hbx hbp h12 h13
  have h14' : s.regs.r14.toBitVec = y.S := by rw [h14, h14S]
  have h15' : s.regs.r15.toBitVec = y.B := by rw [h15, h15B]
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    have := s.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  refine wpS_callHe (x := ({ st := y.st, V := y.V, img := y.img, e := y.e, n := n, f := y.f } : Env.FindArgs))
    (F := (T.cells y.S y.tv ∗ LimitCell y.S y.lim ∗ HCells y.S y.hs ∗ WalkArea y.S y.gen y.wb y.ws ∗
        ConLecheX86.Prove.Store.LitCell y.S y.lr ∗ ConLecheX86.F2.Prove.F9.PinsC.MemoCells y.S y.num) ∗
      memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) ∗ F)
    htgt hef (by lia) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · simp only [Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
      BitVec.sub_zero, memRegion_zero, h14', h15']
    refine Entails.trans hmem ?_
    rw [area_call hroom]
    simp only [QCells, emp_sepConj]
    rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
    exact Entails.of_eq (by ac_rfl)
  · simp only [Env.envFindC, Env.FindPre, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hrep.img, hrep.env, hn, hdi⟩, hrep.fuel⟩
  · intro s' hres
    simp only [Env.envFindC, MachineData.noMem, callEntry, Reg64s.get64, Reg64s.set64,
      BitVec.sub_zero, memRegion_zero, h14', h15'] at hres ⊢
    obtain ⟨hfd, -⟩ := hres
    refine ConLecheX86.Prove.F9.Decl.wpS_open1 (fun f' hf' => ?_)
    refine wpS_ent ?_ (hk (afterCall s s') f' hf' rfl rfl rfl rfl rfl h14 h15 hkt rfl ?_)
    · rw [area_call hroom]
      simp only [QCells, qf, emp_sepConj]
      rw [show (s.regs.rsp.toBitVec - 8 : BitVec 64) = s.regs.rsp.toBitVec - 8#64 from rfl]
      exact Entails.of_eq (by ac_rfl)
    · revert hfd
      rcases y.V.findV y.st n with _ | c
      · intro h; exact h.1
      · intro h; exact h
  · intro ra a' s' hends hm'
    exact hend a' s' (hends.trans h14 h15 hkt) hm'
  · simp only [Env.envFindC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, h14',
      h15']
    exact ⟨hacc.1, hacc.2.2.1⟩
  · simp only [Reg64s.get64]
    have ha := harea.below (n := 8) (by lia)
    exact ha.guard (slack := 0) (by rw [show BitVec.ofNat 64 8 = 8#64 from rfl] at ha ⊢; rw [hsub]; lia)

/-! ## The added hypothesis: a knot call keeps the layout's view -/

variable [XHost] (A : ArmsIR)

/-- **A growth that moves only the core keeps the layout's view** (what the model's one view `fvx A x` over the whole
loop needs of the knot's `Grows`). -/
def CoreKeepsFv : Prop :=
  ∀ (σ : DS A.C) (g : A.G) (c : A.C.CS) (g' : A.G), A.Grows σ g { σ with core := c } g' →
    A.fv { σ with core := c } g' = A.fv σ g

/-- At the declaration level the view does not read the core. -/
theorem coreKeepsFv_of_atDecl (h : AtDeclR A) : CoreKeepsFv A := by
  intro σ g c g' _
  rw [h, h]

/-! ## The cut table -/

/-- The cuts: the entry, the loop head (the core `c` of the state, the layout `g`), the `defeq` call (the core `c`
at the loop head, the core `c1` after the stored type's lookup, the layout `g1`, the stored type `sty`). -/
inductive Cut where
  | entry
  | loop (c : A.C.CS) (g : A.G)
  | dfq (c c1 : A.C.CS) (g1 : A.G) (sty : Handle)

/-- The loop's state: the entry's state with the core `c`. -/
abbrev stC (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (c : A.C.CS) : DS A.C := { x.σ with core := c }

/-- The type pins of the call. -/
abbrev tpx (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) : List (Handle × Handle) := ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f

/-- What the loop and the call cut keep of the entry's registers and facts. -/
def Frame (W : BitVec 64) (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 24#64 ∧ s.regs.rbp = t.regs.rbp ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧ t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
    s.regs.rbx.toBitVec = ConLecheX86.Prove.F9.PinsC.C16.blkAddr W x.a.k x.a.f ∧ x.a.k < 8 ∧ x.a.f < 11 ∧ x.σ.pst.parsed[x.a.k]? = some x.a.q ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ x.lo.toNat + ConLecheX86.Prove.F9.PinsC.C16.dmNeed ≤ t.regs.rsp.toBitVec.toNat ∧
    (A.Acc x.S x.B ∧ DeclRd x.S x.d) ∧ StackArea x.lo t.regs.rsp.toBitVec

/-- The stack cells of the loop: the three saved words, the call's return slot, the rest of the area. -/
def StkCells (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (ra : Int64) (t : MachineData) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗ ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
    memRegion (t.regs.rsp.toBitVec - 32#64) 8 ∗
    memRegion x.lo ((t.regs.rsp.toBitVec - 32#64).toNat - x.lo.toNat)

/-- The stack cells from the loop's stack pointer `r = rsp - 24`. -/
theorem stk_at (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (ra : Int64) (t : MachineData) (r : BitVec 64)
    (hr : r = t.regs.rsp.toBitVec - 24#64) :
    StkCells A x ra t = (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 8#64) ↦₆₄ t.regs.r12.toBitVec) ∗ (r ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (r - 8#64) 8 ∗
      memRegion x.lo ((r - 8#64).toNat - x.lo.toNat)) := by
  subst hr
  simp only [StkCells]
  rw [show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

omit [XHost] in
/-- The memory at the `ret`: the three saved words and the call slot back into the stack area. -/
theorem ret_mem {lo : BitVec 64} {t : MachineData} {ra : Int64} {P R : SepProp} {m : Mem 64} {v1 v2 v3 : BitVec 64}
    (r : BitVec 64) (hr : r = t.regs.rsp.toBitVec - 24#64) (hneed : lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat)
    (hm : m ⊨ (((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ v1) ∗ ((r + 8#64) ↦₆₄ v2) ∗ (r ↦₆₄ v3) ∗
      memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat)) ∗ P ∗ R) :
    m ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((P ∗ memRegion lo (t.regs.rsp.toBitVec.toNat - lo.toNat)) ∗ R) := by
  subst hr
  rw [show t.regs.rsp.toBitVec - 24#64 + 24#64 = t.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 16#64 = t.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 + 8#64 = t.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hm
  rw [stack_split lo t.regs.rsp.toBitVec 32 hneed, show BitVec.ofNat 64 32 = 32#64 from rfl, frame32]
  have hm' := Satisfies.mono (sepConj_mono_left (sepConj_mono_right (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm
  xsep hm'

omit [XHost] in
theorem liftC_of_core {C : CoreI} {α : Type} {m : WM C.CS α} {σ : DS C} {a : α} {c : C.CS}
    (h : m σ.core = .ok (a, c)) : liftC C m σ = .ok (a, { σ with core := c }) := by
  unfold liftC; rw [h]

def cuts2 (W : BitVec 64) (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut A) where
  lab
    | .entry => "dm_tp_check"
    | .loop .. => "dm_tp_check__loop"
    | .dfq .. => "dm_tp_check__defeq"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (dmTpCheckCR A W).args x s ∧ (dmTpCheckCR A W).acc x s
    | .loop c g => fun s => Frame A W x t s ∧ s.regs.r12.toBitVec.toNat ≤ (tpx A x).length ∧
        A.LoOK g x.lo ∧ A.Grows x.σ x.g (stC A x c) g ∧ A.fv (stC A x c) g = fvxR A x ∧
        NatPins.checkTypePinsHF2 A.C (fvxR A x) (tpx A x) x.σ.core =
          NatPins.checkTypePinsHF2 A.C (fvxR A x) ((tpx A x).drop s.regs.r12.toBitVec.toNat) c
    | .dfq c c1 g1 sty => fun s => Frame A W x t s ∧
        ∃ hn ht, (tpx A x)[s.regs.r12.toBitVec.toNat]? = some (hn, ht) ∧ s.regs.r13.toBitVec = ConLecheX86.Prove.Store.pack hn ht ∧
          hn < 2 ^ 32 ∧ ht < 2 ^ 32 ∧ s.regs.rdi.toBitVec.toNat = sty ∧
          A.LiveH (stC A x c1) sty ∧ ((A.C.store (stC A x c1).core).decodeE sty).isSome ∧ A.LiveH (stC A x c1) ht ∧
          A.LoOK g1 x.lo ∧ A.Grows x.σ x.g (stC A x c1) g1 ∧ A.fv (stC A x c1) g1 = fvxR A x ∧
          NatPins.checkTypePinsHF2 A.C (fvxR A x) (tpx A x) x.σ.core =
            NatPins.checkTypePinsHF2 A.C (fvxR A x) ((tpx A x).drop s.regs.r12.toBitVec.toNat) c ∧
          NatPins.typePinStoredHF2 A.C (fvxR A x) hn c = .ok (sty, c1)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((dmTpCheckCR A W).pre x t.noMem ∗ R))
    | .loop c g => fun _ => SepProp.Satisfies (StkCells A x ra t ∗ (ACellsR A x.S x.B x.d (stC A x c) g ∗ R))
    | .dfq _ c1 g1 _ => fun _ => SepProp.Satisfies (StkCells A x ra t ∗ (ACellsR A x.S x.B x.d (stC A x c1) g1 ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop .. => fun s => 2 * ((tpx A x).length - s.regs.r12.toBitVec.toNat) + 1
    | .dfq .. => fun s => 2 * ((tpx A x).length - s.regs.r12.toBitVec.toNat)

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T)
    (hV : PinsVIR A T W) (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts2 A W x R ra t).Region ((dmTpCheckCR A W).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨h14, h15, ⟨hdi, hk8, hf8, hq⟩, hlo, hneed⟩, ⟨⟨hacc, hdacc⟩, hsa⟩⟩ := hpre
  simp only [dmTpCheckCR, amCR, ACellsR, MachineData.noMem] at hneed hmem ⊢
  simp only [ConLecheX86.Prove.F9.PinsC.C16.dmNeed] at hneed
  have hH : VHeldR A x.S x.B x.σ x.g := vheld_ofR A hmem (by xent)
  obtain ⟨x0, recs, F0, hsplit, hrok, hWfit, hWacc, hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0⟩ :=
    hV.splitR x.S x.B x.σ x.g x.lo hlo hH
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hsplit)))) ?_
  rw [← hsp, stack_split x.lo s.regs.rsp.toBitVec 32 (by lia), frame32]
  have hoff : (s.regs.rdi.toBitVec + 16#64 - W).toNat = 8 * (256 * x.a.k + 16 + 16 * x.a.f + 2) := by
    rw [hdi]; exact blk_off W x.a.k x.a.f 2 hk8 hf8 (by decide) hWfit
  have hWw := hWacc hacc
  have hrd16 : RdOK (s.regs.rdi.toBitVec + 16#64) 8 := by
    rw [X86WP.eq_add_of_toNat hoff]; exact RdOK.of_wr (hWw.sub _ 8 (by lia))
  obtain ⟨hrd32, hwr32⟩ := hsa.guard (slack := 32) (by lia)
  have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw16 : WrOK (s.regs.rsp.toBitVec - 16#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hw24 : WrOK (s.regs.rsp.toBitVec - 24#64) 8 := hwr32.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  xrun hk
  refine wpS_rd (ea := s.regs.rdi.toBitVec + 16#64) (w := .W64)
    (v := recs.getD (256 * x.a.k + 16 + 16 * x.a.f + 2) 0#64) ?_ (fun hrd => ?_)
  · rw [show 256 * x.a.k + 16 + 16 * x.a.f + 2 = 8 * (256 * x.a.k + 16 + 16 * x.a.f + 2) / 8 by lia]
    exact ConLecheX86.Prove.Store.MemRd.of_words64_in (by xent) hoff (by lia) (by have := hrok.1; lia)
  have h14' := hsaved.2.2.2.2.1
  have h15' := hsaved.2.2.2.2.2
  obtain ⟨g0, hent0, hgr0, hfv0, hlo0'⟩ := hclose0 x0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rfl,
    rfl, rfl, rfl⟩ hrep0
  have hcnt := (blk_facts hrok hq hk8 hf8).1
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.exhausted h14' h15' hdf hkept, by xdrop hm⟩
  ·
    xcut (.loop x.σ.core g0)
    · refine ⟨⟨by show s.regs.rsp.toBitVec - 24#64 = _; rw [hsp], hsaved.2.1, h14', h15', hdf, hkept,
        by rw [← h14', h14], by rw [← h15', h15], hdi, hk8, hf8, hq, by rw [← hsp]; exact hal,
        by rw [← hsp]; exact hneed, ⟨hacc, hdacc⟩, by rw [← hsp]; exact hsa⟩, Nat.zero_le _, hlo0', hgr0, hfv0,
        rfl⟩
    · have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left (sepConj_mono_left (sepConj_mono_right hent0))))))) hm
      simp only [StkCells, ACellsR, stC]
      rw [← hsp, ← hsaved.1, ← hsaved.2.2.1, ← hsaved.2.2.2.1]
      xsep hm'
    · show 2 * ((ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f).length - 0) + 1 < 2 ^ 64
      have := (blk_facts hrok hq hk8 hf8).2.1
      lia

set_option maxHeartbeats 4000000 in
theorem r_loop {k : Nat} (hk : XInfixAt code k) (T : Tables2) (W : BitVec 64) (hP : PinsCIR A T)
    (hV : PinsVIR A T W) (hEF : Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find"))
    (x : AArgsR A ConLecheX86.Prove.F9.PinsC.C16.TCArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : A.C.CS) (g : A.G) :
    (cuts2 A W x R ra t).Region ((dmTpCheckCR A W).Outcome 0 x R ra t) (.loop c g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h14', h15', hdf, hkept, h14, h15, hbx, hk8, hf8, hq, hal, hneed, ⟨hacc, hdacc⟩, hsa⟩, hj, hlo,
    hgr, hfv, hM⟩ := hpre
  simp only [ConLecheX86.Prove.F9.PinsC.C16.dmNeed] at hneed
  have hH : VHeldR A x.S x.B (stC A x c) g := by
    have h := hmem
    simp only [ACellsR] at h
    exact vheld_ofR A h (by xent)
  obtain ⟨x0, recs, F0, hsplit, hrok, hWfit, hWacc, hS0, hB0, hst0, hV0, hlo0, hrep0, hacc0, hclose0, hmake0⟩ :=
    hV.splitR x.S x.B (stC A x c) g x.lo hlo hH
  rw [stk_at A x ra t s.regs.rsp.toBitVec hsp]
  simp only [ACellsR]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hsplit))) ?_
  have hoff : (s.regs.rbx.toBitVec + 16#64 - W).toNat = 8 * (256 * x.a.k + 16 + 16 * x.a.f + 2) := by
    rw [hbx]; exact blk_off W x.a.k x.a.f 2 hk8 hf8 (by decide) hWfit
  have hWw := hWacc hacc
  have hrd16 : RdOK (s.regs.rbx.toBitVec + 16#64) 8 := by
    rw [X86WP.eq_add_of_toNat hoff]; exact RdOK.of_wr (hWw.sub _ 8 (by lia))
  obtain ⟨hcnt, hlen4, htpw, hrl⟩ := blk_facts hrok hq hk8 hf8
  obtain ⟨hrd32, hwr32⟩ := hsa.guard (slack := 32) (by lia)
  have hsw : WrOK (s.regs.rsp.toBitVec - 8#64) 40 := by
    rw [hsp, show t.regs.rsp.toBitVec - 24#64 - 8#64 = t.regs.rsp.toBitVec - BitVec.ofNat 64 32 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    exact hwr32
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 24 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  refine wpS_rd (ea := s.regs.rbx.toBitVec + 16#64) (w := .W64)
    (v := recs.getD (256 * x.a.k + 16 + 16 * x.a.f + 2) 0#64) ?_ (fun hrd => ?_)
  · rw [show 256 * x.a.k + 16 + 16 * x.a.f + 2 = 8 * (256 * x.a.k + 16 + 16 * x.a.f + 2) / 8 by lia]
    exact ConLecheX86.Prove.Store.MemRd.of_words64_in (by xent) hoff (by lia) (by lia)
  rw [hcnt] at hrd
  xrun hk
  ·
    rename_i hlt
    have hjl : s.regs.r12.toBitVec.toNat < (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f).length := by
      rw [ult_ofNat _ (by lia)] at hlt; simpa using hlt
    have hpw := htpw _ hjl
    generalize hpj : (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)[s.regs.r12.toBitVec.toNat] = pj at hpw
    obtain ⟨hn, ht⟩ := pj
    have hoff2 : (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 96#64 - W).toNat =
        8 * (256 * x.a.k + 16 + 16 * x.a.f + 12 + s.regs.r12.toBitVec.toNat) := by
      rw [hbx]
      have hWl := W.isLt
      simp only [ConLecheX86.Prove.F9.PinsC.C16.blkAddr, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul]
      lia
    have hrd96 : RdOK (s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 96#64) 8 := by
      rw [X86WP.eq_add_of_toNat hoff2]; exact RdOK.of_wr (hWw.sub _ 8 (by lia))
    refine wpS_rd (ea := s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 8#64 + 96#64) (w := .W64)
      (v := pack hn ht) ?_ (fun hrd2 => ?_)
    · rw [← hpw, show 256 * x.a.k + 16 + 16 * x.a.f + 12 + s.regs.r12.toBitVec.toNat =
        8 * (256 * x.a.k + 16 + 16 * x.a.f + 12 + s.regs.r12.toBitVec.toNat) / 8 by lia]
      exact ConLecheX86.Prove.Store.MemRd.of_words64_in (by xent) hoff2 (by lia) (by lia)
    generalize hpw : pack hn ht = pw at hrd2
    xnorm_at hrd2
    xnorm_at hrd96
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hds, -, -⟩ := hV.pv x.S x.B (stC A x c) g x.lo 0 hlo hH
    have hmemj : (hn, ht) ∈ ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f := hpj ▸ List.getElem_mem hjl
    obtain ⟨⟨nm, hnm⟩, ⟨te, hte⟩⟩ := tp_dec hds.2.1 hq hmemj
    have hlvn : A.LiveH (stC A x c) hn := hP.live_mpr _ _ hds.2.2.2 (nodes_of_decodeN hnm)
    have hlvt : A.LiveH (stC A x c) ht := hP.live_mpr _ _ hds.2.2.2 (nodes_of_decodeE hte)
    have hn32 := A.live_lt hlvn
    have ht32 := A.live_lt hlvt
    have hr14 : s.regs.r14.toBitVec = x0.S := by rw [h14', h14, hS0]
    have hr15 : s.regs.r15.toBitVec = x0.B := by rw [h15', h15, hB0]
    have hq0 := hacc0 hacc
    xrun hk
    generalize hfl : Flags.sub s.regs.r12.toBitVec (BitVec.ofNat 64 (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f).length) = fl
    generalize hdi : BitVec.setWidth 64 (BitVec.setWidth 32 pw) = di
    have hroom8 : x0.lo.toNat + 8 ≤ s.regs.rsp.toBitVec.toNat := by rw [hlo0]; lia
    have harea0 : StackArea x0.lo s.regs.rsp.toBitVec := by
      rw [hlo0, hsp]; exact hsa.below (n := 24) (by lia)
    refine pcall_ef (r := s.regs.rsp.toBitVec) (t := t) (y := x0) (n := hn)
      (F := ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec ∗
        (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r12.toBitVec ∗ s.regs.rsp.toBitVec ↦₆₄ t.regs.r13.toBitVec) ∗
        DeclCells x.S x.d ∗ (W ↦₆₄* recs ∗ F0) ∗ R) (by xtgt) hEF
      (lit_rsp rfl) (lit_rbx rfl) (lit_rbp rfl) (lit_r12 rfl) (lit_r13 rfl) (lit_r14 h14') (lit_r15 h15')
      (lit_kept hkept) (by rw [h14, hS0]) (by rw [h15, hB0]) (lit_df hdf)
      (lit_rdi (by rw [← hdi, ← hpw]; exact pack_lo_toNat hn32 ht32)) ?m
      (by lia) (by rw [hst0]; exact nnode_of_decodeN hnm) hrep0 hroom8 hq0 harea0 ?e ?k
    case m =>
      rw [area_call hroom8, hlo0]
      first
        | exact Entails.of_eq (by ac_rfl)
        | xent
    case e =>
      intro a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨hends, by xdrop hm'⟩))
    case k =>
      intro s2 f' hf' hsp2 hbx2 hbp2 h122 h132 h142 h152 hkt2 hdf2 hres2
      have hr14s : s2.regs.r14.toBitVec = x0.S := by rw [h142, h14, hS0]
      have hrep1 := qrep_qf hrep0 hf'
      simp only [QCells, qf]
      cases hfv1 : x0.V.findV x0.st hn with
      | none =>
        simp only [hfv1] at hres2
        have hHl : x0.hs.length = 4096 := hrep0.pins.1
        have hoffH : (s2.regs.r14.toBitVec + 8480#64 - (x0.S + 8192#64)).toNat = 288 := by
          rw [hr14s]; exact off_const x0.S 8480 8192 (by lia) (by lia)
        have hrdH : RdOK (s2.regs.r14.toBitVec + 8480#64) 4 :=
          hq0.2.2.2.1.within (by rw [hoffH, hHl]; lia)
        refine wpS_rd (ea := s2.regs.r14.toBitVec + 8480#64) (w := .W32) (v := x0.hs.getD 72 0#32) ?_
          (fun hrdh => ?_)
        · rw [show (72 : Nat) = 288 / 4 from rfl]
          exact X86WP.Heap.MemRd.of_words32_in (a := x0.S + 8192#64)
            (by (try simp only [HCells, ConLecheX86.Prove.F9.PinsB.HCells]); xent) hoffH (by decide)
            (by rw [hHl]; decide)
        xnorm_at hrdh
        obtain ⟨g1, hent1, hgr1, hfvm, hlo1⟩ := hmake0 (qf x0 f')
          ⟨rfl, rfl, storeStepQ_refl _ _, rfl, rfl, rfl, rfl, hf', rfl, rfl, rfl, id, rfl⟩ hrep1
        have ew : withStR A (stC A x c) (qf x0 f').st = stC A x (A.C.withStore c (A.C.store c)) := by
          show withStR A (stC A x c) x0.st = _
          rw [hst0]; rfl
        rw [ew] at hent1 hgr1 hfvm
        have hPd : (stOR A (stC A x c)).decodeE (hslot x0.hs 72) = some (.sort .zero) := by
          have h := dec_BI_PROP hrep0.pins
          rw [hst0] at h
          exact h
        have hlvP : A.LiveH (stC A x c) (hslot x0.hs 72) := hP.live_mpr _ _ hds.2.2.2 (nodes_of_decodeE hPd)
        have hfa : (fvxR A x).findV (A.C.store c) hn = none := by
          rw [← hfv, ← hV0]
          rw [hst0] at hfv1
          exact hfv1
        have hst1 : NatPins.typePinStoredHF2 A.C (fvxR A x) hn c =
            .ok (hslot x0.hs 72, A.C.withStore c (A.C.store c)) :=
          tps_absent hfa (internExprT_sortZero_hit hds.2.2.2 hPd)
        xrun hk
        xcut (.dfq c (A.C.withStore c (A.C.store c)) g1 (hslot x0.hs 72))
        · refine ⟨?fr, hn, ht, ?gj, ?gw, by lia, by lia, dt_sw_hof x0.hs 72, A.live_grows hgr1 hlvP,
            A.dec_grows hgr1 (Option.isSome_iff_exists.2 ⟨_, hPd⟩), A.live_grows hgr1 hlvt, hlo1, A.grows_trans hgr hgr1, hfvm.trans hfv, ?gm, hst1⟩
          case gj => rw [h122]; exact (List.getElem?_eq_getElem hjl).trans (congrArg some hpj)
          case gw => rw [h132]; exact hpw.symm
          case gm => rw [h122]; exact hM
          case fr =>
            exact ⟨lit_rsp (by rw [hsp2, hsp]), lit_rbp (hbp2.trans hbp), lit_r14 h142, lit_r15 h152,
              lit_df hdf2, lit_kept hkt2, h14, h15, by rw [lit_rbx hbx2]; exact hbx, hk8, hf8, hq, hal, hneed,
              ⟨hacc, hdacc⟩, hsa⟩
        · simp only [ACellsR]
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hent1))) ?_
          rw [stk_at A x ra t s.regs.rsp.toBitVec hsp]
          simp only [QCells, qf]
          rw [area_call hroom8, hlo0] at hm
          xsep hm
        · rw [lit_r12 h122]; lia
      | some ci =>
        simp only [hfv1] at hres2
        have hne0 : s2.regs.rax.toBitVec ≠ 0#64 := ConLecheX86.F2.Prove.Env.CRecAt.rax_ne_zero hrep0.env hres2
        obtain ⟨dci, hdci⟩ := Option.isSome_iff_exists.1 (findV_decCI_isSome hrep0.okv hfv1)
        obtain ⟨-, -, hty⟩ := decCV_iff.1 (decCI_cv hdci)
        rw [hst0] at hty
        have hlvT : A.LiveH (stC A x c) ci.cv.type := hP.live_mpr _ _ hds.2.2.2 (nodes_of_decodeE hty)
        have hfa : (fvxR A x).findV (A.C.store c) hn = some ci := by
          have h := hfv1
          rw [← hfv, ← hV0]
          rw [hst0] at h
          exact h
        have hst1 : NatPins.typePinStoredHF2 A.C (fvxR A x) hn c = .ok (ci.cv.type, c) := tps_found hfa
        obtain ⟨g1, hent1, hgr1, hfvm, hlo1⟩ := hclose0 (qf x0 f')
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf', rfl, rfl, rfl, rfl⟩ hrep1
        obtain ⟨Ab, ws, Rest, o, lim, hEnv, hax, -, hcr, hlim, hg, hRA⟩ := crec_of hrep0.env hq0.2.2.1 hres2 x0.S
        rw [hEnv]
        have ho6 : o + 6 ≤ ws.length := by have := hcr.1; lia
        have haxN : s2.regs.rax.toBitVec.toNat = Ab.toNat + 8 * o := by
          rw [hax, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : 8 * o < 2 ^ 64),
            Nat.mod_eq_of_lt (by lia)]
        have hrd : ∀ off len, 8 * o + off + len ≤ 8 * ws.length →
            RdOK (s2.regs.rax.toBitVec + BitVec.ofNat 64 off) len := by
          intro off len h
          have := hRA.sub (8 * o + off) len h
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← hax] at this
          exact this
        have hr16 : RdOK (s2.regs.rax.toBitVec + 16#64) 4 := hrd 16 4 (by lia)
        have i16 : (s2.regs.rax.toBitVec + 16#64 - Ab).toNat / 8 = o + 2 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have i16m : (s2.regs.rax.toBitVec + 16#64 - Ab).toNat % 8 = 0 := by
          simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        have hty32 : (ws.getD (o + 2) 0#64).toNat % 2 ^ 32 = ci.cv.type := by
          have h := hcr.2.2.2.1
          simp only [ConLecheX86.Prove.Store.fld, Nat.pow_zero, Nat.div_one] at h
          exact h
        xrun hk
        rw [i16]
        xcut (.dfq c c g1 ci.cv.type)
        · refine ⟨?fr, hn, ht, ?gj, ?gw, by lia, by lia, ?gd, hlvT, Option.isSome_iff_exists.2 ⟨_, hty⟩, hlvt, hlo1, A.grows_trans hgr hgr1,
            hfvm.trans hfv, ?gm, hst1⟩
          case gj => rw [h122]; exact (List.getElem?_eq_getElem hjl).trans (congrArg some hpj)
          case gw => rw [h132]; exact hpw.symm
          case gm => rw [h122]; exact hM
          case gd =>
            have h : (ws.getD (o + 2) 0#64).toNat / 2 ^ 0 % 2 ^ 32 = ci.cv.type := hcr.2.2.2.1
            rw [Nat.pow_zero, Nat.div_one] at h
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))]
            exact h
          case fr =>
            exact ⟨lit_rsp (by rw [hsp2, hsp]), lit_rbp (hbp2.trans hbp), lit_r14 h142, lit_r15 h152,
              lit_df hdf2, lit_kept hkt2, h14, h15, by rw [lit_rbx hbx2]; exact hbx, hk8, hf8, hq, hal, hneed,
              ⟨hacc, hdacc⟩, hsa⟩
        · simp only [ACellsR]
          refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hent1))) ?_
          rw [stk_at A x ra t s.regs.rsp.toBitVec hsp]
          simp only [QCells, qf]
          rw [hEnv]
          rw [area_call hroom8, hlo0] at hm
          xsep hm
        · rw [lit_r12 h122]; lia
  ·
    rename_i hge
    have hjn : s.regs.r12.toBitVec.toNat = (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f).length := by
      rw [ult_ofNat _ (by lia)] at hge; simp only [decide_eq_false_iff_not, Nat.not_lt] at hge
      exact Nat.le_antisymm hj hge
    xend
    obtain ⟨g', hent', hgr', hfv', hlo'⟩ := hclose0 x0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
      rfl, rfl, rfl, rfl⟩ hrep0
    have hm' := Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hent'))) hm
    refine amC_retR A (v := true) (σ' := stC A x c) (g' := g') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · exact hdf
    · exact ⟨rfl, hbp, rfl, rfl, h14', h15'⟩
    · exact hkept
    · show liftC A.C (NatPins.checkTypePinsHF2 A.C (fvxR A x) (ConLecheX86.Prove.F9.PinsC.C16.tpsOf x.a.q x.a.f)) x.σ = .ok (true, stC A x c)
      apply liftC_of_core
      rw [hM, hjn, List.drop_length]
      rfl
    · show (BitVec.setWidth 32 (1#64) ≠ 0#32) ↔ true = true
      decide
    · exact A.grows_trans hgr hgr'
    · exact ret_mem s.regs.rsp.toBitVec hsp (by lia) hm'

end ConLecheX86.F2.Prove.F9.PinsC.C16.DmTpCheck
