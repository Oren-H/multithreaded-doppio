import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.Code
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86Text.F2
import X86WP.Loop.Tactic
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.M3b.Runs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11 (IArgs ISig ibC ibWC IGeom IbRoom IbRoomOK IbRoomAcc IAt TierI)

namespace ConLecheX86.F2.Prove.F11.Iota.BlockReads
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota ConLecheX86.Prove.F11.Iota.BlockReads

variable (T : TierI)

/-! ## Helpers -/

theorem igeom_refl (x : KImg T.V) : IGeom T x x :=
  ⟨ConLecheX86.F2.Prove.F7.Geom.refl _, T.V.tGeom_refl _, rfl, T.V.keptGeom_refl _, T.V.envG_refl _⟩

theorem igeom_trans {a b c : KImg T.V} (h1 : IGeom T a b) (h2 : IGeom T b c) : IGeom T a c :=
  ⟨h1.1.trans h2.1, T.V.tGeom_trans h1.2.1 h2.2.1, h2.2.2.1.trans h1.2.2.1, T.V.keptGeom_trans h1.2.2.2.1 h2.2.2.2.1, T.V.envG_trans h1.2.2.2.2 h2.2.2.2.2⟩

theorem room_acc_mono [XHost] {S rt rt' rl : BitVec 64} (h : IbRoomAcc S rt rl) (h1 : rt.toNat ≤ rt'.toNat)
    (h2 : rt'.toNat ≤ rl.toNat) : IbRoomAcc S rt' rl := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.within ?_⟩
  have := rt.isLt; have := rt'.isLt
  rw [BitVec.toNat_sub]; omega

/-- Two adjacent spans of bytes are one. -/
theorem junk_join {a b c : BitVec 64} (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) = memRegion a (c.toNat - a.toNat) := by
  have := c.isLt
  have e : c.toNat - a.toNat = (b.toNat - a.toNat) + (c.toNat - b.toNat) := by omega
  rw [e, memRegion_split _ _ _ (by omega)]
  congr 2
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := b.isLt; omega

/-- Words are bytes. -/
theorem words_region : ∀ (a : BitVec 64) (ws : List (BitVec 64)), 8 * ws.length ≤ 2 ^ 64 →
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length)
  | a, [], _ => by rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]; exact Entails.refl _
  | a, w :: ws, h => by
    rw [pointsToWords64_cons, List.length_cons, show 8 * (ws.length + 1) = 8 + 8 * ws.length by omega,
      memRegion_split a 8 _ (by simp only [List.length_cons] at h; omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (words_region _ ws (by simp only [List.length_cons] at h; omega))

/-! ## The model -/

section Model

variable [I : IndCtx RState]

theorem recsRead_nil (fe : EnvV) (σ : RState) :
    (recsReadF2 fe [] : AM RState Bool) σ = .ok (true, σ) := rfl

theorem recsRead_nonrec {fe : EnvV} {ci : CInfoH} (rest : List CInfoH) (σ : RState) (h : ¬ isRec ci) :
    (recsReadF2 fe (ci :: rest) : AM RState Bool) σ = (recsReadF2 fe rest : AM RState Bool) σ := by
  cases ci with
  | recInfo => exact absurd trivial h
  | _ => rm_simp [recsReadF2, recReadsF2]

theorem recsRead_rec {fe : EnvV} {cv : CValH} {mI rP : Nat} {k : Bool} {rules : List RecRuleH}
    (rest : List CInfoH) {σ σ1 : RState} {rr : Option IotaRec}
    (h : (iotaRecOfF2 cv mI rP : AM RState (Option IotaRec)) σ = .ok (rr, σ1)) :
    (recsReadF2 fe (.recInfo cv mI rP k rules :: rest) : AM RState Bool) σ =
      ((do if ← rulesReadF2 fe cv rr mI rP (rules.drop 0) 0 then recsReadF2 fe rest else pure false) :
        AM RState Bool) σ1 := by
  simp only [recsReadF2, recReadsF2, List.drop_zero]
  rm_simp [h]

theorem rules_done {fe : EnvV} {cv : CValH} {rr : Option IotaRec} {mI rP : Nat} {rules : List RecRuleH} {i : Nat}
    (hi : rules.length ≤ i) (K : AM RState Bool) (σ : RState) :
    ((do if ← rulesReadF2 fe cv rr mI rP (rules.drop i) i then K else pure false) : AM RState Bool) σ = K σ := by
  rw [List.drop_eq_nil_of_le hi]
  simp only [rulesReadF2]
  rm_simp [rulesReadF2]

theorem rules_step {fe : EnvV} {cv : CValH} {rr : Option IotaRec} {mI rP : Nat} {rules : List RecRuleH} {i : Nat}
    (hi : i < rules.length) (K : AM RState Bool) {σ σ' : RState} {v : Bool}
    (h : (ruleReadsF2 fe cv rr mI rP i rules[i] : AM RState Bool) σ = .ok (v, σ')) :
    ((do if ← rulesReadF2 fe cv rr mI rP (rules.drop i) i then K else pure false) : AM RState Bool) σ =
      if v then ((do if ← rulesReadF2 fe cv rr mI rP (rules.drop (i + 1)) (i + 1) then K else pure false) :
        AM RState Bool) σ' else .ok (false, σ') := by
  rw [List.drop_eq_getElem_cons hi]
  simp only [rulesReadF2]
  cases v <;> rm_simp [h]

end Model

/-! ## The cut table -/

/-- The ghost of the entry loop's head after `jj` entries: the model state, its image, the fuel word. -/
structure G where
  jj : Nat
  σ : RState
  x : KImg T.V
  φ : Nat

/-- The ghost of the rules loop's head of entry `jj` (a recursor `recInfo cv mI rP k rules`) after `i` rules: the
model state, its image, the fuel word, the room's top `rt1` after `ib_iota_rec_of`, its answer `rr`. -/
structure H where
  jj : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt1 : BitVec 64
  Rv : BitVec 64
  rr : Option IotaRec
  ws : List (BitVec 64)
  i : Nat
  cv : CValH
  mI : Nat
  rP : Nat
  k : Bool
  rules : List RecRuleH

inductive Cut | entry | loop (g : G T) | rules (h : H T)

section Cuts

variable [XHost]

/-- What both loop heads hold: the frame (`rsp` = the entry's `rsp - 56`), the kept registers, the static facts of
the call, the read data, `rbx` = the entry index, `rbp` = its end, the model state and its image. -/
def Base (CV : CrecV T) (nd : Nat) (D : OD) (a : IArgs T BR) (t s : MachineData) (jj : Nat) (σc : RState)
    (xc : KImg T.V) (φc : Nat) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
  (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (blockReadsC T CV nd).args a s0 ∧
    (blockReadsC T CV nd).acc a s0) ∧
  t.regs.rsp.toBitVec.toNat % 16 = 8 ∧ ODOK T CV a.S a.B a.x.env a.a.j0 a.a.cs D ∧
  s.regs.rbx.toBitVec.toNat = a.a.j0 + jj ∧ s.regs.rbp.toBitVec.toNat = a.a.j0 + a.a.cs.length ∧
  KRep T.V a.fe xc σc ∧ IGeom T a.x xc ∧ xc.env = a.x.env ∧ KAcc T.V a.S a.B xc ∧ a.σ.store.Ext σc.store ∧
  φc ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σc.store a.x.img xc.img

def LoopMem (a : IArgs T BR) (R : SepProp) (ra : Int64) (t s : MachineData) (xc : KImg T.V) (φc : Nat)
    (slot : SepProp) (rt : BitVec 64) (ws : List (BitVec 64)) : SepProp :=
  ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 8 ∗ slot ∗
    (s.regs.rsp.toBitVec ↦₆₄ a.rt) ∗
    (KCells T.V a.S a.B xc ∗ KnotWords a.S a.lim φc false ∗ IbRoom a.S a.rb rt a.rl ∗ (a.rt ↦₆₄* ws) ∗
      memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R)

def cuts2 (CV : CrecV T) (nd : Nat) (D : OD) (a : IArgs T BR) (R : SepProp) (ra : Int64) (t : MachineData) :
    Cuts (Cut T) where
  lab | .entry => "ib_block_reads" | .loop _ => "ib_block_reads__loop" | .rules _ => "ib_block_reads__rules"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (blockReadsC T CV nd).args a s ∧ (blockReadsC T CV nd).acc a s ∧
        ODOK T CV a.S a.B a.x.env a.a.j0 a.a.cs D
    | .loop g => fun s => Base T CV nd D a t s g.jj g.σ g.x g.φ ∧ g.jj ≤ a.a.cs.length ∧
        (@recsReadF2 RState T.I a.fe a.a.cs) a.σ = (@recsReadF2 RState T.I a.fe (a.a.cs.drop g.jj)) g.σ
    | .rules h => fun s => Base T CV nd D a t s h.jj h.σ h.x h.φ ∧ h.jj < a.a.cs.length ∧
        a.a.cs[h.jj]? = some (.recInfo h.cv h.mI h.rP h.k h.rules) ∧
        s.regs.r12.toBitVec = D.rb + BitVec.ofNat 64 (8 * D.off (a.a.j0 + h.jj)) ∧
        s.regs.r13.toBitVec.toNat = h.i ∧ h.i ≤ h.rules.length ∧
        IbRoomOK a.rb h.rt1 a.rl ∧ h.rt1.toNat = a.rt.toNat + 8 * h.ws.length ∧
        (match h.rr with
          | none => h.Rv = 0#64 ∧ h.ws = []
          | some r => h.Rv ≠ 0#64 ∧ IotaRecIn a.rt h.ws h.Rv.toNat r) ∧
        (∀ r0, h.rr = some r0 → (∀ q ∈ r0.minors, q < r0.pre.length ∧ q ≤ h.rP) ∧
          ∀ d ∈ r0.pre, LiveE h.σ.store d) ∧
        (∀ r0, h.rr = some r0 → r0.us < 2 ^ 32) ∧
        (@recsReadF2 RState T.I a.fe a.a.cs) a.σ =
          ((do if ← @rulesReadF2 RState T.I a.fe h.cv h.rr h.mI h.rP (h.rules.drop h.i) h.i then
              @recsReadF2 RState T.I a.fe (a.a.cs.drop (h.jj + 1)) else pure false) : AM RState Bool) h.σ
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((blockReadsC T CV nd).pre a t.noMem ∗ R))
    | .loop g => fun s => SepProp.Satisfies
        (LoopMem T a R ra t s g.x g.φ (memRegion (s.regs.rsp.toBitVec + 8#64) 8) a.rt [])
    | .rules h => fun s => SepProp.Satisfies
        (LoopMem T a R ra t s h.x h.φ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ h.Rv) h.rt1 h.ws)
  meas
    | .entry => fun _ => 2 ^ 130
    | .loop _ => fun s => (s.regs.rbp.toBitVec.toNat - s.regs.rbx.toBitVec.toNat) * 2 ^ 34 + 2 ^ 33
    | .rules h => fun s => (s.regs.rbp.toBitVec.toNat - s.regs.rbx.toBitVec.toNat) * 2 ^ 34 +
        (h.rules.length - s.regs.r13.toBitVec.toNat)

end Cuts

end ConLecheX86.F2.Prove.F11.Iota.BlockReads
