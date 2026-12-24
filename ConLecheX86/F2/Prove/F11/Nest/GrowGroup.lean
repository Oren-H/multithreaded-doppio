import ConLecheX86.F2.Prove.F11.Nest.GrowGroupLemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.InstPisWithModel
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.GrowGroup
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest

/-! ## Helpers at the cuts -/

theorem ex_lo (w : BitVec 64) : w.extractLsb' 0 32 = w.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

theorem ex_hi (w : BitVec 64) : w.extractLsb' 32 32 = (w >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

/-- The GRP's first entry from its two halves. -/
theorem grp_entry0 {A A4 : BitVec 64} (h : A + 4#64 = A4) (x y : BitVec 32) :
    ((A ↦₃₂ x) ∗ (A4 ↦₃₂ y)) ⊢ (A ↦₆₄* [join32 x y]) := by
  subst h
  rw [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, pts32_pair]
  exact SepProp.entails_refl _

theorem a56_4 (r : BitVec 64) : r - 56#64 + 4#64 = r - 52#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem a56_8 (r : BitVec 64) : r - 56#64 + 8#64 = r - 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem a56_16 (r : BitVec 64) : r - 56#64 + 16#64 = r - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem a56_20 (r : BitVec 64) : r - 56#64 + 20#64 = r - 36#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
theorem a8_4 (r : BitVec 64) : r + 8#64 + 4#64 = r + 12#64 := by rw [BitVec.add_assoc]; rfl

/-- Literal offsets added in two steps. -/
theorem addc (b : BitVec 64) (x y z : Nat) (h : x + y = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- **The frame at the return**, from the loop's `rsp` `b` up (`b + 104` is the return cell). -/
theorem frame13s {lo b : BitVec 64} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + 104 < 2 ^ 64) :
    memRegion lo ((b + 104#64).toNat - lo.toNat) =
      memRegion lo (b.toNat - lo.toNat) ∗ (memRegion b 8 ∗ (memRegion (b + 8#64) 8 ∗ (memRegion (b + 16#64) 8 ∗
      (memRegion (b + 24#64) 8 ∗ (memRegion (b + 32#64) 8 ∗ (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 4 ∗
      (memRegion (b + 52#64) 4 ∗ (memRegion (b + 56#64) 8 ∗ (memRegion (b + 64#64) 4 ∗ (memRegion (b + 68#64) 4 ∗
      (memRegion (b + 72#64) 8 ∗ (memRegion (b + 80#64) 8 ∗ (memRegion (b + 88#64) 8 ∗
      memRegion (b + 96#64) 8)))))))))))))) := by
  have e : (b + 104#64).toNat = b.toNat + 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 104) (by decide), Nat.mod_eq_of_lt h2]
  rw [e, show b.toNat + 104 - lo.toNat = (b.toNat - lo.toNat) + 104 by lia,
    memRegion_split lo _ 104 (by lia)]
  have hb : lo + BitVec.ofNat 64 (b.toNat - lo.toNat) = b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b.toNat - lo.toNat) (by lia),
      show lo.toNat + (b.toNat - lo.toNat) = b.toNat by lia, Nat.mod_eq_of_lt b.isLt]
  rw [hb]
  rw [region_peel b (b + 8#64) 8 96 104 rfl rfl (by decide),
    region_peel (b + 8#64) (b + 16#64) 8 88 96 rfl (addc b 8 8 16 rfl) (by decide),
    region_peel (b + 16#64) (b + 24#64) 8 80 88 rfl (addc b 16 8 24 rfl) (by decide),
    region_peel (b + 24#64) (b + 32#64) 8 72 80 rfl (addc b 24 8 32 rfl) (by decide),
    region_peel (b + 32#64) (b + 40#64) 8 64 72 rfl (addc b 32 8 40 rfl) (by decide),
    region_peel (b + 40#64) (b + 48#64) 8 56 64 rfl (addc b 40 8 48 rfl) (by decide),
    region_peel (b + 48#64) (b + 52#64) 4 52 56 rfl (addc b 48 4 52 rfl) (by decide),
    region_peel (b + 52#64) (b + 56#64) 4 48 52 rfl (addc b 52 4 56 rfl) (by decide),
    region_peel (b + 56#64) (b + 64#64) 8 40 48 rfl (addc b 56 8 64 rfl) (by decide),
    region_peel (b + 64#64) (b + 68#64) 4 36 40 rfl (addc b 64 4 68 rfl) (by decide),
    region_peel (b + 68#64) (b + 72#64) 4 32 36 rfl (addc b 68 4 72 rfl) (by decide),
    region_peel (b + 72#64) (b + 80#64) 8 24 32 rfl (addc b 72 8 80 rfl) (by decide),
    region_peel (b + 80#64) (b + 88#64) 8 16 24 rfl (addc b 80 8 88 rfl) (by decide),
    region_peel (b + 88#64) (b + 96#64) 8 8 16 rfl (addc b 88 8 96 rfl) (by decide)]

theorem sub112 (b : BitVec 64) : b + 104#64 - BitVec.ofNat 64 112 = b - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem ofNat_mul8 (i : Nat) : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

/-- **The GRP slot of entry `1 + i`** (two halves at the address the loop writes), the slots after it. -/
theorem slot_split (rt : BitVec 64) (i n : Nat) (hi : i < n) (hn : n < 2 ^ 32) :
    memRegion (rt + BitVec.ofNat 64 (16 + 8 * i)) (8 * (n - i)) =
      memRegion (rt + 16#64 + BitVec.ofNat 64 i * 8#64) 4 ∗
        (memRegion (rt + 16#64 + BitVec.ofNat 64 i * 8#64 + 4#64) 4 ∗
          memRegion (rt + BitVec.ofNat 64 (16 + 8 * (i + 1))) (8 * (n - (i + 1)))) := by
  have e0 : rt + BitVec.ofNat 64 (16 + 8 * i) = rt + 16#64 + BitVec.ofNat 64 i * 8#64 := by
    rw [BitVec.add_assoc, BitVec.ofNat_add, ofNat_mul8]
  have e1 : 8 * (n - i) = 4 + (4 + 8 * (n - (i + 1))) := by lia
  have e2 : rt + 16#64 + BitVec.ofNat 64 i * 8#64 + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 =
      rt + BitVec.ofNat 64 (16 + 8 * (i + 1)) := by
    rw [addc _ 4 4 8 rfl, ← e0, addc _ _ 8 _ rfl]
    congr 2
  rw [e0, e1, memRegion_split (rt + 16#64 + BitVec.ofNat 64 i * 8#64) 4 (4 + 8 * (n - (i + 1))) (by lia),
    memRegion_split (rt + 16#64 + BitVec.ofNat 64 i * 8#64 + BitVec.ofNat 64 4) 4 (8 * (n - (i + 1)))
      (by lia), e2]

/-- `junk_join` as an entailment. -/
theorem junk_join_ent (a b c : BitVec 64) (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat ≤ c.toNat) :
    (memRegion a (b.toNat - a.toNat) ∗ memRegion b (c.toNat - b.toNat)) ⊢ memRegion a (c.toNat - a.toNat) := by
  rw [junk_join h1 h2]; exact SepProp.entails_refl _

theorem slot_addr (rt : BitVec 64) (i : Nat) :
    rt + 8#64 + BitVec.ofNat 64 (8 * (i + 1)) = rt + 16#64 + BitVec.ofNat 64 i * 8#64 := by
  rw [ofNat_mul8, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  lia

/-- A memory that holds `X ∗ anyHeap` beside `Y` holds `X ∗ Y`. -/
theorem sat_drop_mid {X Y : SepProp} {m : Mem 64} (h : m ⊨ (X ∗ anyHeap) ∗ Y) : m ⊨ X ∗ Y := by
  rw [sepConj_assoc, sepConj_comm anyHeap Y, ← sepConj_assoc] at h
  exact sat_drop h

section KeyAt

variable [XHost]

/-- `keySt_entry` at addresses in any form. -/
theorem keySt_entry_at {A A4 A8 A16 A20 : BitVec 64} (h4 : A + 4#64 = A4) (h8 : A + 8#64 = A8)
    (h16 : A + 16#64 = A16) (h20 : A + 20#64 = A20) (l32 n32 p32 : BitVec 32) (d : BitVec 64) (key : NestKey)
    (hl : l32.toNat = key.lvls) (hn : n32.toNat = key.ds.length) (hrd : RdOK A 24) :
    (memRegion A 4 ∗ (A4 ↦₃₂ l32) ∗ (A8 ↦₆₄ d) ∗ (A16 ↦₃₂ n32) ∗ (A20 ↦₃₂ p32) ∗ HsRO d key.ds) ⊢
      KeySt A key := by
  subst h4 h8 h16 h20
  exact keySt_entry A l32 n32 p32 d key hl hn hrd

/-- `keyIn_mk` at addresses in any form. -/
theorem keyIn_mk_at {A A4 A8 A16 : BitVec 64} (h4 : A + 4#64 = A4) (h8 : A + 8#64 = A8) (h16 : A + 16#64 = A16)
    (c32 l32 : BitVec 32) (d w2 : BitVec 64) (k : NestKey)
    (hc : c32.toNat = k.cname) (hl : l32.toNat = k.lvls) (hn : (w2.setWidth 32).toNat = k.ds.length)
    (hrd : RdOK A 24) :
    ((A ↦₃₂ c32) ∗ (A4 ↦₃₂ l32) ∗ (A8 ↦₆₄ d) ∗ (A16 ↦₆₄ w2) ∗ HsRO d k.ds) ⊢
      KeyIn false A k (BitVec.setWidth 32 (w2 >>> 32)).toNat := by
  subst h4 h8 h16
  exact keyIn_mk A c32 l32 d w2 k hc hl hn hrd

/-- The stack KEY after a call (some name) is the loop head's view. -/
theorem keySt_of (A : BitVec 64) (key : NestKey) (c : Handle) (n : Nat) :
    KeyIn false A ⟨c, key.lvls, key.ds⟩ n ⊢ KeySt A key :=
  SepProp.entails_trans (sepExists_intro (P := fun n => KeyIn false A ⟨c, key.lvls, key.ds⟩ n) n)
    (sepExists_intro (P := fun c => ∃∗ n : Nat, KeyIn false A ⟨c, key.lvls, key.ds⟩ n) c)

/-- The GRP entries with entry `1 + i` (written in halves at `X`) added at the end. -/
theorem grp_snoc_at {rt X : BitVec 64} {ws : List (BitVec 64)} (hX : rt + 8#64 + BitVec.ofNat 64 (8 * ws.length) = X)
    (x y : BitVec 32) :
    ((X ↦₃₂ x) ∗ ((X + 4#64) ↦₃₂ y) ∗ ((rt + 8#64) ↦₆₄* ws)) ⊢ ((rt + 8#64) ↦₆₄* (ws ++ [join32 x y])) := by
  rw [words64_snoc, hX, ← pts32_pair]
  xent

/-- The mates list closed again after the read of mate `i`. -/
theorem hsRO_close (M : BitVec 64) (vs : List (BitVec 32)) (hs : List Handle) (i : Nat) (hi : i < vs.length)
    (hvs : vs.map BitVec.toNat = hs ∧ RdOK M (4 * vs.length)) :
    ((M ↦₃₂ᵣ* vs.take i) ∗ ((M + BitVec.ofNat 64 i * 4#64) ↦₃₂ᵣ vs.getD i 0#32) ∗
      ((M + BitVec.ofNat 64 i * 4#64 + 4#64) ↦₃₂ᵣ* vs.drop (i + 1))) ⊢ HsRO M hs := by
  unfold HsRO
  refine SepProp.entails_trans ?_ (sepExists_intro vs)
  refine SepProp.entails_trans ?_ (pure_intro hvs)
  rw [← ConLecheX86.Prove.F9.words32RO_split M vs i hi]
  exact SepProp.entails_refl _

/-- `keySt_free` at addresses in any form. -/
theorem keySt_free_at {A A4 A8 A16 A20 : BitVec 64} (h4 : A + 4#64 = A4) (h8 : A + 8#64 = A8)
    (h16 : A + 16#64 = A16) (h20 : A + 20#64 = A20) (key : NestKey) :
    KeySt A key ⊢ (memRegion A 4 ∗ memRegion A4 4 ∗ memRegion A8 8 ∗ memRegion A16 4 ∗ memRegion A20 4) ∗
      anyHeap := by
  subst h4 h8 h16 h20
  exact keySt_free A key

/-- **The GRP at the return**: the count word, the entries, the room after it (`GrpOut`'s form). -/
theorem grpOut_done {rt rt' gT : BitVec 64} {ws : List (BitVec 64)} {grp : List (Handle × Handle)} {n : Nat}
    (hws : GrpOK ws grp) (hlen : grp.length = n + 1) (hgT : gT = rt + BitVec.ofNat 64 (8 * (n + 2)))
    (hgt : gT.toNat = rt.toNat + 8 * (n + 2)) (hle : gT.toNat ≤ rt'.toNat) :
    ((rt ↦₆₄ (BitVec.ofNat 64 n + 1#64)) ∗ ((rt + 8#64) ↦₆₄* ws) ∗
      memRegion (rt + BitVec.ofNat 64 (16 + 8 * n)) (8 * (n - n)) ∗ memRegion gT (rt'.toNat - gT.toNat)) ⊢
      GrpOut rt rt' rt grp := by
  unfold GrpOut
  refine SepProp.entails_trans ?_ (sepExists_intro ws)
  refine SepProp.entails_trans ?_ (pure_intro ⟨hws.1, hws.2, Nat.le_refl _, by rw [hlen]; lia⟩)
  have e1 : rt + BitVec.ofNat 64 (8 * (grp.length + 1)) = gT := by
    rw [hgT, hlen, show n + 1 + 1 = n + 2 from rfl]
  have e2 : rt'.toNat - (rt.toNat + 8 * (grp.length + 1)) = rt'.toNat - gT.toNat := by
    rw [hgt, hlen, show n + 1 + 1 = n + 2 from rfl]
  have e3 : BitVec.ofNat 64 grp.length = BitVec.ofNat 64 n + 1#64 := by rw [hlen, BitVec.ofNat_add]
  rw [e1, e2, e3, pointsToWords64_cons]
  simp only [Nat.sub_self, Nat.mul_zero, memRegion_zero, sepConj_emp, emp_sepConj]
  xent

end KeyAt

/-! ## The cuts -/

open ConLecheX86.Prove.F11.Nest.Code.IbNestGroup (code_ib_nest_grow_group)

variable [XHost] (T : TierI)

structure G where
  i : Nat
  σ : RState
  x : KImg T.V
  φ : Nat
  rt : BitVec 64
  grp : List (Handle × Handle)
  ws : List (BitVec 64)

inductive Cut (T : TierI) | entry | loop (g : G T)

/-- The room's top after the GRP record (`G = rt`, `8 (nm + 2)` bytes). -/
abbrev gTop (a : IArgs T GG) : BitVec 64 := a.rt + BitVec.ofNat 64 (8 * (a.a.mates.length + 2))

/-- The facts of the loop head (registers and ghost) after `g.i` mates. -/
def LoopRegs (mode : ConLeche.CheckMode) (nd : Nat) (a : IArgs T GG) (t s : MachineData) (g : G T) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 104#64 ∧
    s.regs.r12.toBitVec.toNat = g.i ∧ g.i ≤ a.a.mates.length ∧ s.regs.r13.toBitVec = a.rt + 16#64 ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
    t.regs.r14.toBitVec = a.S ∧ t.regs.r15.toBitVec = a.B ∧
    (∃ s0 : MachineData, s0.regs.rsp = t.regs.rsp ∧ (growGroupC T mode nd).args a s0 ∧
      (growGroupC T mode nd).acc a s0) ∧
    t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
    Done T mode a.fe a.a.ctx a.a.hi a.a.key.lvls a.a.key.ds a.a.mates a.σ [(a.a.key.cname, a.a.cty0)] g.i g.σ g.grp ∧
    KRep T.V a.fe g.x g.σ ∧ IGeom T a.x g.x ∧ KAcc T.V a.S a.B g.x ∧ a.σ.store.Ext g.σ.store ∧ g.φ ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store g.σ.store a.x.img g.x.img ∧
    (gTop T a).toNat = a.rt.toNat + 8 * (a.a.mates.length + 2) ∧ (gTop T a).toNat ≤ g.rt.toNat ∧
    IbRoomOK a.rb g.rt a.rl ∧ GrpOK g.ws g.grp ∧ g.grp.length = g.i + 1 ∧
    ∀ q ∈ g.grp, LiveE g.σ.store q.2

def loopMem (a : IArgs T GG) (R : SepProp) (ra : Int64) (t s : MachineData) (g : G T) : SepProp :=
  ((s.regs.rsp.toBitVec + 104#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 96#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 88#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 80#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ t.regs.r13.toBitVec) ∗ KeySt (s.regs.rsp.toBitVec + 48#64) a.a.key ∗
    ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ a.rt) ∗
    ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ BitVec.ofNat 64 a.a.mates.length) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ a.a.M) ∗ ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ a.a.K) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ BitVec.ofNat 64 a.a.hi) ∗ (s.regs.rsp.toBitVec ↦₆₄ a.a.C) ∗
    KCells T.V a.S a.B g.x ∗ KnotWords a.S a.lim g.φ false ∗ IbRoom a.S a.rb g.rt a.rl ∗
    NctxFix a.a.C a.a.ctx a.a.holes ∗ KeyRO a.a.K a.a.key ∗ HsRO a.a.M a.a.mates ∗
    memRegion a.rt 8 ∗ ((a.rt + 8#64) ↦₆₄* g.ws) ∗
    memRegion (a.rt + BitVec.ofNat 64 (16 + 8 * g.i)) (8 * (a.a.mates.length - g.i)) ∗
    memRegion (gTop T a) (g.rt.toNat - (gTop T a).toNat) ∗
    memRegion a.lo (s.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R

omit [XHost] in
theorem lsLen_ext {st st' : Store} (hx : st.Ext st') {h : Handle} (hs : (st.lsLen? h).isSome) :
    (st'.lsLen? h).isSome := by
  unfold Store.lsLen? at hs ⊢
  cases hv : st.viewLs? h with
  | none => rw [hv] at hs; simp at hs
  | some v => rw [hx.viewLs? hv]; rfl

end ConLecheX86.F2.Prove.F11.Nest.GrowGroup

namespace ConLecheX86.F2.Prove.F11.Nest.Proof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Proof

open_if_ns ConLecheX86.F2.Prove.F11.Nest

end ConLecheX86.F2.Prove.F11.Nest.Proof
