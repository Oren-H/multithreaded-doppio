import ConLecheX86.F2.Prove.F11.Nest.ContCuts
import ConLecheX86.F2.Prove.F11.Nest.ContRKeyTail
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Heap.Store
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.Prove.F11.Nest.GrowGroupLemmas
import X86WP.Heap.Narrow
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F11.Nest.GrowGroup (region_peel roomOK_alloc callEntry_r14' callEntry_rdi' wpS_sat_mono)
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.Cont
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Cont

open ConLecheX86.F2.Prove.F11.Nest.PosFileCode
open_if_ns ConLecheX86.F2.Prove.F11.Nest

/-! ## The pieces -/

section Pieces

theorem wpS_sat_pure' [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P P' : SepProp} (he : P ⊢ ⌜φ⌝ ∗ P')
    (h : φ → wpS p Q E s (SepProp.Satisfies P')) : wpS p Q E s (SepProp.Satisfies P) := by
  intro m hm
  obtain ⟨hh, hp, hk⟩ := SepProp.Satisfies.mono he hm
  rw [SepProp.pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

theorem round8_le' {a m : Nat} (h : a ≤ m) (hm : m % 8 = 0) : round8 a ≤ m := by unfold round8; lia

theorem round8_mod' (a : Nat) : round8 a % 8 = 0 := by unfold round8; lia

/-- `extractLsb'` is the shift-and-cut the stepper writes. -/
theorem ex_as_shift (v : BitVec 64) (s : Nat) : v.extractLsb' s 32 = (v >>> s).setWidth 32 := rfl

/-- **The KEY's three head words as the five cells this block writes them with**: two `movl` halves of the
first word, the `ds` pointer, two `movl` halves of the third. -/
theorem keyHead_split (K w0 w2 : BitVec 64) :
    (K ↦₆₄* [w0, K + 24#64, w2]) =
      ((K ↦₃₂ (w0 >>> 0).setWidth 32) ∗ ((K + 4#64) ↦₃₂ (w0 >>> 32).setWidth 32) ∗
        ((K + 8#64) ↦₆₄ (K + 24#64)) ∗ ((K + 16#64) ↦₃₂ (w2 >>> 0).setWidth 32) ∗
          ((K + 20#64) ↦₃₂ (w2 >>> 32).setWidth 32)) := by
  rw [pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp,
    pointsTo64_halves K w0, pointsTo64_halves (K + 8#64 + 8#64) w2]
  have e1 : K + 8#64 + 8#64 = K + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : K + 16#64 + 4#64 = K + 20#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2]
  simp only [sepConj_assoc, ex_as_shift]

/-- Both halves of `pack n n` are `n` (the KEY's third word: `|ds|` and the parameter count). -/
theorem pack_same_lo {n : Nat} (hn : n < 2 ^ 32) :
    ((pack n n) >>> 0).setWidth 32 = (BitVec.ofNat 64 n).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  unfold pack
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  lia

theorem pack_same_hi {n : Nat} (hn : n < 2 ^ 32) :
    ((pack n n) >>> 32).setWidth 32 = (BitVec.ofNat 64 n).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  unfold pack
  have hlt : n + n * 2 ^ 32 < 2 ^ 64 := by lia
  have hdiv : (n + n * 2 ^ 32) / 2 ^ 32 = n := by lia
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n < 2 ^ 64 by lia),
    Nat.shiftRight_eq_div_pow, hdiv]

/-- A write permission at a known offset inside a granted span. -/
theorem wr_at [XHost] {a : BitVec 64} {N : Nat} (h : WrOK a N) (off len : Nat) (hle : off + len ≤ N)
    {b : BitVec 64} (hb : b - a = BitVec.ofNat 64 off) (hoff : off < 2 ^ 64) : WrOK b len := by
  refine h.within ?_
  rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
  lia

/-- A read permission at a known offset inside a granted span. -/
theorem rd_at [XHost] {a : BitVec 64} {N : Nat} (h : RdOK a N) (off len : Nat) (hle : off + len ≤ N)
    {b : BitVec 64} (hb : b - a = BitVec.ofNat 64 off) (hoff : off < 2 ^ 64) : RdOK b len := by
  refine h.within ?_
  rw [hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
  lia

theorem end_anyR' {m : DataMem} {P F X : SepProp} (hm : m ⊨ P) (he : P ⊢ F ∗ X) : m ⊨ anyHeap ∗ F :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- The byte address of unit `j` of the arena's u32 list, written as the machine writes it (base register plus
index times 4 plus a displacement). -/
theorem arena_at4 (B : BitVec 64) (h k j : Nat) (hh : h < 2 ^ 32) (hk : k < 2 ^ 32)
    (hj : 4 * j = 4 * h + k) :
    B + BitVec.ofNat 64 h * 4#64 + BitVec.ofNat 64 k = B + BitVec.ofNat 64 (4 * j) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  lia

theorem unit_lo_pack {us : List (BitVec 32)} {j n u : Nat} (h : us.getD j 0 = BitVec.ofNat 32 n)
    (hn : n < 2 ^ 32) (hu : u < 2 ^ 32) :
    us.getD j 0#32 = (pack n u >>> (8 * 0)).setWidth Width.W32.bits := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, h, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack_toNat hn hu]
  simp only [Nat.reduceMul, Nat.pow_zero, Nat.div_one]
  lia

/-- A unit that holds `u` is the high half of `pack n u`. -/
theorem unit_hi_pack {us : List (BitVec 32)} {j n u : Nat} (h : us.getD j 0 = BitVec.ofNat 32 u)
    (hn : n < 2 ^ 32) (hu : u < 2 ^ 32) :
    us.getD j 0#32 = (pack n u >>> (8 * 4)).setWidth Width.W32.bits := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0#32 : BitVec 32) = 0 from rfl, h, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack_toNat hn hu]
  simp only [Nat.reduceMul]
  lia

end Pieces

variable (T : TierI) [XHost]

def KeyMem (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (F P K : BitVec 64) (head : SepProp) : SepProp :=
  memRegion x.lo (F.toNat - x.lo.toNat) ∗
    IbRoom x.S x.rb (K + BitVec.ofNat 64 (round8 (24 + 4 * g.nPc))) x.rl ∗
      memRegion x.rt (K.toNat - x.rt.toNat) ∗
      head ∗
        (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
          KCells T.V x.S x.B g.xi ∗
            KnotWords x.S x.lim g.φi false ∗
              NctxFix x.a.C x.a.ctx x.a.nh ∗
                ProgRO x.a.P x.a.prog ∗
                  (x.a.D ↦₆₄* [g.A, BitVec.ofNat 64 x.a.args.length]) ∗
                    X86WP.Heap.pointsToWords32 g.A (x.a.args.map (BitVec.ofNat 32)) ∗
                      NsCells x.a.C x.a.ns ∗
                        (F ↦₆₄ BitVec.ofNat 64 x.a.fuel) ∗
                          ((P + 8#64) ↦₆₄ x.a.P) ∗
                            ((P + 16#64) ↦₆₄ BitVec.ofNat 64 x.a.kb) ∗
                              ((P + 24#64) ↦₆₄ BitVec.ofNat 64 x.a.hd) ∗
                                ((P + 32#64) ↦₆₄ g.A) ∗
                                  ((P + 40#64) ↦₆₄ BitVec.ofNat 64 x.a.args.length) ∗
                                    ((P + 48#64) ↦₆₄ BitVec.ofNat 64 g.nPc) ∗
                                      ((P + 56#64) ↦₆₄ BitVec.ofNat 64 (hpOf T x)) ∗
                                        memRegion (t.regs.rsp.toBitVec - 40#64) 8 ∗ Saved t ∗ R

/-- The KEY's head before any of it is written: six free pieces, as the five stores and the free tail want them. -/
def KeyFree (x : IArgs T NCA) (g : Mid T) (K : BitVec 64) : SepProp :=
  memRegion K 4 ∗ memRegion (K + 4#64) 4 ∗ memRegion (K + 8#64) 8 ∗ memRegion (K + 16#64) 4 ∗
    memRegion (K + 20#64) 4 ∗ memRegion (K + 24#64) (round8 (24 + 4 * g.nPc) - 24)

/-- The same head after the first `movl` (the node's name is in place; the other four cells are still free). -/
def KeyFree1 (x : IArgs T NCA) (g : Mid T) (K : BitVec 64) (v : BitVec 32) : SepProp :=
  (K ↦₃₂ v) ∗ memRegion (K + 4#64) 4 ∗ memRegion (K + 8#64) 8 ∗ memRegion (K + 16#64) 4 ∗
    memRegion (K + 20#64) 4 ∗ memRegion (K + 24#64) (round8 (24 + 4 * g.nPc) - 24)

/-- **A load from the arena against the named memory.**  Both arena reads of this block, before and after the
first store, are this one fact with another `head`; stating it once here keeps the frame computation (one
`xent` over the whole of `KeyMem`) out of `r_key`'s term, which the kernel typechecks on the process stack. -/
theorem keymem_rd (nd : Nat) (x : IArgs T NCA) (t : MachineData) (ra : Int64) (R : SepProp) (g : Mid T)
    (F P K : BitVec 64) (head : SepProp) (j : Nat)
    (hj : j < g.xi.img.us.length) {addr : BitVec 64}
    (haddr : addr = x.B + BitVec.ofNat 64 (4 * j)) :
    X86WP.MemRd (SepProp.Satisfies (KeyMem T nd x t ra R g F P K head)) addr .W32
      (g.xi.img.us.getD j 0#32) := by
  have h : KeyMem T nd x t ra R g F P K head ⊢ (X86WP.Heap.pointsToWords32 x.B g.xi.img.us) ∗ ?F := by
    simp only [KeyMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
    xent
  subst haddr
  rw [X86WP.Heap.WordList.words32_cell x.B g.xi.img.us j hj, SepProp.sepConj_assoc] at h
  exact MemRd.of_pts32 h

/-! ## The region -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 400000 in
/-- `ib_nest_cont__key`: `ib_alloc` of `24 + 4 nPc` bytes and the KEY's three head words. -/
theorem r_key {k : Nat} (hk : XInfixAt contCode k) (nd nda : Nat) (hnd : 112 + nda ≤ nd)
    (ha : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (x : IArgs T NCA) (R : SepProp) (ra : Int64) (t : MachineData) (g : Mid T) :
    (cuts2 T nd x R ra t).Region ((ncC T nd).Outcome 0 x R ra t) (.key g) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, hbx, h14, h15, hdf, hkept⟩, hok, hall, hfix⟩ := hpre
  have hnPc32 : g.nPc < 2 ^ 32 := hok.nPc32
  have hsize : 24 + 4 * g.nPc < 2 ^ 64 := by lia
  have hr8 : round8 (24 + 4 * g.nPc) < 2 ^ 64 := by unfold round8; lia
  have hr8ge : 24 + 4 * g.nPc ≤ round8 (24 + 4 * g.nPc) := by unfold round8; lia
  have hr8m : round8 (24 + 4 * g.nPc) % 8 = 0 := by unfold round8; lia
  have hrl := t.regs.rsp.toBitVec.isLt
  have hstkn : x.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hfix.need
  have h104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  obtain ⟨hsr, hsw⟩ := hfix.area.guard (slack := 112) (by lia)
  have hFr : RdOK s.regs.rbp.toBitVec 112 := by
    rw [hbp]; exact hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have hb := hfix.area.below (n := 112) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  have hal' : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
    rw [hsp, h104]; have := hfix.al; lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 104 := by rw [hsp, h104]
  have hlo' : s.regs.rsp.toBitVec -
      BitVec.ofNat 64 (s.regs.rsp.toBitVec.toNat - x.lo.toNat) = x.lo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hspn]
    have := x.lo.isLt
    lia
  have h14' : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hfix.S
  have h15' : s.regs.r15.toBitVec = x.B := by rw [h15]; exact hfix.B
  have hregs : (ncSig nd).regs x.σ x.a t := hfix.regs
  have hview : g.σi.store.viewE? x.a.hd = some (.const x.a.n x.a.us) :=
    hok.ext.viewE? hregs.2.2.2.2.2.2.1
  have hlive : LiveE g.σi.store x.a.hd := by
    show (g.σi.store.viewE? x.a.hd).isSome = true
    rw [hview]; rfl
  obtain ⟨-, hfields, -, hhdU, -⟩ := ConLecheX86.Prove.Store.live_facts2 hok.rep.1 hview
  have hhdU' : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd x.a.hd 8) g.xi.img.us.length := hhdU
  obtain ⟨hu2, hu3⟩ := ConLecheX86.Prove.Store.u64At_pack hfields hok.n32 hok.us32
  have hspan : @LE.le Nat _ (x.a.hd + 3) g.xi.img.us.length :=
    ConLecheX86.F2.Prove.F7.viewE_span hok.rep.1 hview
  have hhd32 : @LT.lt Nat _ x.a.hd (2 ^ 32) := ConLecheX86.F2.Prove.F7.LiveE.lt32 hok.rep.1.wf2 hlive
  have hhdlt : @LT.lt Nat _ (x.a.hd + 2) g.xi.img.us.length := by have := hhdU'; lia
  have hhdlt3 : @LT.lt Nat _ (x.a.hd + 2 + 1) g.xi.img.us.length := by have := hhdU'; lia
  have hlo32 := unit_lo_pack hu2 hok.n32 hok.us32
  have hhi32 := unit_hi_pack hu3 hok.n32 hok.us32
  obtain ⟨P, hP⟩ : ∃ P, pack x.a.n x.a.us = P := ⟨_, rfl⟩
  rw [hP] at hlo32 hhi32
  have hBw : RdOK x.B (4 * g.xi.img.us.length) := hok.acc.1.2.1
  have adlo : s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 8#64
      = x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2)) := by
    rw [h15']
    exact arena_at4 x.B x.a.hd 8 (x.a.hd + 2) hhd32 (by lia) (by lia)
  have adhi : s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 12#64
      = x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2 + 1)) := by
    rw [h15']
    exact arena_at4 x.B x.a.hd 12 (x.a.hd + 2 + 1) hhd32 (by lia) (by lia)
  have adlo2 : s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 8#64)
      = x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2)) := by
    rw [← BitVec.add_assoc]; exact adlo
  have adhi2 : s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 12#64)
      = x.B + BitVec.ofNat 64 (4 * (x.a.hd + 2 + 1)) := by
    rw [← BitVec.add_assoc]; exact adhi
  have hsub : ∀ (c : BitVec 64) (j : Nat), @LT.lt Nat _ (4 * j) (2 ^ 64) →
      c = x.B + BitVec.ofNat 64 (4 * j) → c - x.B = BitVec.ofNat 64 (4 * j) := by
    intro c j hsum hc
    rw [hc]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.B.isLt
    lia
  have hArlo : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 8#64) 4 :=
    rd_at hBw (4 * (x.a.hd + 2)) 4 (by have := hhdU'; lia)
      (hsub _ _ (by have := hhd32; lia) adlo) (by have := hhd32; lia)
  have hArhi : RdOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.a.hd * 4#64 + 12#64) 4 :=
    rd_at hBw (4 * (x.a.hd + 2 + 1)) 4 (by have := hhdU'; lia)
      (hsub _ _ (by have := hhd32; lia) adhi) (by have := hhd32; lia)
  have hArlo2 : RdOK (s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 8#64)) 4 :=
    rd_at hBw (4 * (x.a.hd + 2)) 4 (by have := hhdU'; lia)
      (hsub _ _ (by have := hhd32; lia) adlo2) (by have := hhd32; lia)
  have hArhi2 : RdOK (s.regs.r15.toBitVec + (BitVec.ofNat 64 x.a.hd * 4#64 + 12#64)) 4 :=
    rd_at hBw (4 * (x.a.hd + 2 + 1)) 4 (by have := hhdU'; lia)
      (hsub _ _ (by have := hhd32; lia) adhi2) (by have := hhd32; lia)
  have hrtle : x.rt.toNat ≤ g.rti.toNat := hok.rtle
  have hrtiL : g.rti.toNat ≤ x.rl.toNat := hok.room.le2
  have hraccT : IbRoomAcc x.S g.rti x.rl :=
    ConLecheX86.Prove.F11.Nest.GrowGroup.IbRoomAcc.mono' hfix.racc hrtle hrtiL
  have e8c : s.regs.rsp.toBitVec + 8#64 = s.regs.rbp.toBitVec + 8#64 := by rw [hsp, hbp]
  have e16c : s.regs.rsp.toBitVec + 16#64 = s.regs.rbp.toBitVec + 16#64 := by rw [hsp, hbp]
  have e24c : s.regs.rsp.toBitVec + 24#64 = s.regs.rbp.toBitVec + 24#64 := by rw [hsp, hbp]
  have e32c : s.regs.rsp.toBitVec + 32#64 = s.regs.rbp.toBitVec + 32#64 := by rw [hsp, hbp]
  have e40c : s.regs.rsp.toBitVec + 40#64 = s.regs.rbp.toBitVec + 40#64 := by rw [hsp, hbp]
  have e48c : s.regs.rsp.toBitVec + 48#64 = s.regs.rbp.toBitVec + 48#64 := by rw [hsp, hbp]
  have e56c : s.regs.rsp.toBitVec + 56#64 = s.regs.rbp.toBitVec + 56#64 := by rw [hsp, hbp]
  have hs24 : RdOK (s.regs.rbp.toBitVec + 24#64) 8 := hFr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hs32 : RdOK (s.regs.rbp.toBitVec + 32#64) 8 := hFr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hs48 : RdOK (s.regs.rbp.toBitVec + 48#64) 8 := hFr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hnmv : BitVec.ofNat 64 g.nPc * 4#64 + 24#64 = BitVec.ofNat 64 (24 + 4 * g.nPc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    lia
  have hnm : (BitVec.ofNat 64 g.nPc * 4#64 + 24#64).toNat = 24 + 4 * g.nPc := by
    rw [hnmv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsize]
  simp only [BodyMem, Lent, ArgsOpen, Slots, Saved, Spent, memRegion_zero, emp_sepConj]
  rw [← hsp, e8c, e16c, e24c, e32c, e40c, e48c, e56c]
  xrun hk
  xcallRe ha with (⟨x.rb, g.rti, x.rl⟩ : AllocArgs)
  case room => exact s.regs.rsp.toBitVec.toNat - x.lo.toNat
  case hroom => rw [hspn]; lia
  case hD => lia
  case hmem =>
    simp only [Reg64s.get64, ibAllocC, callEntry_r14']
    rw [hlo', h14']
    xent
  case hal => first | exact hal' | (simp only [Reg64s.get64, BitVec.sub_zero]; exact hal')
  case hdf => first | (xnormt; exact hdf) | (xnormt; rfl) | rfl | exact hdf
  case hargs => exact hok.room
  case hacc => show IbRoomAcc _ _ _; rw [callEntry_r14', h14']; exact hraccT
  case hstk =>
    have hb := (hfix.area.below (n := 112) (by lia)).guard (slack := 0) (by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)
    have ebelow : t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 := by
      rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [ebelow] at hb
    simp only [Reg64s.get64]
    first
      | exact harea'
      | exact hb
      | (rw [show s.regs.rsp.toBitVec - 8 = s.regs.rsp.toBitVec - 8#64 by rfl]; exact hb)
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (Or.inr ⟨GiveUpAt.trans hg' ?_ ?_ hkept, ?_⟩))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · exact end_anyR' hm' (by xent)
  case hret =>
    intro s' hres
    obtain ⟨hrax, -⟩ := hres
    have hrax' : s'.regs.rax.toBitVec = g.rti := hrax
    refine wpS_sat_pure' (by
      conv => lhs; simp only [ibAllocC, sepConj_assoc, sepConj_pure_left_comm]
      exact entails_refl _) (fun hal1 => ?_)
    simp only [Reg64s.get64, callEntry_r14', callEntry_rdi', hnm] at hal1 ⊢
    rw [hlo', h14']
    obtain ⟨hal1a, -⟩ := hal1
    generalize hS : (afterCall _ s' : MachineData) = S
    have hSax : S.regs.rax.toBitVec = s'.regs.rax.toBitVec := by rw [← hS]; rfl
    have hSsp : S.regs.rsp.toBitVec = s.regs.rsp.toBitVec := by rw [← hS]; rfl
    have hSbp : S.regs.rbp.toBitVec = s.regs.rbp.toBitVec := by rw [← hS]; rfl
    have hSbx : S.regs.rbx.toBitVec = s.regs.rbx.toBitVec := by rw [← hS]; rfl
    have hS14 : S.regs.r14.toBitVec = s.regs.r14.toBitVec := by rw [← hS]; rfl
    have hS15 : S.regs.r15.toBitVec = s.regs.r15.toBitVec := by rw [← hS]; rfl
    have hS14u : S.regs.r14 = s.regs.r14 := by rw [← hS]; rfl
    have hS15u : S.regs.r15 = s.regs.r15 := by rw [← hS]; rfl
    have hSdf : S.df = false := by rw [← hS]; rfl
    have hSrax : S.regs.rax.toBitVec = g.rti := hSax.trans hrax'
    have hSsp' := hSsp.trans hsp
    have hSbp' := hSbp.trans hbp
    rw [← hSsp, ← hSbp]
    rw [← hS15] at adlo adhi adlo2 adhi2 hArlo hArhi hArlo2 hArhi2
    rw [← hSbp] at hs24 hs32 hs48 e8c e16c e24c e32c e40c e48c e56c
    rw [← hSsp] at e8c e16c e24c e32c e40c e48c e56c
    have hr8le : round8 (24 + 4 * g.nPc) ≤ x.rl.toNat - g.rti.toNat :=
      round8_le' hal1a (by
        have := hok.room.al_lim; have := hok.room.al_top; have := hok.room.le2; lia)
    obtain ⟨hroom8, ht8⟩ := roomOK_alloc hok.room hr8le (round8_mod' _)
    have hwK : WrOK g.rti (x.rl.toNat - g.rti.toNat) := hraccT.2.2.2
    have hw0 : WrOK g.rti 4 := wr_at hwK 0 4 (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
    have hw4 : WrOK (g.rti + 4#64) 4 := wr_at hwK 4 4 (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
    have hw8 : WrOK (g.rti + 8#64) 8 := wr_at hwK 8 8 (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
    have hw16 : WrOK (g.rti + 16#64) 4 := wr_at hwK 16 4 (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
    have hw20 : WrOK (g.rti + 20#64) 4 := wr_at hwK 20 4 (by lia) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
    rw [keyBlock_split_round8 g.rti g.nPc (by lia)]
    rw [← hSrax]
    refine wpS_sat_mono (P' := KeyMem T nd x t ra R g S.regs.rsp.toBitVec S.regs.rbp.toBitVec
      S.regs.rax.toBitVec (KeyFree T x g S.regs.rax.toBitVec))
      (by simp only [KeyMem, KeyFree, Saved]; xent) ?_
    have r1 := keymem_rd T nd x t ra R g S.regs.rsp.toBitVec S.regs.rbp.toBitVec S.regs.rax.toBitVec
      (KeyFree T x g S.regs.rax.toBitVec) (x.a.hd + 2) hhdlt adlo
    have r1' := keymem_rd T nd x t ra R g S.regs.rsp.toBitVec S.regs.rbp.toBitVec S.regs.rax.toBitVec
      (KeyFree T x g S.regs.rax.toBitVec) (x.a.hd + 2) hhdlt adlo2
    rw [hlo32] at r1 r1'
    xnorm_at r1
    xnorm_at r1'
    xnorm_at hArlo
    xnorm_at hArlo2
    xnorm_at hArhi
    xnorm_at hArhi2
    rw [← hSrax] at hw0 hw4 hw8 hw16 hw20
    xnorm_at hw0
    xnorm_at hw4
    xnorm_at hw8
    xnorm_at hw16
    xnorm_at hw20
    simp only [KeyMem, KeyFree] at r1 r1' ⊢
    xstep 4
    try
      first
        | refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp r1 hArlo))
            X86WP.WrM.reg32 ?_
        | refine X86WP.wpS_mov (X86WP.OpRdM.rm (X86WP.RdM.mem X86WP.AddrEq.base_idx_disp r1' hArlo2))
            X86WP.WrM.reg32 ?_
      xnorm
      xrun hk
    generalize hS2 : (⟨_, _, _, _, _⟩ : MachineData) = S2
    have h2sp : S2.regs.rsp.toBitVec = S.regs.rsp.toBitVec := by rw [← hS2] <;> rfl
    have h2bp : S2.regs.rbp.toBitVec = S.regs.rbp.toBitVec := by rw [← hS2] <;> rfl
    have h2_13 : S2.regs.r13.toBitVec = S.regs.rax.toBitVec := by rw [← hS2] <;> rfl
    have h2_15 : S2.regs.r15.toBitVec = S.regs.r15.toBitVec := by rw [← hS2] <;> rfl
    have h2cx : S2.regs.rcx.toBitVec = BitVec.ofNat 64 x.a.hd := by rw [← hS2] <;> rfl
    have h2bxu : S2.regs.rbx = S.regs.rbx := by rw [← hS2] <;> rfl
    have h2_14u : S2.regs.r14 = S.regs.r14 := by rw [← hS2] <;> rfl
    have h2_15u : S2.regs.r15 = S.regs.r15 := by rw [← hS2] <;> rfl
    have h2dfS : S2.df = S.df := by rw [← hS2] <;> rfl
    have h2rax : S2.regs.r13.toBitVec = g.rti := h2_13.trans hSrax
    have h2Ssp : S2.regs.rsp.toBitVec = s.regs.rsp.toBitVec := h2sp.trans hSsp
    have h2Sbp : S2.regs.rbp.toBitVec = s.regs.rbp.toBitVec := h2bp.trans hSbp
    have h2Sbx : S2.regs.rbx.toBitVec = s.regs.rbx.toBitVec := by rw [h2bxu]; exact hSbx
    have h2S14 : S2.regs.r14.toBitVec = s.regs.r14.toBitVec := by rw [h2_14u]; exact hS14
    have h2S15 : S2.regs.r15.toBitVec = s.regs.r15.toBitVec := by rw [h2_15u]; exact hS15
    have h2S14u : S2.regs.r14 = s.regs.r14 := h2_14u.trans hS14u
    have h2S15u : S2.regs.r15 = s.regs.r15 := h2_15u.trans hS15u
    have h2Sdf : S2.df = false := h2dfS.trans hSdf
    have h2Ssp' := h2Ssp.trans hsp
    have h2Sbp' := h2Sbp.trans hbp
    rw [← h2sp, ← h2bp, ← h2_13]
    rw [← h2_15] at adhi adhi2 hArhi hArhi2
    rw [← h2cx] at adhi adhi2 hArhi hArhi2
    rw [← h2_13] at hw4 hw8 hw16 hw20
    rw [← h2bp] at hs24 hs32 hs48 e8c e16c e24c e32c e40c e48c e56c
    rw [← h2sp] at e8c e16c e24c e32c e40c e48c e56c
    refine wpS_sat_mono (P' := KeyMem T nd x t ra R g S2.regs.rsp.toBitVec S2.regs.rbp.toBitVec
      S2.regs.r13.toBitVec
      (KeyFree1 T x g S2.regs.r13.toBitVec (BitVec.setWidth 32 (P >>> 0))))
      (by simp only [KeyMem, KeyFree1, Saved]; xent) ?_
    have r2 := keymem_rd T nd x t ra R g S2.regs.rsp.toBitVec S2.regs.rbp.toBitVec S2.regs.r13.toBitVec
      (KeyFree1 T x g S2.regs.r13.toBitVec (BitVec.setWidth 32 (P >>> 0)))
      (x.a.hd + 2 + 1) hhdlt3 adhi
    have r2' := keymem_rd T nd x t ra R g S2.regs.rsp.toBitVec S2.regs.rbp.toBitVec S2.regs.r13.toBitVec
      (KeyFree1 T x g S2.regs.r13.toBitVec (BitVec.setWidth 32 (P >>> 0)))
      (x.a.hd + 2 + 1) hhdlt3 adhi2
    rw [hhi32] at r2 r2'
    xnorm_at r2
    xnorm_at r2'
    simp only [KeyMem, KeyFree1] at r2 r2' ⊢
    xrun hk
    have hrtle' : x.rt.toNat ≤ (g.rti + BitVec.ofNat 64 (round8 (24 + 4 * g.nPc))).toNat := by
      rw [ht8]; lia
    have hok' : MidOK T x { g with rti := g.rti + BitVec.ofNat 64 (round8 (24 + 4 * g.nPc)) } :=
      { hok with rtle := hrtle', room := hroom8 }
    have hkroom : KeyRoom T x { g with rti := g.rti + BitVec.ofNat 64 (round8 (24 + 4 * g.nPc)) }
        S2.regs.r13.toBitVec := by
      refine ⟨by rw [h2rax]; exact hrtle, ?_⟩
      show S2.regs.r13.toBitVec.toNat + round8 (24 + 4 * g.nPc) = _
      rw [h2rax, ht8]
      try lia
    xcut (.copy { g with rti := g.rti + BitVec.ofNat 64 (round8 (24 + 4 * g.nPc)) }
      S2.regs.r13.toBitVec 0)
    ·
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hkroom, ?_, ?_, ?_, by lia, hok', hall, hfix⟩
      · first | (xnormt; exact h2Ssp') | (xnormt; exact h2Ssp) | (xnormt; rw [h2Ssp]; exact hsp)
              | (xnormt; rfl) | rfl | exact hsp
      · first | (xnormt; exact h2Sbp') | (xnormt; exact h2Sbp) | (xnormt; rw [h2Sbp]; exact hbp)
              | (xnormt; rfl) | rfl | exact hbp
      · first | (xnormt; exact h2Sbx) | (xnormt; rw [h2Sbx]; exact hbx) | (xnormt; rfl) | rfl | exact hbx
      · first | exact h2S14u.trans h14 | (xnormt; exact h2S14u.trans h14) | (xnormt; exact h2S14)
              | (xnormt; rfl) | rfl | exact h14
      · first | exact h2S15u.trans h15 | (xnormt; exact h2S15u.trans h15) | (xnormt; exact h2S15)
              | (xnormt; rfl) | rfl | exact h15
      · first | (xnormt; exact h2Sdf) | (xnormt; rw [h2Sdf]) | (xnormt; rfl) | rfl | exact hdf
      · first | (xnormt; exact hkept) | (xnormt; rw [← hS2, ← hS]; exact hkept) | exact hkept | assumption
      · first | (xnormt; assumption) | (xnormt; rw [← hS2, ← hS]; assumption) | (xnormt; rfl) | rfl | assumption
      · first | (xnormt; assumption) | (xnormt; rw [← hS2, ← hS]; assumption) | (xnormt; rfl) | rfl | simp
              | assumption
      · first | (xnormt; assumption) | (xnormt; rw [← hS2, ← hS]; assumption) | (xnormt; rfl) | rfl | assumption
    ·
      simp only [BodyMem, Lent, ArgsOpen, Slots, keyPart_zero_eq, Spent, memRegion_zero, emp_sepConj,
        BitVec.add_zero]
      rw [← h2rax, ← h2Ssp', e8c, e16c, e24c, e32c, e40c, e48c, e56c, keyHead_split, pack_same_lo hnPc32,
        pack_same_hi hnPc32]
      try simp only [hP]
      first
        | xsep hm
        | xent
    · lia
