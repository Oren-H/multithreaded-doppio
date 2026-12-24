import ConLecheX86.F2.Prove.Lvl.Simp
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.Lvl.LvlC
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F9.Lp
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL memo_put_self memo_put_ne)
open ConLecheX86.F2.Prove.Lvl.SimpM
open ConLecheX86.F2.Prove.Lvl.Simp
open_if_ns ConLecheX86.F2.Prove.Lvl.LvlC

namespace ConLecheX86.F2.Prove.Lvl.SimpW
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Lvl

theorem simplify_lsuccN : ∀ (k : Nat) (l : Level), Level.simplify (lsuccN k l) = lsuccN k (Level.simplify l)
  | 0, _ => rfl
  | k + 1, l => by
    show Level.succ (Level.simplify (lsuccN k l)) = Level.succ (lsuccN k (Level.simplify l))
    rw [simplify_lsuccN k l]

theorem dec_param {st : Store} {h p : Handle} {l : Level} (hd : st.decodeL h = some l)
    (hv : st.viewL? h = some (.param p)) : ∃ nm, l = .param nm := by
  have hi := decodeL_inv hd
  cases l with
  | zero => have hi : st.viewL? h = some .zero := hi; rw [hv] at hi; cases hi
  | succ _ => obtain ⟨_, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | max _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | imax _ _ => obtain ⟨_, _, hv', -⟩ := hi; rw [hv] at hv'; cases hv'
  | param nm => exact ⟨nm, rfl⟩

theorem t32_16 {v : NodeL} (h : BitVec.ofNat 32 (tagOf (.l v)) = 16#32) : v = .zero := by
  cases v <;> simp only [tagOf] at h <;> first | rfl | exact absurd h (by decide)

theorem t32_18 {v : NodeL} (h : BitVec.ofNat 32 (tagOf (.l v)) = 18#32) : ∃ a b, v = .max a b := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem t32_19 {v : NodeL} (h : BitVec.ofNat 32 (tagOf (.l v)) = 19#32) : ∃ a b, v = .imax a b := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, _, rfl⟩ | exact absurd h (by decide)

theorem t32_20 {v : NodeL} (h : BitVec.ofNat 32 (tagOf (.l v)) = 20#32) : ∃ p, v = .param p := by
  cases v <;> simp only [tagOf] at h <;> first | exact ⟨_, rfl⟩ | exact absurd h (by decide)

variable [XHost]

/-- The contract for handles below `n`. -/
def simpBelow (V : Tables2) (n : Nat) : Contract (LArgs V) :=
  { simpC V with args := fun x t => (simpC V).args x t ∧ t.regs.rdi.toBitVec.toNat < n }

inductive SCut (V : Tables2)
  | entry | peel | bin
  | imax (σ₂ : RState) (img₂ : StoreImg2) (vi₂ : V.Img) (stage : Nat)
  | wrapq (σ₁ : RState) (img₁ : StoreImg2) (vi₁ : V.Img)
  | wrap (σw : RState) (imgw : StoreImg2) (viw : V.Img)
  | put (σp : RState) (imgp : StoreImg2) (vip : V.Img)

/-- The frame of the body (`rsp` = the entry's `rsp - 40`), `rbx = u` the call's handle, the memo of `u` empty in
the call's state, and the call's static facts. -/
def SFrame (V : Tables2) (n : Nat) (x : LArgs V) (t s : MachineData) : Prop :=
  t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 40#64 ∧ s.regs.rsp.toBitVec.toNat % 16 = 0 ∧
  s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s ∧
  (simpC V).args x t.noMem ∧ (simpC V).acc x t.noMem ∧ x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧
  t.regs.rdi.toBitVec.toNat < n ∧ s.regs.rbx.toBitVec.toNat = t.regs.rdi.toBitVec.toNat ∧
  x.σ.lsimp.get? t.regs.rdi.toBitVec.toNat = none

/-- The peeled chain: `r12 = k` `succ`s from `u` down to the base `xh` (in `r13`). -/
def SChainAt (V : Tables2) (x : LArgs V) (t s : MachineData) (k xh : Nat) (lx : Level) : Prop :=
  s.regs.r12.toBitVec.toNat = k ∧ s.regs.r13.toBitVec.toNat = xh ∧
  SChain x.σ.store k t.regs.rdi.toBitVec.toNat xh ∧ k + xh ≤ t.regs.rdi.toBitVec.toNat ∧
  x.σ.store.decodeL xh = some lx

def SImax (V : Tables2) (n : Nat) (x : LArgs V) (t s : MachineData) (σ₂ : RState) (img₂ : StoreImg2)
    (vi₂ : V.Img) (stage : Nat) : Prop :=
  SFrame V n x t s ∧ ∃ (k xh : Nat) (la lb : Level) (a b sa sb : Nat),
    SChainAt V x t s k xh (.imax la lb) ∧ x.σ.store.viewL? xh = some (.imax a b) ∧
    s.regs.rbp.toBitVec.toNat = sa ∧ s.regs.rsi.toBitVec.toNat = sb ∧ sa < 2 ^ 32 ∧ sb < 2 ^ 32 ∧
    σ₂.store.decodeL sa = some (Level.simplify la) ∧ σ₂.store.decodeL sb = some (Level.simplify lb) ∧
    LPost V t.regs.r14.toBitVec x.σ σ₂ x.img img₂ vi₂ ∧
    (∀ c σ₃, imaxTail la lb sa sb σ₂ = .ok (c, σ₃) → simpWalkLHF2 (.imax la lb) xh x.σ = .ok (c, σ₃)) ∧
    (1 ≤ stage → Level.simplify la ≠ .zero ∧ Level.simplify la ≠ .succ .zero) ∧
    (2 ≤ stage → (Level.simplify lb ≠ .zero ∧ ∀ l', Level.simplify lb ≠ .succ l') ∧ ¬ (sa = a ∧ sb = b))

/-- At `wrapq`: the base's walk done, its value `r` in `eax`, the state `σ₁`. -/
def SWrapq (V : Tables2) (n : Nat) (x : LArgs V) (t s : MachineData) (σ₁ : RState) (img₁ : StoreImg2)
    (vi₁ : V.Img) : Prop :=
  SFrame V n x t s ∧ ∃ (k xh r : Nat) (lx : Level),
    SChainAt V x t s k xh lx ∧ s.regs.rax.toBitVec.toNat = r ∧ r < 2 ^ 32 ∧
    simpWalkLHF2 lx xh x.σ = .ok (r, σ₁) ∧ σ₁.store.decodeL r = some (Level.simplify lx) ∧
    LPost V t.regs.r14.toBitVec x.σ σ₁ x.img img₁ vi₁

/-- In the wrap loop: `r12 = j ≥ 1` interns of `succ` still to make on `eax = c`. -/
def SWrap (V : Tables2) (n : Nat) (x : LArgs V) (t s : MachineData) (σw : RState) (imgw : StoreImg2)
    (viw : V.Img) : Prop :=
  SFrame V n x t s ∧ ∃ (l : Level) (j c : Nat) (lc : Level),
    x.σ.store.decodeL t.regs.rdi.toBitVec.toNat = some l ∧ s.regs.r12.toBitVec.toNat = j ∧ 1 ≤ j ∧
    j ≤ t.regs.rdi.toBitVec.toNat ∧ s.regs.rax.toBitVec.toNat = c ∧ c < 2 ^ 32 ∧
    σw.store.decodeL c = some lc ∧ Level.simplify l = lsuccN j lc ∧
    LPost V t.regs.r14.toBitVec x.σ σw x.img imgw viw ∧
    ∀ h σ₂, sucN j c σw = .ok (h, σ₂) → simpWalkLHF2 l t.regs.rdi.toBitVec.toNat x.σ = .ok (h, σ₂)

/-- At `put`: the walk of `u` done, its value `h` in `eax`, the state `σp`. -/
def SPut (V : Tables2) (n : Nat) (x : LArgs V) (t s : MachineData) (σp : RState) (imgp : StoreImg2)
    (vip : V.Img) : Prop :=
  SFrame V n x t s ∧ ∃ (l : Level) (h : Nat),
    x.σ.store.decodeL t.regs.rdi.toBitVec.toNat = some l ∧ s.regs.rax.toBitVec.toNat = h ∧ h < 2 ^ 32 ∧
    simpWalkLHF2 l t.regs.rdi.toBitVec.toNat x.σ = .ok (h, σp) ∧ σp.store.decodeL h = some (Level.simplify l) ∧
    LPost V t.regs.r14.toBitVec x.σ σp x.img imgp vip

/-- The memory of the body: the return cell, the four saved words, 8 bytes of padding, the cells of the image,
the stack area below. -/
def SMem (V : Tables2) (x : LArgs V) (R : SepProp) (ra : Int64) (t s : MachineData) (img : StoreImg2) (vi : V.Img) :
    SepProp :=
  ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ memRegion s.regs.rsp.toBitVec 8 ∗
    ((LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec img vi x.lim ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R)

def scuts (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (SCut V) where
  lab
    | .entry => "lvl_simplify" | .peel => "lvl_simplify__peel" | .bin => "lvl_simplify__bin"
    | .imax _ _ _ 0 => "lvl_simplify__imax" | .imax _ _ _ 1 => "lvl_simplify__imax2"
    | .imax _ _ _ _ => "lvl_simplify__mk2"
    | .wrapq _ _ _ => "lvl_simplify__wrapq" | .wrap _ _ _ => "lvl_simplify__wrap"
    | .put _ _ _ => "lvl_simplify__put"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧
        Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (simpBelow V n).args x t.noMem ∧ (simpC V).acc x t.noMem ∧
        StackAt 0 s.regs.rsp.toBitVec
    | .peel => fun s => SFrame V n x t s ∧ ∃ k xh, s.regs.r12.toBitVec.toNat = k ∧
        s.regs.rdi.toBitVec.toNat = xh ∧ SChain x.σ.store k t.regs.rdi.toBitVec.toNat xh ∧
        k + xh ≤ t.regs.rdi.toBitVec.toNat
    | .bin => fun s => SFrame V n x t s ∧ ∃ (k xh : Nat) (lx : Level) (a b : Nat), SChainAt V x t s k xh lx ∧
        (x.σ.store.viewL? xh = some (.max a b) ∨ x.σ.store.viewL? xh = some (.imax a b))
    | .imax σ₂ img₂ vi₂ st => fun s => SImax V n x t s σ₂ img₂ vi₂ st
    | .wrapq σ₁ img₁ vi₁ => fun s => SWrapq V n x t s σ₁ img₁ vi₁
    | .wrap σw imgw viw => fun s => SWrap V n x t s σw imgw viw
    | .put σp imgp vip => fun s => SPut V n x t s σp imgp vip
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((simpC V).pre x t.noMem ∗ R))
    | .peel => fun s => SepProp.Satisfies (SMem V x R ra t s x.img x.vi)
    | .bin => fun s => SepProp.Satisfies (SMem V x R ra t s x.img x.vi)
    | .imax _ img₂ vi₂ _ => fun s => SepProp.Satisfies (SMem V x R ra t s img₂ vi₂)
    | .wrapq _ img₁ vi₁ => fun s => SepProp.Satisfies (SMem V x R ra t s img₁ vi₁)
    | .wrap _ imgw viw => fun s => SepProp.Satisfies (SMem V x R ra t s imgw viw)
    | .put _ imgp vip => fun s => SepProp.Satisfies (SMem V x R ra t s imgp vip)
  meas
    | .entry => fun _ => 2 ^ 64
    | .peel => fun s => 2 ^ 40 + s.regs.rdi.toBitVec.toNat
    | .bin => fun _ => 2 ^ 39
    | .imax _ _ _ st => fun _ => 2 ^ 38 - min st 2
    | .wrapq _ _ _ => fun _ => 2 ^ 35
    | .wrap _ _ _ => fun s => 2 ^ 33 + s.regs.r12.toBitVec.toNat
    | .put _ _ _ => fun _ => 0

omit [XHost] in
/-- The five frame words of the body at the top of the stack area. -/
theorem split40 {lo T : BitVec 64} (h : lo.toNat + 40 ≤ T.toNat) :
    memRegion lo (T.toNat - lo.toNat) = memRegion (T - 8#64) 8 ∗ memRegion (T - 16#64) 8 ∗
      memRegion (T - 24#64) 8 ∗ memRegion (T - 32#64) 8 ∗ memRegion (T - 40#64) 8 ∗
      memRegion lo ((T - 40#64).toNat - lo.toNat) := by
  have hT := T.isLt
  have e24 : (T - 24#64).toNat = T.toNat - 24 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e32 : (T - 32#64).toNat = T.toNat - 32 := by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e1 : T - 24#64 - 8#64 = T - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : T - 32#64 - 8#64 = T - 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [Zeroness.split24 (by lia), Zeroness.split8 (r := T - 24#64) (by lia), e1,
    Zeroness.split8 (r := T - 32#64) (by lia), e2]

theorem r_entry {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (scuts V n x R ra t).Region ((simpC V).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hdi, hsaved, hdf, hkept, hal, ⟨hargs, hun⟩, hacc, hstk⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva hun
  have epre : (simpC V).pre x t.noMem = LCells V t.regs.r15.toBitVec t.regs.r14.toBitVec x.img x.vi x.lim ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) := rfl
  rw [epre]
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  rw [← h14] at hva
  rw [← hsp] at hst
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hrS : RdOK (s.regs.r14.toBitVec + 56#64) 8 := RdOK.within_wr hsa.1 (by
    rw [show s.regs.r14.toBitVec + 56#64 - s.regs.r14.toBitVec = 56#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  simp only [LCells, StoreCells2]
  xstep 2
  xstep 1
  · xend
    refine lv_exh (R := R) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept ?_
    exact Zeroness.any_of (R := R) (by xent) hm
  · have hg : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      have h := ‹s.regs.rsp.toBitVec.ult x.lim = false›
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
      exact h
    have hlim' : x.lo.toNat + 331776 ≤ x.lim.toNat := hlim
    have ⟨hr40, hw40⟩ := StackArea.guard (slack := 40) hst (by lia)
    obtain ⟨hu32, hud⟩ := hu
    obtain ⟨l, hdl⟩ := Option.isSome_iff_exists.1 hud
    obtain ⟨vu, hvu⟩ := viewL_some_of_decodeL hdl
    obtain ⟨hlenu, -, -⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hvu
    have hju : s.regs.rdi.toBitVec.toNat + 4 < x.img.us.length := by rw [hdi]; lia
    rw [← hsp, split40 (by lia)]
    have hiu := isL_of_decodeL hdl
    have elo : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 =
        x.img.us.getD (t.regs.rdi.toBitVec.toNat + 4) 0#32 := by rw [hdi]
    xrun hk
    ·
      rename_i h0 _
      have h0' : (x.img.us.getD (t.regs.rdi.toBitVec.toNat + 4) 0#32).toNat = 0 := by rw [← elo, h0]; rfl
      have hnone := LsRel.miss hls hiu h0'
      xcut .peel
      · refine ⟨⟨?_, ?_, h14, h15, hdf, hkept, hargs', hacc', by rw [← hsp]; exact hg, hun, ?_, hnone⟩,
          0, t.regs.rdi.toBitVec.toNat, rfl, by rw [hdi], rfl, by lia⟩
        · show t.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 40#64 + 40#64
          rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show (s.regs.rsp.toBitVec - 40#64).toNat % 16 = 0
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat = _
          exact zext32 (by rw [hdi]) hu32
      · simp only [SMem, LCells, StoreCells2]
        rw [show s.regs.rsp.toBitVec - 40#64 + 40#64 = s.regs.rsp.toBitVec by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 40#64 + 32#64 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 40#64 + 24#64 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 40#64 + 16#64 = s.regs.rsp.toBitVec - 24#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          show s.regs.rsp.toBitVec - 40#64 + 8#64 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
          ← hbx, ← hbp, ← h12, ← h13, ← h14, ← h15]
        xsep hm
      · show 2 ^ 40 + s.regs.rdi.toBitVec.toNat < 2 ^ 64
        rw [hdi]; lia
    ·
      rename_i hne
      have hne' : (x.img.us.getD (t.regs.rdi.toBitVec.toNat + 4) 0#32).toNat ≠ 0 := by
        intro h0; rw [← elo] at h0
        have : x.img.us.getD (s.regs.rdi.toBitVec.toNat + 4) 0#32 = 0#32 := BitVec.eq_of_toNat_eq h0
        rw [this] at hne; exact absurd hne (by decide)
      have hhit := LsRel.hit hls hiu hne'
      obtain ⟨lu, hlu, hlv⟩ := hls.back _ _ hhit
      xend
      refine lv_ret x.σ x.img x.vi ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
        ⟨_, by rw [simplifyLH_eq hdl]; exact call_hit hhit, ⟨?_, lu, hlu, hlv⟩, LPost.refl hok hvok hacc'.2.1 hls⟩ ?_
      · show s.regs.rsp.toBitVec + 8#64 = t.regs.rsp.toBitVec + 8#64
        rw [hsp]
      · show (BitVec.setWidth 64 _).toNat = _
        rw [BitVec.toNat_setWidth, elo]
        have := (x.img.us.getD (t.regs.rdi.toBitVec.toNat + 4) 0#32).isLt
        lia
      · rw [← hsp, split40 (by lia)]
        simp only [LCells, StoreCells2]
        rw [← h14, ← h15]
        xsep hm

set_option maxHeartbeats 4000000 in
theorem r_peel {k : Nat} (hk : XInfixAt code k) (V : Tables2) (n : Nat) (x : LArgs V) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (scuts V n x R ra t).Region ((simpC V).Outcome 0 x R ra t) .peel := by
  xenter hk
  obtain ⟨hF, kk, xh, h12, hdi, hch, hkx⟩ := hpre
  have hF' := hF
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hargs, hacc, hg, hun, hbx, hnone⟩ := hF
  obtain ⟨hok, hvok, hls, hlim, -, hu⟩ := hargs
  have hacc' := hacc
  obtain ⟨hsa, hva, hst⟩ := hacc
  simp only [simpC, lvC, MachineData.noMem] at hst hu hsa hva
  simp only [SMem, LCells, StoreCells2]
  rw [← h14, ← h15]
  rw [← h14, ← h15] at hsa
  have hrB : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hwf := hok.wf2
  have har := hok.arena
  obtain ⟨l, hdl⟩ := Option.isSome_iff_exists.1 hu.2
  obtain ⟨lx, hdx, -⟩ := SChain.decode hch hdl
  obtain ⟨vx, hvx⟩ := viewL_some_of_decodeL hdx
  obtain ⟨hlenx, htagx, hfox⟩ := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hwf har hvx
  have hx32 : xh < 2 ^ 32 := by have := hu.1; lia
  have hjx : s.regs.rdi.toBitVec.toNat < x.img.us.length := by lia
  have hX8 := tag8 (us := x.img.us) hdi hx32 htagx
  have hX32 : BitVec.setWidth 32 (BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32)) =
      BitVec.ofNat 32 (tagOf (.l vx)) := by rw [hdi]; exact tagXu htagx (by cases vx <;> simp [tagOf])
  xrun hk
  ·
    rename_i h17
    rw [hX8] at h17
    obtain ⟨c, e⟩ := tag_17 h17; subst e
    obtain ⟨lx', -, hc, hdc⟩ := dec_succ hdx hvx
    have hc : @LT.lt Nat instLTNat c xh := hc
    replace hfox : u64At x.img.us (xh + 2) = pack c 0 := hfox
    have hrdi := lo_half2 hdi hfox (by lia) (by lia)
    xcut .peel
    · refine ⟨hF', kk + 1, c, ?_, hrdi, SChain.snoc hch hvx, by lia⟩
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h12]; lia
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · rw [hrdi, hdi]; lia
  ·
    rename_i h18
    rw [hX32] at h18
    obtain ⟨a, b, e⟩ := t32_18 h18; subst e
    xcut .bin
    · exact ⟨hF', kk, xh, lx, a, b, ⟨h12, zext32 hdi hx32, hch, hkx, hdx⟩, Or.inl hvx⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i h19
    rw [hX32] at h19
    obtain ⟨a, b, e⟩ := t32_19 h19; subst e
    xcut .bin
    · exact ⟨hF', kk, xh, lx, a, b, ⟨h12, zext32 hdi hx32, hch, hkx, hdx⟩, Or.inr hvx⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    xend
    refine lv_exh (R := R) ConLecheX86.Prove.Exit.GiveUp.exhausted h14 h15 hdf hkept ?_
    exact Zeroness.any_of (R := R) (by xent) hm
  ·
    rename_i h16
    rw [hX32] at h16
    have e := t32_16 h16; subst e
    have el := dec_zero hdx hvx; subst el
    xcut (.wrapq x.σ x.img x.vi)
    · exact ⟨hF', kk, xh, xh, .zero, ⟨h12, zext32 hdi hx32, hch, hkx, hdx⟩, zext32 hdi hx32, hx32,
        walk_zero hvx, hdx, LPost.refl hok hvok hacc'.2.1 hls⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia
  ·
    rename_i h20
    rw [hX32] at h20
    obtain ⟨p, e⟩ := t32_20 h20; subst e
    obtain ⟨nm, el⟩ := dec_param hdx hvx; subst el
    xcut (.wrapq x.σ x.img x.vi)
    · exact ⟨hF', kk, xh, xh, .param nm, ⟨h12, zext32 hdi hx32, hch, hkx, hdx⟩, zext32 hdi hx32, hx32,
        walk_param hvx, hdx, LPost.refl hok hvok hacc'.2.1 hls⟩
    · simp only [SMem, LCells, StoreCells2]; rw [← h14, ← h15]; xsep hm
    · lia

end ConLecheX86.F2.Prove.Lvl.SimpW
