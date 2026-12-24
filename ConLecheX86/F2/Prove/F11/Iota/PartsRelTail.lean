import ConLecheX86.F2.Prove.F11.Iota.PartsRelCuts
import ConLecheX86.F2.Prove.F11.Iota.PartsRelYes243
import ConLecheX86.F2.Prove.F11.Iota.PartsRelModel
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot
import ConLecheX86.Prove.F11.Iota.ListLvlEq
import ConLecheX86.Prove.F11.Iota.ListEqForms
import ConLecheX86.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.Prove.F11.G4.P2Lemmas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Iota.Contracts
import ConLecheX86.F2.Prove.F11.Iota.ListEqForms
import ConLecheX86.F2.Prove.F11.Iota.Model
import ConLecheX86.F2.Prove.F11.Iota.PartsRelForms
import ConLecheX86.F2.Prove.F11.Iota.PartsRelRec
import ConLecheX86.F2.Prove.F11.Iota.PartsRelSlice
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Prove.F5.Spine2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.GivenReads

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11.Leaf (EnvLink)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc)
open ConLecheX86.Prove.F11.G4.P2 (wpS_sat_pure wpS_sat_ent end_any' words32_memRegion)

open ConLecheX86.F2.Gen.HideBV
open ConLecheX86.F2.Store.Given (wpS_rd)
namespace ConLecheX86.F2.Prove.F11.Iota.PartsRelTail
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Iota

open ConLecheX86.F2.Prove.F11.Iota.PartsRel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Iota

def sfx : Program := ⸨prog|
  movq 0(%rsp), %rdi
  movl 16(%r12), %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_rel__no
  movq %rdx, %rdi
  movq 0(%rsp), %rsi
  movq 56(%rbp), %rdx
  movq 64(%rbp), %rcx
  callq ib_list_ann_eq
  testl %eax, %eax
  je ib_iota_parts_rel__no
  movq 0(%rbx), %rdi
  movq 8(%rbx), %rsi
  movq 0(%rbp), %rdx
  movq 8(%rbp), %rcx
  callq ib_list_ann_eq
  jmp ib_iota_parts_rel__ret⸩

variable [XHost] (T : TierI)

/-! ## Small facts -/

omit [XHost] in
/-- `paramsAnnEq` answered `false`: the answer `false`. -/
theorem if_false_run {x y : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (false, σ₁)) :
    ((do if ← x then y else pure false) : AM RState Bool) σ = .ok (false, σ₁) := by
  rm_simp [h]

omit [XHost] in
/-- `paramsAnnEq` answered `true`: the second list comparison decides. -/
theorem if_true_run {x y : AM RState Bool} {σ σ₁ : RState} (h : x σ = .ok (true, σ₁)) :
    ((do if ← x then y else pure false) : AM RState Bool) σ = y σ₁ := by
  rm_simp [h]

/-- The REC's type word (byte 16 of the CREC, `movl 16(%r12), %esi`) may be read: it lies in the CREC's area,
which `EnvAcc` makes writable. -/
theorem type_rd {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH} {i : Nat} {rl : RecRuleH}
    (h : RuleSlot e r rb ci i rl rla) (hok : ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK e) (hacc : EnvAcc e) :
    RdOK (r + 16#64) 4 := by
  obtain ⟨ws, lim, o, rr, harea, hcrec, hr, -, -⟩ := ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.ruleSlot_at h
  obtain ⟨hlim, hwrap⟩ := hok.at_area harea
  have ho : o + 6 ≤ lim := hcrec.1
  have hw : WrOK rb (8 * ws.length) := by
    rcases harea with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> subst h1 <;> subst h2
    · exact hacc.1
    · exact hacc.2.2.2
  refine RdOK.within_wr hw ?_
  have e1 : r + 16#64 - rb = BitVec.ofNat 64 (8 * o) + 16#64 := by rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

omit [XHost] in
/-- A W_IB list of handles covers `4 n` bytes. -/
theorem ibl_region (a : BitVec 64) (tys : List Handle) (hb : 4 * tys.length ≤ 2 ^ 64) :
    IbList a (G0.cells32 tys) ⊢ memRegion a (4 * tys.length) := by
  have hl : (G0.cells32 tys).length = tys.length := by simp [G0.cells32]
  have := words32_memRegion (G0.cells32 tys) a (by rw [hl]; exact hb)
  rw [hl] at this
  exact this

omit [XHost] in
theorem top_toNat (rt : BitVec 64) (k : Nat) (hnw : rt.toNat + k < 2 ^ 64) :
    (rt + BitVec.ofNat 64 k).toNat = rt.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia : k < 2 ^ 64), Nat.mod_eq_of_lt hnw]

omit [XHost] in
/-- The room's used part after a strip of `n` domains: the list's `4 n` bytes and the pad. -/
theorem region_list (rt : BitVec 64) (n : Nat) (hnw : rt.toNat + round8 (4 * n) < 2 ^ 64) :
    memRegion rt ((rt + BitVec.ofNat 64 (round8 (4 * n))).toNat - rt.toNat) =
      memRegion rt (4 * n) ∗ memRegion (rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) := by
  have h4 : 4 * n ≤ round8 (4 * n) := by unfold round8; lia
  have e : (rt + BitVec.ofNat 64 (round8 (4 * n))).toNat - rt.toNat = 4 * n + (round8 (4 * n) - 4 * n) := by
    rw [top_toNat rt _ hnw]; lia
  rw [e, memRegion_split _ _ _ (by lia)]

omit [XHost] in
/-- An entailment through one replaced part (found by cancellation on both sides). -/
theorem ent_via {P A A' Q R : SepProp} (h1 : P ⊢ A ∗ R) (h2 : A ⊢ A') (h3 : A' ∗ R ⊢ Q) : P ⊢ Q :=
  entails_trans h1 (entails_trans (sepConj_mono_left h2) h3)

/-- A fact of the memory, taken to the context. -/
theorem wpS_of_sat {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (hφ : ∀ m, m ⊨ P → φ) (h : φ → wpS p Q E s (Satisfies P)) :
    wpS p Q E s (Satisfies P) := fun m hm => h (hφ m hm) m hm

/-- An existential in the middle of a memory assertion, taken to the context. -/
theorem wpS_ex2 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A F : SepProp} {C : α → SepProp}
    (h : ∀ v, wpS p Q E s (Satisfies (A ∗ (C v ∗ F)))) : wpS p Q E s (Satisfies (A ∗ ((∃∗ v, C v) ∗ F))) := by
  intro m hm
  rw [sepExists_sepConj, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨v, hv⟩, hk⟩ := hm
  exact h v m ⟨hh, hv, hk⟩

omit [XHost] in
/-- Two owned regions never share a byte. -/
theorem region_share {m : Mem 64} {a b x : BitVec 64} {n k : Nat} {F : SepProp}
    (hm : m ⊨ memRegion a n ∗ (memRegion b k ∗ F)) (ha : InRegion a n x) (hb : InRegion b k x) : False := by
  obtain ⟨h, ⟨h1, h2, hd, rfl, ⟨f, hf⟩, ⟨h21, h22, -, rfl, ⟨g, hg⟩, -⟩⟩, -⟩ := hm
  have hf' : h1 = regionHeap a n f := hf
  have hg' : h21 = regionHeap b k g := hg
  subst hf' hg'
  have := hd.1 x
  simp only [Heap.CellDisjoint, regionHeap, Heap.union, ha, hb, ↓reduceIte, Option.some_or] at this
  rcases this with h | h | ⟨_, h, _⟩ <;> cases h

omit [XHost] in
/-- **A strip's new top did not wrap**. -/
theorem no_wrap {m : Mem 64} {top lim x : BitVec 64} {r : Nat} {F1 F2 F3 : SepProp} (hr : r < 2 ^ 64)
    (htl : top.toNat ≤ lim.toNat)
    (h12 : m ⊨ memRegion top r ∗ (memRegion (top + BitVec.ofNat 64 r)
      (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗ F1))
    (h13 : m ⊨ memRegion top r ∗ (memRegion x 8 ∗ F2))
    (h23 : m ⊨ memRegion (top + BitVec.ofNat 64 r) (lim.toNat - (top + BitVec.ofNat 64 r).toNat) ∗
      (memRegion x 8 ∗ F3)) :
    top.toNat + r < 2 ^ 64 := by
  have ht := top.isLt
  have hl := lim.isLt
  have hx := x.isLt
  rcases Nat.lt_or_ge (top.toNat + r) (2 ^ 64) with hok | hw
  · exact hok
  exfalso
  have ht' : (top + BitVec.ofNat 64 r).toNat = top.toNat + r - 2 ^ 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rcases Nat.lt_or_ge top.toNat lim.toNat with hlt | hge
  · refine region_share h12 (x := top) ?_ ?_
    · simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia
    · simp only [InRegion, BitVec.toNat_sub, ht']; lia
  · by_cases hd : (x - top).toNat < r
    · exact region_share h13 hd (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia)
    · refine region_share h23 ?_ (x := x) (by simp only [InRegion, BitVec.sub_self, BitVec.toNat_zero]; lia)
      simp only [InRegion, BitVec.toNat_sub, ht'] at hd ⊢
      lia

omit [XHost] in
/-- **The strip's list did not wrap**. -/
theorem strip_nowrap {m : Mem 64} {S base top lim x : BitVec 64} {tys : List Handle} {F : SepProp}
    (hn : tys.length < 2 ^ 32) (htl : top.toNat ≤ lim.toNat)
    (hm : m ⊨ (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ IbList top (G0.cells32 tys) ∗
        memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
        (memRegion x 8 ∗ F)) :
    top.toNat + round8 (4 * tys.length) < 2 ^ 64 := by
  have h4 : 4 * tys.length ≤ round8 (4 * tys.length) := by unfold round8; lia
  have hr : round8 (4 * tys.length) < 2 ^ 64 := by unfold round8; lia
  have hlist : IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length) ⊢
      memRegion top (round8 (4 * tys.length)) := by
    rw [show round8 (4 * tys.length) = 4 * tys.length + (round8 (4 * tys.length) - 4 * tys.length) by lia,
      memRegion_split _ _ _ (by lia), Nat.add_sub_cancel_left]
    exact sepConj_mono_left (ibl_region top tys (by lia))
  have hm2 : m ⊨ memRegion top (round8 (4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) :=
    Satisfies.mono (entails_trans (show _ ⊢ (IbList top (G0.cells32 tys) ∗
      memRegion (top + BitVec.ofNat 64 (4 * tys.length)) (round8 (4 * tys.length) - 4 * tys.length)) ∗
      (IbRoom S base (top + BitVec.ofNat 64 (round8 (4 * tys.length))) lim ∗ (memRegion x 8 ∗ F)) by xent)
      (sepConj_mono_left hlist)) hm
  simp only [IbRoom] at hm2
  exact no_wrap hr htl (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2) (Satisfies.mono (by xent) hm2)

/-- The memory at the suffix, in `pr_ret`'s order: the frame from `r` (the entry's `rsp - 40`: the `cnP` word,
the four saved registers, the return cell), the knot's cells at `x1` / `φ1`, the room at the entry's top, the
parts segment and the PAR segment (`sigPRA.xcells`), the stack below the frame, the caller's rest. -/
def TailMem (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData) (r w5 : BitVec 64) (x1 : KImg T.V)
    (φ1 : Nat) : SepProp :=
  (r ↦₆₄ w5) ∗ ((r + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
    ((r + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    ((r + 40#64) ↦₆₄ ra.toBitVec) ∗
    ((KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb a.rt a.rl ∗
      (a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws) ∗ memRegion a.lo (r.toNat - a.lo.toNat)) ∗ R)

set_option maxHeartbeats 4000000 in
/-- **The tail of `ib_iota_parts_rel`'s region**: from `movq 0(%rsp), %rdi` to the contract's outcome. -/
theorem pr_tail {k : Nat} (hk : XInfixAt IotaPartsRel.code k) (L : EnvLink T.V) (nd ndr nda : Nat)
    (hndr : ndr + 48 ≤ nd) (hnda : nda + 48 ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T ndr).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T nda).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData)
    (hcn32 : a.a.cnP < 2 ^ 32) (hP' : PartsInG a.a.base a.a.ws a.a.pbase a.a.pws a.a.Q' a.a.p' [])
    (hP : PartsIn a.a.base a.a.ws a.a.Q a.a.p a.a.pd) (hb8 : a.a.base.toNat % 8 = 0)
    (hwl : a.a.ws.length ≤ 2 ^ 32)
    (hlive' : ∀ h ∈ a.a.p'.fieldDoms, LiveE a.σ.store h) (hlive : ∀ h ∈ a.a.p.fieldDoms, LiveE a.σ.store h)
    (hpdl : ∀ h ∈ a.a.pd, LiveE a.σ.store h) (hcvl : LiveE a.σ.store a.a.ci.cv.type)
    (hslot : ∃ rb i, RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)
    (hφt : a.φ ≤ fuelTop) (hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    (hneed : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat) (hroom : IbRoomOK a.rb a.rt a.rl)
    (hra : IbRoomAcc a.S a.rt a.rl) (hxa : RdOK a.a.base (8 * a.a.ws.length))
    (harea : StackArea a.lo t.regs.rsp.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (h1 : (a.a.p'.idx == a.a.p.idx) = true) (h2 : (a.a.p'.us == a.a.p.us) = true)
    (h3 : (a.a.p'.params == a.a.p.params) = true) (σ1 : RState)
    (hlvl : (@listLvlEq RState T.I a.a.p'.fieldDoms a.a.p.fieldDoms : AM RState Bool) a.σ = .ok (false, σ1))
    (hfire : a.a.rl.fire = .plain)
    (x1 : KImg T.V) (φ1 : Nat) (hrep1 : KRep T.V a.fe x1 σ1) (hgeo1 : IGeom T a.x x1)
    (hka1 : KAcc T.V a.S a.B x1) (hext1 : a.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ a.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ1.store a.x.img x1.img) (henv1 : x1.env = a.x.env)
    (s2 : MachineData) (r w5 : BitVec 64) (hr : t.regs.rsp.toBitVec = r + 40#64)
    (hsp2 : s2.regs.rsp.toBitVec = r) (hw5 : w5.toNat = a.a.cnP)
    (hbx : s2.regs.rbx.toBitVec.toNat = a.a.Q') (hbp : s2.regs.rbp.toBitVec.toNat = a.a.Q)
    (h12 : s2.regs.r12.toBitVec = a.a.r) (h13 : s2.regs.r13.toBitVec = a.a.rla)
    (h14 : s2.regs.r14.toBitVec = a.S) (h15 : s2.regs.r15.toBitVec = a.B)
    (h14t : s2.regs.r14 = t.regs.r14) (h15t : s2.regs.r15 = t.regs.r15)
    (hdf : s2.df = false) (hkept : Kept t s2) :
    wpS sfx
      (fun s' => Runs (Host.addrOf (k + List.length IotaPartsRel.b0)) s'
        ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t) (2 ^ 66)))
      (fun a_1 s' => Runs a_1 s' ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t)
        (2 ^ 66)))
      s2 (SepProp.Satisfies (TailMem T a R ra t r w5 x1 φ1)) := by
  subst hsp2
  unfold sfx
  have hrs := s2.regs.rsp.toBitVec.isLt
  have hts := t.regs.rsp.toBitVec.isLt
  have hs40 : s2.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have e : t.regs.rsp.toBitVec.toNat = (s2.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [hr, BitVec.toNat_add]; rfl
    lia
  have ht40 : t.regs.rsp.toBitVec - 40#64 = s2.regs.rsp.toBitVec := by rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [ht40] at hsr hsw
  have hal0 : s2.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have harea8 : StackArea a.lo (s2.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 48) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 48 = s2.regs.rsp.toBitVec - 8#64 by rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hst8 : StackAt 0 (s2.regs.rsp.toBitVec - 8#64) :=
    StackArea.guard (slack := 0) harea8 (by have := harea8.1; lia)
  have hs8 : (s2.regs.rsp.toBitVec - 8#64).toNat = s2.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hlo8 : memRegion a.lo (s2.regs.rsp.toBitVec.toNat - a.lo.toNat) =
      memRegion (s2.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion a.lo ((s2.regs.rsp.toBitVec - 8#64).toNat - a.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by lia), hs8]
  have hwf1 : σ1.store.WF := hrep1.1.wf
  have hwfI : (@IndCtx.store RState T.I σ1).WF := by rw [T.store_eq]; exact hwf1
  have hwf2 : σ1.store.WF2 := hrep1.1.wf2
  have hwfI2 : (@IndCtx.store RState T.I σ1).WF2 := by rw [T.store_eq]; exact hwf2
  have hcv1 : LiveE σ1.store a.a.ci.cv.type := LiveE.ext hext1 hcvl
  have hcvI : ((@IndCtx.store RState T.I σ1).viewE? a.a.ci.cv.type).isSome := by rw [T.store_eq]; exact hcv1
  have hsm := @G0.StripModel.stripPis_ok RState T.I σ1 hwfI a.a.cnP a.a.ci.cv.type hcvI
  rw [T.store_eq] at hsm
  have hM0 : (@iotaPartsRelF2 RState T.I a.fe a.a.cnP a.a.ci.cv a.a.rl a.a.p' a.a.p a.a.pd : AM RState Bool) a.σ =
      ((do if ← @paramsAnnEqF2 RState T.I a.fe a.a.cnP a.a.ci.cv a.a.pd then
        @listAnnEqF2 RState T.I a.fe a.a.p'.fieldDoms a.a.p.fieldDoms else pure false) : AM RState Bool) σ1 := by
    rw [ConLecheX86.F2.Prove.F11.Iota.PartsRelM.ipr_all h1 h2 h3, ConLecheX86.F2.Prove.F11.Iota.PartsRelM.lvl_false hlvl, ConLecheX86.F2.Prove.F11.Iota.PartsRelM.iprK_plain hfire]
  have hslot1 : ∃ rb i, RuleSlot (L.img x1.env) a.a.r rb a.a.ci i a.a.rl a.a.rla := by rw [henv1]; exact hslot
  obtain ⟨rbS, iS, hslotS⟩ := hslot1
  have hok : ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK (L.img x1.env) :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK.of_envRep (L.ok a.fe σ1.store x1.img x1.env hrep1.2.2.1)
  have heacc : EnvAcc (L.img x1.env) := L.acc a.S a.B x1.env hka1.2.2.1
  have hrdT4 : RdOK (s2.regs.r12.toBitVec + 16#64) 4 := by rw [h12]; exact type_rd hslotS hok heacc
  obtain ⟨vT, hrdT, hvT, hvT64⟩ := ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.type_off (P := TailMem T a R ra t s2.regs.rsp.toBitVec w5 x1 φ1)
    hslotS (by simp only [TailMem, ConLecheX86.F2.Prove.F7.KCells, L.cells]; xent) hok
  rw [← h12] at hrdT
  have hw64 : 8 * a.a.ws.length ≤ 2 ^ 64 := by lia
  have hRQ' : SegRec a.a.base a.a.ws a.a.Q' 9 := hP'.1
  have hRQ : SegRec a.a.base a.a.ws a.a.Q 9 := hP.1
  have k56 : (s2.regs.rbp.toBitVec + 56#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 56 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hbp (by lia)
  have k64 : (s2.regs.rbp.toBitVec + 64#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 64 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hbp (by lia)
  have k8' : (s2.regs.rbx.toBitVec + 8#64 - a.a.base).toNat = a.a.Q' - a.a.base.toNat + 8 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ' hw64 hbx (by lia)
  have k8 : (s2.regs.rbp.toBitVec + 8#64 - a.a.base).toNat = a.a.Q - a.a.base.toNat + 8 :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off hRQ hw64 hbp (by lia)
  have k0' : (s2.regs.rbx.toBitVec - a.a.base).toNat = a.a.Q' - a.a.base.toNat := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off (off := 0) hRQ' hw64 hbx (by lia)
    rwa [BitVec.add_zero, Nat.add_zero] at this
  have k0 : (s2.regs.rbp.toBitVec - a.a.base).toNat = a.a.Q - a.a.base.toNat := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_off (off := 0) hRQ hw64 hbp (by lia)
    rwa [BitVec.add_zero, Nat.add_zero] at this
  have al56 : (a.a.Q - a.a.base.toNat + 56) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by lia)
  have al64 : (a.a.Q - a.a.base.toNat + 64) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by lia)
  have al8' : (a.a.Q' - a.a.base.toNat + 8) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ' (by lia)
  have al8 : (a.a.Q - a.a.base.toNat + 8) % 8 = 0 := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al hb8 hRQ (by lia)
  have al0' : (a.a.Q' - a.a.base.toNat) % 8 = 0 := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al (off := 0) hb8 hRQ' (by lia); lia
  have al0 : (a.a.Q - a.a.base.toNat) % 8 = 0 := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_al (off := 0) hb8 hRQ (by lia); lia
  have in56 : (a.a.Q - a.a.base.toNat + 56) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by lia)
  have in64 : (a.a.Q - a.a.base.toNat + 64) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by lia)
  have in8' : (a.a.Q' - a.a.base.toNat + 8) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ' (by lia)
  have in8 : (a.a.Q - a.a.base.toNat + 8) / 8 < a.a.ws.length := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in hRQ (by lia)
  have in0' : (a.a.Q' - a.a.base.toNat) / 8 < a.a.ws.length := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in (off := 0) hRQ' (by lia); lia
  have in0 : (a.a.Q - a.a.base.toNat) / 8 < a.a.ws.length := by
    have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_in (off := 0) hRQ (by lia); lia
  have rd56 : RdOK (s2.regs.rbp.toBitVec + 56#64) 8 := RdOK.within hxa (by rw [k56]; lia)
  have rd64 : RdOK (s2.regs.rbp.toBitVec + 64#64) 8 := RdOK.within hxa (by rw [k64]; lia)
  have rd8' : RdOK (s2.regs.rbx.toBitVec + 8#64) 8 := RdOK.within hxa (by rw [k8']; lia)
  have rd8 : RdOK (s2.regs.rbp.toBitVec + 8#64) 8 := RdOK.within hxa (by rw [k8]; lia)
  have rd0' : RdOK s2.regs.rbx.toBitVec 8 := RdOK.within hxa (by rw [k0']; lia)
  have rd0 : RdOK s2.regs.rbp.toBitVec 8 := RdOK.within hxa (by rw [k0]; lia)
  have vPD : (a.a.ws.getD ((s2.regs.rbp.toBitVec + 56#64 - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws (a.a.Q + 56) := by
    rw [k56]; exact ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by lia)
  have vNPD : (a.a.ws.getD ((s2.regs.rbp.toBitVec + 64#64 - a.a.base).toNat / 8) 0#64).toNat = a.a.pd.length := by
    rw [k64, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by lia)]; exact hP.2.2.2.2.2.2.2.2.1
  have vF' : (a.a.ws.getD ((s2.regs.rbx.toBitVec - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws a.a.Q' := by
    rw [k0']; have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val (off := 0) hb8 hRQ' (by lia); simpa using this
  have vF : (a.a.ws.getD ((s2.regs.rbp.toBitVec - a.a.base).toNat / 8) 0#64).toNat =
      segW a.a.base a.a.ws a.a.Q := by
    rw [k0]; have := ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val (off := 0) hb8 hRQ (by lia); simpa using this
  have vN' : (a.a.ws.getD ((s2.regs.rbx.toBitVec + 8#64 - a.a.base).toNat / 8) 0#64).toNat =
      a.a.p'.fieldDoms.length := by
    rw [k8', ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ' (by lia)]; exact hP'.2.1
  have vN : (a.a.ws.getD ((s2.regs.rbp.toBitVec + 8#64 - a.a.base).toNat / 8) 0#64).toNat =
      a.a.p.fieldDoms.length := by
    rw [k8, ConLecheX86.F2.Prove.F11.Iota.PartsRelRec.rec_val hb8 hRQ (by lia)]; exact hP.2.1
  have hofn : BitVec.ofNat 64 a.rt.toNat = a.rt := by simp
  have hlo40 : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  simp only [TailMem, ConLecheX86.F2.Prove.F7.KCells, StoreCells2] at hrdT ⊢
  xrun hk
  xcallHe hsp with (⟨σ1, x1.img, a.rb, a.rt, a.rl⟩ : ConLecheX86.F2.Prove.F11.G0.LArgs RState) (frame := F1)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.LCells, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero]
    rw [h15, h14, hlo8]
    xent
  case hal => exact hal0
  case hdf => exact hdf
  case hargs =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨⟨hwfI2, by rw [T.store_eq]; exact hrep1.1.arena⟩, by rw [hvT64]; exact hcvI, hroom⟩
  case hacc =>
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    exact ⟨by rw [h15]; exact hka1.1.2.1, by rw [h14]; exact hra⟩
  case hstk => exact hst8
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
    · rw [F7.callEntry_r14]; exact h14t
    · rw [F7.callEntry_r15]; exact h15t
  case hret =>
    intro s3 hres3
    simp only [ConLecheX86.F2.Prove.F11.G0.stripPisC, ConLecheX86.F2.Prove.F11.G0.stripListC, ConLecheX86.F2.Prove.F11.G0.Arena, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
      Reg64s.set64, memRegion_zero, emp_sepConj] at hres3 ⊢
    obtain ⟨r0, hr0, hrax3, hrdx3⟩ := hres3
    simp only [hw5, hvT64, hsm, Except.ok.injEq, Prod.mk.injEq] at hr0
    obtain ⟨hr0, -⟩ := hr0
    subst hr0
    refine wpS_ex2 (fun r' => ?_)
    refine wpS_sat_pure (by xent) (fun hr' => ?_)
    simp only [hw5, hvT64, hsm, Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨hr'', -⟩ := hr'
    subst hr''
    rw [h14, h15]
    cases hsp' : G0.StripModel.stripP σ1.store 7 a.a.cnP a.a.ci.cv.type with
    | none =>
      have hrax0 : s3.regs.rax.toBitVec = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [hrax3, hsp']; rfl
      have hnone : (@stripPis RState T.I a.a.cnP a.a.ci.cv.type : AM RState _) σ1 = .ok (none, σ1) := by
        rw [hsm, hsp']
      simp only [G0.StripOut]
      xstep 2
      all_goals bv_pruneK
      xrun hk
      xend
      refine pr_ret T s2.regs.rsp.toBitVec false σ1 x1 φ1 a.rt hr (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
        (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, by first | rfl | exact h14t, by first | rfl | exact h15t⟩
        (by first | exact hkept | assumption) hlo40 (hM0.trans (if_false_run (ConLecheX86.F2.Prove.F11.Iota.PartsRelM.pae_none hnone)))
        (by first | rfl | simp) hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk (Nat.le_refl _) hroom henv1
        (w1 := t.regs.rbx.toBitVec) (w2 := t.regs.rbp.toBitVec) (w3 := t.regs.r12.toBitVec)
        (w4 := t.regs.r13.toBitVec) (w5 := w5) ?_
      rw [Nat.sub_self, memRegion_zero, emp_sepConj, hlo8]
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xsep hm
    | some p =>
      obtain ⟨tys, leaf⟩ := p
      have hrdx' : s3.regs.rdx.toBitVec = a.rt := hrdx3 (by rw [hsp']; rfl)
      obtain ⟨htyl, hleafl, htysl⟩ := ConLecheX86.F2.Prove.F11.Iota.PartsRelM.stripP_facts hwf2 a.a.cnP a.a.ci.cv.type hcv1 hsp'
      obtain ⟨vl, hvl⟩ := Option.isSome_iff_exists.mp hleafl
      obtain ⟨-, -, hl1, -, hl32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hrep1.1 hvl
      have hrax' : s3.regs.rax.toBitVec = BitVec.ofNat 64 leaf := by
        apply BitVec.eq_of_toNat_eq; rw [hrax3, hsp']; simp only [G0.bodyOr0, BitVec.toNat_ofNat]; lia
      have hraxnz : s3.regs.rax.toBitVec ≠ 0#64 := by
        rw [hrax']; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; lia
      have hsome : (@stripPis RState T.I a.a.cnP a.a.ci.cv.type : AM RState _) σ1 = .ok (some (tys, leaf), σ1) := by
        rw [hsm, hsp']
      have hlt32 : ∀ h ∈ tys, h < 2 ^ 32 := fun d hd => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (htysl d hd)
        exact (ConLecheX86.F2.Prove.F5.Spine.live_facts hrep1.1 hv).2.2.2.2
      have h4 : 4 * tys.length ≤ round8 (4 * tys.length) := by unfold round8; lia
      simp only [G0.StripOut, G0.IbOut]
      refine wpS_sat_pure (by xent) (fun hroom2 => ?_)
      refine wpS_of_sat (φ := a.rt.toNat + round8 (4 * tys.length) < 2 ^ 64) (fun m hm => ?_) (fun hnw => ?_)
      · exact strip_nowrap (by lia) hroom.le2 (Satisfies.mono (by xent) hm)
      have hrt2 := top_toNat a.rt _ hnw
      have hb4 : 4 * tys.length ≤ 2 ^ 64 := by lia
      xnorm
      refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbp.toBitVec + 64#64) (by xent) rfl
        (by rw [k64]; exact al64) (by rw [k64]; exact in64)) (fun g64 => ?_)
      refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbp.toBitVec + 56#64) (by xent) rfl
        (by rw [k56]; exact al56) (by rw [k56]; exact in56)) (fun g56 => ?_)
      xrun hk
      refine F2.Prove.F11.wpS_callKW T (F := ?F2) (by xtgt) hlaR
        (⟨a.S, a.B, a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)), a.rl,
          ⟨a.a.base, a.a.ws, a.rt.toNat, segW a.a.base a.a.ws (a.a.Q + 56), tys, a.a.pd⟩⟩ : IArgs T LL)
        ?mem1 ?r14a ?r15a ?regs1 ?rep1 ?top1 ?lo1 ?need1 ?room1 ?w1 ?acc1 ?racc1 ?xacc1 ?area1 ?al1 ?df1 ?ret1 ?end1
      case mem1 =>
        simp only [IAt, sigLLR, ConLecheX86.F2.Prove.F7.KCells, StoreCells2, hofn, afterCall, Reg64s.get64, Reg64s.set64, MachineData.noMem]
        rw [hlo8]
        xent
      case r14a => exact h14
      case r15a => exact h15
      case regs1 =>
        simp only [sigLLR, ConLecheX86.F2.Prove.F11.Iota.LL.regsR, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine ⟨⟨?_, ?_, vPD, vNPD, ⟨by lia, hlt32⟩, hP.2.2.2.2.2.2.2.2.2, htysl,
          fun h hh => LiveE.ext hext1 (hpdl h hh)⟩, hb8, hw64⟩
        · rw [hrdx']
        · rw [hw5, htyl]
      case rep1 => exact hrep1
      case top1 => exact Nat.le_trans hφ1 hφt
      case lo1 => exact hlim
      case need1 => simp only [sigLLR, afterCall]; lia
      case room1 => exact hroom2.toIbRoomOK
      case w1 => trivial
      case acc1 => exact hka1
      case racc1 => exact hra.mono (by rw [hrt2]; lia) hroom2.le2
      case xacc1 =>
        refine ⟨?_, hxa⟩
        rw [hofn]
        have hle : a.rt.toNat + round8 (4 * tys.length) ≤ a.rl.toNat := by
          have := hroom2.le2; rw [hrt2] at this; exact this
        have hsub : 4 * tys.length ≤ a.rl.toNat - a.rt.toNat := by lia
        exact RdOK.within_wr hra.2.2.2 (by rw [BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact hsub)
      case area1 => exact harea8
      case al1 => exact hal0
      case df1 => rfl
      case end1 =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
        · rw [F7.callEntry_r14]; exact h14t
        · rw [F7.callEntry_r15]; exact h15t
      case ret1 =>
        intro s4 v1 σ2 x2 φ2 rt3 hm1 hres1 hrep2 hgeo2 hka2 hext2 hφ2 hext2_pk hrt3 hroom3 henv2
        have hrax1 : s4.regs.rax.toBitVec.toNat = v1.toNat := hres1
        simp only [IAt, sigLLR, hofn]
        refine wpS_sat_pure (by xent) (fun hrt3e => ?_)
        subst hrt3e
        have hG2 : IGeom T a.x x2 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo1 hgeo2
        have hX2 : a.σ.store.Ext σ2.store := hext1.trans hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        have hΦ2 : φ2 ≤ a.φ := Nat.le_trans hφ2 hφ1
        have hE2 : x2.env = a.x.env := henv2.trans henv1
        xnorm
        refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbp.toBitVec + 8#64) (by xent) rfl
          (by rw [k8]; exact al8) (by rw [k8]; exact in8)) (fun g4 => ?_)
        refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbp.toBitVec) (by xent) rfl
          (by rw [k0]; exact al0) (by rw [k0]; exact in0)) (fun g3 => ?_)
        refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbx.toBitVec + 8#64) (by xent) rfl
          (by rw [k8']; exact al8') (by rw [k8']; exact in8')) (fun g2 => ?_)
        refine wpS_rd (X86WP.Heap.MemRd.of_words64_in (a := a.a.base) (ws := a.a.ws) (ea := s2.regs.rbx.toBitVec) (by xent) rfl
          (by rw [k0']; exact al0') (by rw [k0']; exact in0')) (fun g1 => ?_)
        xrun hk
        ·
          rename_i hz
          have hv : v1 = true := resB_true hrax1 (by assumption)
          subst hv
          refine F2.Prove.F11.wpS_callKW T (F := ?F3) (by xtgt) hla
            (⟨a.S, a.B, a.fe, x2, σ2, φ2, a.lo, a.lim, a.rb, a.rt + BitVec.ofNat 64 (round8 (4 * tys.length)),
              a.rl, ⟨a.a.base, a.a.ws, segW a.a.base a.a.ws a.a.Q', segW a.a.base a.a.ws a.a.Q, a.a.p'.fieldDoms,
                a.a.p.fieldDoms⟩⟩ : IArgs T LL)
            ?mem2 ?r14b ?r15b ?regs2 ?rep2 ?top2 ?lo2 ?need2 ?room2 ?w2 ?acc2 ?racc2 ?xacc2 ?area2 ?al2 ?df2 ?ret2
            ?end2
          case mem2 =>
            simp only [IAt, sigLLA, afterCall, Reg64s.get64, Reg64s.set64, MachineData.noMem]
            xent
          case r14b => exact h14
          case r15b => exact h15
          case regs2 =>
            simp only [sigLLA, LL.regsA, LL.regs, callEntry, afterCall, MachineData.noMem, Reg64s.get64,
              Reg64s.set64]
            exact ⟨⟨vF', vN', vF, vN, hP'.2.2.1, hP.2.2.1, fun h hh => LiveE.ext hX2 (hlive' h hh),
              fun h hh => LiveE.ext hX2 (hlive h hh)⟩, hb8, hw64⟩
          case rep2 => exact hrep2
          case top2 => exact Nat.le_trans hΦ2 hφt
          case lo2 => exact hlim
          case need2 => simp only [sigLLA, afterCall]; lia
          case room2 => exact hroom3
          case w2 => trivial
          case acc2 => exact hka2
          case racc2 => exact hra.mono (by rw [hrt2]; lia) hroom2.le2
          case xacc2 => exact hxa
          case area2 => exact harea8
          case al2 => exact hal0
          case df2 => rfl
          case end2 =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept (end_any' hm' (by xent))))
            · rw [F7.callEntry_r14]; exact h14t
            · rw [F7.callEntry_r15]; exact h15t
          case ret2 =>
            intro s5 v2 σ3 x3 φ3 rt4 hm2 hres2 hrep3 hgeo3 hka3 hext3 hφ3 hext3_pk hrt4 hroom4 henv3
            have hrax2 : s5.regs.rax.toBitVec.toNat = v2.toNat := hres2
            simp only [IAt, sigLLA]
            refine wpS_sat_pure (by xent) (fun hrt4e => ?_)
            subst hrt4e
            xrun hk
            xend
            refine pr_ret T s2.regs.rsp.toBitVec v2 σ3 x3 φ3 (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length))) hr
              (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf)
              ⟨rfl, rfl, rfl, rfl, by first | rfl | exact h14t, by first | rfl | exact h15t⟩
              (by first | exact hkept | assumption) hlo40
              ((hM0.trans (if_true_run (by rw [ConLecheX86.F2.Prove.F11.Iota.PartsRelM.pae_some hsome]; exact hm1))).trans hm2)
              (by first | exact hrax2 | simpa [afterCall] using hrax2) hrep3 (ConLecheX86.F2.Prove.F11.IGeom.trans T hG2 hgeo3) hka3
              (hX2.trans hext3) (Nat.le_trans hφ3 hΦ2) (ConLecheX86.F2.Prove.F7.KPadsKept.trans hX2 hext3 hX2_pk hext3_pk) (by rw [hrt2]; lia) hroom4 (henv3.trans hE2)
              (w1 := t.regs.rbx.toBitVec) (w2 := t.regs.rbp.toBitVec) (w3 := t.regs.r12.toBitVec)
              (w4 := t.regs.r13.toBitVec) (w5 := w5) ?_
            rw [region_list a.rt tys.length hnw]
            exact Satisfies.mono (ent_via (by xent) (ibl_region a.rt tys hb4) (by xent)) hm
        ·
          rename_i hz
          have hv : v1 = false := resB_false hrax1 (by assumption)
          subst hv
          xend
          refine pr_ret T s2.regs.rsp.toBitVec false σ2 x2 φ2 (a.rt + BitVec.ofNat 64 (round8 (4 * tys.length))) hr
            (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by first | rfl | exact hdf)
            ⟨rfl, rfl, rfl, rfl, by first | rfl | exact h14t, by first | rfl | exact h15t⟩
            (by first | exact hkept | assumption) hlo40
            (hM0.trans (if_false_run (by rw [ConLecheX86.F2.Prove.F11.Iota.PartsRelM.pae_some hsome]; exact hm1)))
            (by first | rfl | simp) hrep2 hG2 hka2 hX2 hΦ2 hX2_pk (by rw [hrt2]; lia) hroom3 hE2
            (w1 := t.regs.rbx.toBitVec) (w2 := t.regs.rbp.toBitVec) (w3 := t.regs.r12.toBitVec)
            (w4 := t.regs.r13.toBitVec) (w5 := w5) ?_
          rw [region_list a.rt tys.length hnw]
          exact Satisfies.mono (ent_via (by xent) (ibl_region a.rt tys hb4) (by xent)) hm

/-- The fire word of the rule (byte 12 of the rule record, `cmpl $0, 12(%r13)`) may be read: it lies in the
rule's area, which `EnvAcc` makes writable. -/
theorem fire_rd {e : EnvImg} {r rb rla : BitVec 64} {ci : CInfoH} {i : Nat} {rl : RecRuleH}
    (h : RuleSlot e r rb ci i rl rla) (hok : ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK e) (hacc : EnvAcc e) :
    RdOK (rla + 12#64) 4 := by
  obtain ⟨ws, lim, o, rr, harea, -, -, hrla, hrule⟩ := ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.ruleSlot_at h
  obtain ⟨hlim, hwrap⟩ := hok.at_area harea
  have hrr : rr + 2 ≤ lim := hrule.1
  have hw : WrOK rb (8 * ws.length) := by
    rcases harea with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> subst h1 <;> subst h2
    · exact hacc.1
    · exact hacc.2.2.2
  refine RdOK.within_wr hw ?_
  have e1 : rla + 12#64 - rb = BitVec.ofNat 64 (8 * rr) + 12#64 := by rw [hrla]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  lia

/-- The fire test and the suffix: the last 20 instructions of `IotaPartsRel.b0`. -/
def fsfx : Program := ⸨prog|
  cmpl $0, 12(%r13)
  jne ib_iota_parts_rel__no
  movq 0(%rsp), %rdi
  movl 16(%r12), %esi
  callq ib_strip_pis
  testq %rax, %rax
  je ib_iota_parts_rel__no
  movq %rdx, %rdi
  movq 0(%rsp), %rsi
  movq 56(%rbp), %rdx
  movq 64(%rbp), %rcx
  callq ib_list_ann_eq
  testl %eax, %eax
  je ib_iota_parts_rel__no
  movq 0(%rbx), %rdi
  movq 8(%rbx), %rsi
  movq 0(%rbp), %rdx
  movq 8(%rbp), %rcx
  callq ib_list_ann_eq
  jmp ib_iota_parts_rel__ret⸩

set_option maxHeartbeats 4000000 in
theorem pr_fire {k : Nat} (hk : XInfixAt IotaPartsRel.code k) (L : EnvLink T.V) (nd ndr nda : Nat)
    (hndr : ndr + 48 ≤ nd) (hnda : nda + 48 ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T ndr).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T nda).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData)
    (hcn32 : a.a.cnP < 2 ^ 32) (hP' : PartsInG a.a.base a.a.ws a.a.pbase a.a.pws a.a.Q' a.a.p' [])
    (hP : PartsIn a.a.base a.a.ws a.a.Q a.a.p a.a.pd) (hb8 : a.a.base.toNat % 8 = 0)
    (hwl : a.a.ws.length ≤ 2 ^ 32)
    (hlive' : ∀ h ∈ a.a.p'.fieldDoms, LiveE a.σ.store h) (hlive : ∀ h ∈ a.a.p.fieldDoms, LiveE a.σ.store h)
    (hpdl : ∀ h ∈ a.a.pd, LiveE a.σ.store h) (hcvl : LiveE a.σ.store a.a.ci.cv.type)
    (hslot : ∃ rb i, RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)
    (hφt : a.φ ≤ fuelTop) (hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    (hneed : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat) (hroom : IbRoomOK a.rb a.rt a.rl)
    (hra : IbRoomAcc a.S a.rt a.rl) (hxa : RdOK a.a.base (8 * a.a.ws.length))
    (harea : StackArea a.lo t.regs.rsp.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (h1 : (a.a.p'.idx == a.a.p.idx) = true) (h2 : (a.a.p'.us == a.a.p.us) = true)
    (h3 : (a.a.p'.params == a.a.p.params) = true) (σ1 : RState)
    (hlvl : (@listLvlEq RState T.I a.a.p'.fieldDoms a.a.p.fieldDoms : AM RState Bool) a.σ = .ok (false, σ1))
    (x1 : KImg T.V) (φ1 : Nat) (hrep1 : KRep T.V a.fe x1 σ1) (hgeo1 : IGeom T a.x x1)
    (hka1 : KAcc T.V a.S a.B x1) (hext1 : a.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ a.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ1.store a.x.img x1.img) (henv1 : x1.env = a.x.env)
    (s2 : MachineData) (r w5 : BitVec 64) (hr : t.regs.rsp.toBitVec = r + 40#64)
    (hsp2 : s2.regs.rsp.toBitVec = r) (hw5 : w5.toNat = a.a.cnP)
    (hbx : s2.regs.rbx.toBitVec.toNat = a.a.Q') (hbp : s2.regs.rbp.toBitVec.toNat = a.a.Q)
    (h12 : s2.regs.r12.toBitVec = a.a.r) (h13 : s2.regs.r13.toBitVec = a.a.rla)
    (h14 : s2.regs.r14.toBitVec = a.S) (h15 : s2.regs.r15.toBitVec = a.B)
    (h14t : s2.regs.r14 = t.regs.r14) (h15t : s2.regs.r15 = t.regs.r15)
    (hdf : s2.df = false) (hkept : Kept t s2) :
    wpS fsfx
      (fun s' => Runs (Host.addrOf (k + List.length IotaPartsRel.b0)) s'
        ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t) (2 ^ 66)))
      (fun a_1 s' => Runs a_1 s' ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t)
        (2 ^ 66)))
      s2 (SepProp.Satisfies (TailMem T a R ra t r w5 x1 φ1)) := by
  have hslot1 : ∃ rb i, RuleSlot (L.img x1.env) a.a.r rb a.a.ci i a.a.rl a.a.rla := by rw [henv1]; exact hslot
  obtain ⟨rbS, iS, hslotS⟩ := hslot1
  have hok : ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK (L.img x1.env) :=
    ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.AreaOK.of_envRep (L.ok a.fe σ1.store x1.img x1.env hrep1.2.2.1)
  have heacc : EnvAcc (L.img x1.env) := L.acc a.S a.B x1.env hka1.2.2.1
  have hrdF4 : RdOK (s2.regs.r13.toBitVec + 12#64) 4 := by rw [h13]; exact fire_rd hslotS hok heacc
  obtain ⟨vF, hrdF, hvF⟩ := ConLecheX86.F2.Prove.F11.Iota.PartsRelSlot.fire_off (P := TailMem T a R ra t r w5 x1 φ1)
    hslotS (by simp only [TailMem, ConLecheX86.F2.Prove.F7.KCells, L.cells]; xent) hok
  rw [← h13] at hrdF
  have hlo40 : a.lo.toNat + 40 ≤ t.regs.rsp.toBitVec.toNat := by lia
  subst hsp2
  have hrs := s2.regs.rsp.toBitVec.isLt
  have hts := t.regs.rsp.toBitVec.isLt
  have hs40 : s2.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have e : t.regs.rsp.toBitVec.toNat = (s2.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [hr, BitVec.toNat_add]; rfl
    lia
  have ht40 : t.regs.rsp.toBitVec - 40#64 = s2.regs.rsp.toBitVec := by rw [hr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [ht40] at hsr hsw
  unfold fsfx
  xrun hk
  case h.hf =>
    have hz : vF = 0#32 := by assumption
    exact pr_tail T hk L nd ndr nda hndr hnda hsp hlaR hla a R ra t
      hcn32 hP' hP hb8 hwl hlive' hlive hpdl hcvl hslot hφt hlim hneed hroom hra hxa harea hal
      h1 h2 h3 σ1 hlvl (hvF.mp hz) x1 φ1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk henv1
      { s2 with status := Flags.sub vF 0#32 } s2.regs.rsp.toBitVec w5 hr rfl hw5 hbx hbp h12 h13 h14 h15
      h14t h15t hdf hkept
  case ht.h.h =>
    have hb : (vF == 0#32) = false := by assumption
    have hne : a.a.rl.fire ≠ .plain := fun hp => by
      have h0 := hvF.mpr hp
      rw [h0] at hb
      exact absurd hb (by decide)
    simp only [TailMem]
    xrun hk
    xend
    refine ConLecheX86.F2.Prove.F11.Iota.PR243.no_fire_ret T s2.regs.rsp.toBitVec σ1 x1 φ1 a.rt hr (by first | rfl | ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
      (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, by first | rfl | exact h14t, by first | rfl | exact h15t⟩
      (by first | exact hkept | assumption) hlo40 h1 h2 h3 hlvl hne (by first | rfl | simp)
      hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk (Nat.le_refl _) hroom henv1
      (w1 := t.regs.rbx.toBitVec) (w2 := t.regs.rbp.toBitVec) (w3 := t.regs.r12.toBitVec)
      (w4 := t.regs.r13.toBitVec) (w5 := w5) ?_
    rw [Nat.sub_self, memRegion_zero, emp_sepConj]
    xsep hm

omit [XHost] in
theorem tl_a8 (x : BitVec 64) : x - 40#64 + 8#64 = x - 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem tl_a16 (x : BitVec 64) : x - 40#64 + 16#64 = x - 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem tl_a24 (x : BitVec 64) : x - 40#64 + 24#64 = x - 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem tl_a32 (x : BitVec 64) : x - 40#64 + 32#64 = x - 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
omit [XHost] in
theorem tl_a40 (x : BitVec 64) : x - 40#64 + 40#64 = x := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem pr_fire_flat {k : Nat} (hk : XInfixAt IotaPartsRel.code k) (L : EnvLink T.V) (nd ndr nda : Nat)
    (hndr : ndr + 48 ≤ nd) (hnda : nda + 48 ≤ nd)
    (hsp : (@ConLecheX86.F2.Prove.F11.G0.stripPisC _ RState T.I).Meets 0 (Kraken.Labels.label! "ib_strip_pis"))
    (hlaR : (listAnnEqCR T ndr).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (hla : (listAnnEqCA T nda).Meets 0 (Kraken.Labels.label! "ib_list_ann_eq"))
    (a : IArgs T PR) (R : SepProp) (ra : Int64) (t : MachineData)
    (hcn32 : a.a.cnP < 2 ^ 32) (hP' : PartsInG a.a.base a.a.ws a.a.pbase a.a.pws a.a.Q' a.a.p' [])
    (hP : PartsIn a.a.base a.a.ws a.a.Q a.a.p a.a.pd) (hb8 : a.a.base.toNat % 8 = 0)
    (hwl : a.a.ws.length ≤ 2 ^ 32)
    (hlive' : ∀ h ∈ a.a.p'.fieldDoms, LiveE a.σ.store h) (hlive : ∀ h ∈ a.a.p.fieldDoms, LiveE a.σ.store h)
    (hpdl : ∀ h ∈ a.a.pd, LiveE a.σ.store h) (hcvl : LiveE a.σ.store a.a.ci.cv.type)
    (hslot : ∃ rb i, RuleSlot (L.img a.x.env) a.a.r rb a.a.ci i a.a.rl a.a.rla)
    (hφt : a.φ ≤ fuelTop) (hlim : a.lo.toNat + cStackSlack ≤ a.lim.toNat)
    (hneed : a.lo.toNat + (48 + nd) ≤ t.regs.rsp.toBitVec.toNat) (hroom : IbRoomOK a.rb a.rt a.rl)
    (hra : IbRoomAcc a.S a.rt a.rl) (hxa : RdOK a.a.base (8 * a.a.ws.length))
    (harea : StackArea a.lo t.regs.rsp.toBitVec) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (h1 : (a.a.p'.idx == a.a.p.idx) = true) (h2 : (a.a.p'.us == a.a.p.us) = true)
    (h3 : (a.a.p'.params == a.a.p.params) = true) (σ1 : RState)
    (hlvl : (@listLvlEq RState T.I a.a.p'.fieldDoms a.a.p.fieldDoms : AM RState Bool) a.σ = .ok (false, σ1))
    (x1 : KImg T.V) (φ1 : Nat) (hrep1 : KRep T.V a.fe x1 σ1) (hgeo1 : IGeom T a.x x1)
    (hka1 : KAcc T.V a.S a.B x1) (hext1 : a.σ.store.Ext σ1.store) (hφ1 : φ1 ≤ a.φ) (hext1_pk : ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ1.store a.x.img x1.img) (henv1 : x1.env = a.x.env)
    (s0 s2 : MachineData) (hsv : Kraken.X64.SysV.SavedRegs t s0)
    (hr : t.regs.rsp.toBitVec = s0.regs.rsp.toBitVec)
    (hsp2 : s2.regs.rsp.toBitVec = s0.regs.rsp.toBitVec - 40#64) (hw5 : s0.regs.r8.toBitVec.toNat = a.a.cnP)
    (hbx : s2.regs.rbx.toBitVec.toNat = a.a.Q') (hbp : s2.regs.rbp.toBitVec.toNat = a.a.Q)
    (h12 : s2.regs.r12.toBitVec = a.a.r) (h13 : s2.regs.r13.toBitVec = a.a.rla)
    (h14 : s2.regs.r14.toBitVec = a.S) (h15 : s2.regs.r15.toBitVec = a.B)
    (h14t : s2.regs.r14 = t.regs.r14) (h15t : s2.regs.r15 = t.regs.r15)
    (hdf : s2.df = false) (hkept : Kept t s2) :
    wpS fsfx
      (fun s' => Runs (Host.addrOf (k + List.length IotaPartsRel.b0)) s'
        ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t) (2 ^ 66)))
      (fun a_1 s' => Runs a_1 s' ((cuts T L nd a R ra t).Tgt ((iotaPartsRelCA T L nd).Outcome 0 a R ra t)
        (2 ^ 66)))
      s2 (SepProp.Satisfies (KCells T.V a.S a.B x1 ∗ KnotWords a.S a.lim φ1 false ∗ IbRoom a.S a.rb a.rt a.rl ∗
        (a.a.base ↦₆₄* a.a.ws) ∗ (a.a.pbase ↦₆₄* a.a.pws) ∗
        memRegion a.lo ((s0.regs.rsp.toBitVec - 40#64).toNat - a.lo.toNat) ∗
        ((s0.regs.rsp.toBitVec - 40#64) ↦₆₄ s0.regs.r8.toBitVec) ∗
        ((s0.regs.rsp.toBitVec - 32#64) ↦₆₄ s0.regs.r13.toBitVec) ∗
        ((s0.regs.rsp.toBitVec - 24#64) ↦₆₄ s0.regs.r12.toBitVec) ∗
        ((s0.regs.rsp.toBitVec - 16#64) ↦₆₄ s0.regs.rbp.toBitVec) ∗
        ((s0.regs.rsp.toBitVec - 8#64) ↦₆₄ s0.regs.rbx.toBitVec) ∗
        (s0.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ R)) := by
  refine wpS_sat_ent ?_ (pr_fire T hk L nd ndr nda hndr hnda hsp hlaR hla a R ra t
    hcn32 hP' hP hb8 hwl hlive' hlive hpdl hcvl hslot hφt hlim hneed hroom hra hxa harea hal
    h1 h2 h3 σ1 hlvl x1 φ1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk henv1
    s2 (s0.regs.rsp.toBitVec - 40#64) s0.regs.r8.toBitVec (by rw [hr, tl_a40]) hsp2 hw5
    hbx hbp h12 h13 h14 h15 h14t h15t hdf hkept)
  simp only [TailMem, tl_a8, tl_a16, tl_a24, tl_a32, tl_a40]
  rw [← hsv.1, ← hsv.2.1, ← hsv.2.2.1, ← hsv.2.2.2.1]
  xent

end ConLecheX86.F2.Prove.F11.Iota.PartsRelTail
