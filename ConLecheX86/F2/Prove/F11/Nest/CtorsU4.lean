import ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
import ConLecheX86.F2.Prove.F11.Nest.CtorsCs
import ConLecheX86.Prove.F11.Nest.CtorsResLemmas
import X86WP.Loop.Tactic
import ConLecheX86.F2.Compose.Bridge.KeptLbv
import ConLecheX86.F2.Compose.Bridge.KeptDefs
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.Leaf.CloseTele
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleModel
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.PosFileCode
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestState.Contracts
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Code
import ConLecheX86.F2.Prove.F7.Infer.EntryModel
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ModelRel
import ConLecheX86.F2.Prove.Kept.PmGet
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Kept.XGet
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind
open ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.F11.Nest.CtorsU4
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest

open ConLecheX86.F2.Prove.F11.Nest.CtorsCuts
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Nest
open ConLecheX86.F2.Prove.F11.Nest.PosFileCode (fnIbNestCtors)
open ConLecheX86.Prove.F11.Nest.CtorsResL (words32_cellB)
open ConLecheX86.F2.Compose.Bridge.Kept (KeptKRel KeptLbv)
open ConLecheX86.Prove.F5.Read (LbvImg lbvWords)

/-! ## The model -/

section Model

variable {σ : Type} [IndCtx σ]

/-- One step of `anyM` under a bind, the head answering `false` (the copy of `CtorsRes.anyM_bind_false`). -/
theorem anyM_bind_false' {β : Type} {f : Nat → AM σ Bool} {b : Nat} {rest : List Nat}
    {k : Bool → AM σ β} {s s' : σ} (hf : f b s = .ok (false, s')) :
    (List.anyM f (b :: rest) >>= k) s = (List.anyM f rest >>= k) s' := by
  simp only [List.anyM, bind, StateT.bind, hf]
  rfl

/-- The `U4` test at `j = nF`: no field left, `false`. -/
theorem u4Rest_self (ks : List NestFieldKind) (closed : Handle) (nF : Nat) :
    (u4Rest ks closed nF nF : AM σ Bool) = Pure.pure false := by
  unfold u4Rest
  rw [Nat.sub_self]
  rfl

/-- **One field of the `U4` test answering `false`**: the test goes on from the next field. -/
theorem u4Rest_step {β : Type} (ks : List NestFieldKind) (closed : Handle) (nF j : Nat) (hj : j < nF)
    (k : Bool → AM σ β) (s s' : σ) (hf : (u4f ks closed j : AM σ Bool) s = .ok (false, s')) :
    (u4Rest ks closed nF j >>= k) s = (u4Rest ks closed nF (j + 1) >>= k) s' := by
  unfold u4Rest
  obtain ⟨m, hm⟩ : ∃ m, nF - j = m + 1 := ⟨nF - j - 1, by omega⟩
  rw [hm, show nF - (j + 1) = m by omega, List.range'_succ]
  exact anyM_bind_false' hf

/-- An ordinary field answers `false` without a call. -/
theorem u4f_ord (ks : List NestFieldKind) (closed : Handle) (j : Nat) (hk : ks[j]? = some .ordinary) (s : σ) :
    (u4f ks closed j : AM σ Bool) s = .ok (false, s) := by
  unfold u4f
  rw [hk, if_pos (by first | rfl | decide)]
  rfl

/-- Any other field asks `structUsedLater closed 0 j`. -/
theorem u4f_call (ks : List NestFieldKind) (closed : Handle) (j : Nat) (k : NestFieldKind)
    (hk : ks[j]? = some k) (hne : k ≠ .ordinary) :
    (u4f ks closed j : AM σ Bool) = structUsedLater closed 0 j := by
  unfold u4f
  have hb : ((some k).map (· == NestFieldKind.ordinary)).getD true = false := by
    show (k == NestFieldKind.ordinary) = false
    simpa using hne
  rw [hk, if_neg (by rw [hb]; decide)]

end Model

/-- **The kind code is `0` exactly for an ordinary field** (`1 + 256 t`, `2 + 256 t`, `3`, `4`, `260` are not `0`
modulo `2 ^ 32`). -/
theorem nk_zero_iff (k : NestFieldKind) : BitVec.ofNat 32 (nkCode k) = 0#32 ↔ k = .ordinary := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    cases k with
    | ordinary => rfl
    | recursive t => simp only [nkCode] at h'; omega
    | reflexive t => simp only [nkCode] at h'; omega
    | inProgress => simp [nkCode] at h'
    | nested r => cases r <;> simp [nkCode] at h'
  · rintro rfl
    rfl

/-- The kinds array's word `j`. -/
theorem kw_at (ks : List NestFieldKind) (j : Nat) (hj : j < ks.length) :
    (ks.map (fun k => BitVec.ofNat 32 (nkCode k))).getD j 0#32 = BitVec.ofNat 32 (nkCode ks[j]) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

variable [XHost] (T : TierI)

/-! ## `ib_struct_used_later` with the stack area in one piece -/

/-- Opening an existential of the precondition. -/
theorem wpS_sepExists {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : α → SepProp} (h : ∀ x, wpS p Q E s (P x).Satisfies) :
    wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A pure fact of the precondition. -/
theorem wpS_pureL {φ : Prop} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} (h : φ → wpS p Q E s P.Satisfies) : wpS p Q E s (⌜φ⌝ ∗ P).Satisfies := by
  intro m ⟨hh, hp, hk⟩
  rw [pure_sepConj] at hp
  exact h hp.1 m ⟨hh, hp.2, hk⟩

/-- **A call of `ib_struct_used_later`** (`G0.structUsedLaterC`, raw): the arena, `S_IB_TOP` and the stack-limit word
lent and handed back unchanged, the stack area `[lo, rsp)` in one piece (the return slot carved off its top); LBV's
table `li` lent with its three facts and its access, handed back at new words `ws'` of the same length, sound at the
store (the contract's existential post, opened here); the answer is `structUsedLater c0 n0 j0` (the low halves of
`rdi`, `rsi`, `rdx`), the model state unchanged. -/
theorem wpS_callSUL {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (@ConLecheX86.F2.Prove.F11.G0.structUsedLaterC _ RState T.I).Meets 0 f)
    (σ : RState) (img : ConLecheX86.Prove.Store.StoreImg2) (S B top lim lo : BitVec 64) (c0 n0 j0 : Nat)
    (li : LbvImg)
    (hmem : P ⊢ X86WP.Heap.pointsToWords32 B img.us ∗ ((S + 944#64) ↦₆₄ top) ∗ ((S + 56#64) ↦₆₄ lim) ∗
      memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗ li.cells S ∗ F)
    (h14 : s.regs.r14.toBitVec = S) (h15 : s.regs.r15.toBitVec = B)
    (hrdi : s.regs.rdi.toBitVec.toNat % 2 ^ 32 = c0) (hrsi : s.regs.rsi.toBitVec.toNat % 2 ^ 32 = n0)
    (hrdx : s.regs.rdx.toBitVec.toNat % 2 ^ 32 = j0)
    (himg : ConLecheX86.Prove.Store.StoreImgOK2 σ.store img)
    (hv : (σ.store.viewE? c0).isSome)
    (hlen : li.ws.length = lbvWords) (hfit : li.base.toNat + 8 * lbvWords ≤ 2 ^ 64) (hok : li.OK σ.store)
    (hlo : lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat) (hlim : lo.toNat + 64 ≤ lim.toNat)
    (hB : RdOK B (4 * img.us.length)) (hS : WrOK S 4096)
    (harea : StackArea lo (s.regs.rsp.toBitVec - 8#64)) (hla : li.acc S)
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (b : Bool) (ws' : List (BitVec 64)),
      (@structUsedLater RState T.I c0 n0 j0) σ = .ok (b, σ) →
      (afterCall s s').regs.rax.toBitVec.toNat = b.toNat →
      ws'.length = lbvWords → LbvImg.OK ⟨li.base, ws'⟩ σ.store →
      wpS rest Q E (afterCall s s') (SepProp.Satisfies (X86WP.Heap.pointsToWords32 B img.us ∗ ((S + 944#64) ↦₆₄ top) ∗
        ((S + 56#64) ↦₆₄ lim) ∗ memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) ∗
        LbvImg.cells ⟨li.base, ws'⟩ S ∗ F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData), GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion lo (s.regs.rsp.toBitVec.toNat - lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  let ga : ConLecheX86.F2.Prove.F11.G0.GLArgs RState := { s := σ, img := img, top := top, lim := lim, lo := lo, li := li }
  have e14 : (callEntry s 0).noMem.regs.r14.toBitVec = S := by rw [F7.callEntry_r14]; exact h14
  have e15 : (callEntry s 0).noMem.regs.r15.toBitVec = B := by rw [F7.callEntry_r15]; exact h15
  have ersp : (callEntry s 0).noMem.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := F7.callEntry_rsp s 0
  have erdi : (callEntry s 0).noMem.regs.rdi = s.regs.rdi := by simp [callEntry, Reg64s.get64, Reg64s.set64]
  have ersi : (callEntry s 0).noMem.regs.rsi = s.regs.rsi := by simp [callEntry, Reg64s.get64, Reg64s.set64]
  have erdx : (callEntry s 0).noMem.regs.rdx = s.regs.rdx := by simp [callEntry, Reg64s.get64, Reg64s.set64]
  have hpre : ConLecheX86.F2.Prove.F11.G0.SUCells ga.toGArgs (callEntry s 0).noMem = X86WP.Heap.pointsToWords32 B img.us ∗ ((S + 944#64) ↦₆₄ top) ∗
      ((S + 56#64) ↦₆₄ lim) ∗ memRegion lo ((s.regs.rsp.toBitVec - 8#64).toNat - lo.toNat) := by
    show X86WP.Heap.pointsToWords32 (callEntry s 0).noMem.regs.r15.toBitVec img.us ∗
      (((callEntry s 0).noMem.regs.r14.toBitVec + 944#64) ↦₆₄ top) ∗
      (((callEntry s 0).noMem.regs.r14.toBitVec + 56#64) ↦₆₄ lim) ∗
      memRegion lo ((callEntry s 0).noMem.regs.rsp.toBitVec.toNat - lo.toNat) = _
    rw [e14, e15, ersp]
  refine wpS_callR' htgt hc (x := ga) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  · refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((ConLecheX86.F2.Prove.F11.G0.SUCells ga.toGArgs (callEntry s 0).noMem ∗ li.cells (callEntry s 0).noMem.regs.r14.toBitVec) ∗ F)
    rw [hpre, e14, hsplit]
    xent
  · refine ⟨?_, ?_, ?_, hlim, hlen, hfit, ?_⟩
    · show ConLecheX86.Prove.Store.StoreImgOK2 (T.I.store σ) img
      rw [T.store_eq]; exact himg
    · show ((T.I.store σ).viewE? ((callEntry s 0).noMem.regs.rdi.toBitVec.toNat % 2 ^ 32)).isSome
      rw [T.store_eq, erdi, hrdi]; exact hv
    · show lo.toNat + 16 ≤ (callEntry s 0).noMem.regs.rsp.toBitVec.toNat
      rw [ersp, hsub]; omega
    · show li.OK (T.I.store σ)
      rw [T.store_eq]; exact hok
  · intro s' hres
    obtain ⟨b, hb, hrax⟩ := hres
    have hb' : (@structUsedLater RState T.I c0 n0 j0) σ = .ok (b, σ) := by
      have h := hb
      rw [erdi, ersi, erdx, hrdi, hrsi, hrdx] at h
      exact h
    show wpS rest Q E (afterCall s s') (SepProp.Satisfies (memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((∃∗ ws' : List (BitVec 64), ⌜ws'.length = lbvWords ∧ LbvImg.OK ⟨li.base, ws'⟩ (T.I.store σ)⌝ ∗
        (ConLecheX86.F2.Prove.F11.G0.SUCells ga.toGArgs (callEntry s 0).noMem ∗
          LbvImg.cells ⟨li.base, ws'⟩ (callEntry s 0).noMem.regs.r14.toBitVec)) ∗ F)))
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine wpS_sepExists fun ws' => ?_
    rw [sepConj_assoc, sepConj_pure_left_comm]
    refine wpS_pureL fun hw => ?_
    obtain ⟨hlen', hok'⟩ := hw
    rw [T.store_eq] at hok'
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    refine hret s' b ws' hb' hrax hlen' hok' mm ⟨hh, ?_, hh2⟩
    refine (show _ ⊢ _ from ?_) hh hh1
    rw [hpre, e14, hsplit]
    xent
  · intro ra a' s' hg hm
    exact hend ra a' s' hg hm
  · show RdOK (callEntry s 0).noMem.regs.r15.toBitVec (4 * img.us.length) ∧
      RdOK ((callEntry s 0).noMem.regs.r14.toBitVec + 944#64) 8 ∧
      RdOK ((callEntry s 0).noMem.regs.r14.toBitVec + 56#64) 8 ∧
      StackArea lo (callEntry s 0).noMem.regs.rsp.toBitVec ∧
      li.acc (callEntry s 0).noMem.regs.r14.toBitVec
    rw [e15, e14, ersp]
    refine ⟨hB, RdOK.within_wr hS ?_, RdOK.within_wr hS ?_, harea, hla⟩
    · rw [bv_add_sub_cancel_left]; decide
    · rw [bv_add_sub_cancel_left]; decide
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

omit [XHost] in
/-- The low half of a slot word that holds a handle. -/
theorem lo32_slot (w : BitVec 64) (c : Nat) (hw : w = BitVec.ofNat 64 c) (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 w)).toNat % 2 ^ 32 = c := by
  subst hw
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := c) hc, Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_eq_of_lt (a := c) hc]

/-! ## The region -/

set_option maxHeartbeats 4000000 in
theorem r_u4 (EL : ConLecheX86.F2.Prove.F11.Leaf.EnvLink T.V) (nd : Nat) (root : Bool) (Fb : Nat) {L2 : Lim2} (K : KeptKRel L2 T.V) (L : KeptLbv L2 T.V K) :
    Stmt.r_u4 T EL nd root Fb := by
  unfold Stmt.r_u4
  intro k hk hsu x R ra t i j g cvF2 nF cs' ks cur ns2 closed kw nl
  xenter hk
  obtain ⟨⟨hregs, hcom, hre, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hse, hlcur, hlcl, hs8, hjnF,
    hak, harr, hns, hrun⟩ := hpre
  obtain ⟨hkw, hksl, hnll, hnF32⟩ := id hak
  have hj32 : j < 2 ^ 32 := by omega
  have hcs32 := hcom.cs32
  have hslack : cStackSlack = 1048576 := rfl
  have hb : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 104#64 := by rw [hregs.rbp]; bv_omega
  have h104 : x.lo.toNat + 104 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; omega
  have h112 : x.lo.toNat + 112 ≤ t.regs.rsp.toBitVec.toNat := by
    have := hcom.guard; have := hcom.slack; omega
  have ht104 : (t.regs.rsp.toBitVec - 104#64).toNat = t.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  obtain ⟨hsr, hsw⟩ : StackAt 104 t.regs.rsp.toBitVec := hcom.area.guard h104
  have hrb : RdOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsr
  have hwb : WrOK s.regs.rbp.toBitVec (104 + 8) := by rw [hregs.rbp]; exact hsw
  have hwf : g.σc.store.WF := hre.rep.1.wf
  have hcl32 : closed < 2 ^ 32 := hlcl.lt32 hwf
  have hiLt : i < x.a.cs.length := by
    have hl : (x.a.cs.drop i).length = x.a.cs.length - i := List.length_drop ..
    rw [show x.a.cs.drop i = (cvF2, nF) :: cs' from hent] at hl
    simp only [List.length_cons] at hl
    omega
  have hcsi : x.a.cs[i]? = some (cvF2, nF) := by
    have h := congrArg List.head? (show x.a.cs.drop i = (cvF2, nF) :: cs' from hent)
    simpa using h
  have hcsi' : (x.a.cs[i]'hiLt).2 = nF := by
    rw [List.getElem?_eq_getElem hiLt] at hcsi
    simpa using congrArg (fun o => (o.getD (cvF2, 0)).2) hcsi
  have hj8 : (g.sl.getD 8 0#64).toNat = j := by rw [hs8, BitVec.toNat_ofNat]; omega
  rw [FrameC_rel hb]
  simp only [FrameCb]
  simp only [ImgU, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right]
  refine wpS_sepExists fun cw => ?_
  simp only [sepConj_assoc]
  simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
  refine wpS_pureL fun hcs => ?_
  obtain ⟨hrep, -, hrd⟩ := id hcs
  have hw : (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64)).toNat = nF := by
    have h := (hrep.2 i hiLt).2.2
    rw [hcsi'] at h
    exact h
  have hax : (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))).toNat = nF := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hw
  have hlen3 : 3 * i + 3 ≤ cw.length := by rw [hrep.1]; omega
  rw [cs_entry x.a.CS cw i hlen3, ← hr13]
  have hcsr : RdOK (s.regs.r13.toBitVec + 8#64) 4 := by
    refine RdOK.within hrd ?_
    rw [hr13, BitVec.add_assoc, bv_add_sub_cancel_left]
    have e : (BitVec.ofNat 64 (24 * i) + 8#64).toNat = 24 * i + 8 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [e, hrep.1]
    omega
  by_cases hjn : j < nF
  ·
    have hkl : kw.length = nF := by rw [hkw, List.length_map]; exact hksl
    have hjv : (g.sl.getD 8 0#64).toNat < kw.length := by rw [hj8, hkl]; exact hjn
    have hb4 : 4 * kw.length < 2 ^ 64 := by rw [hkl]; omega
    have hjk : j < ks.length := by omega
    have hKw : WrOK (g.sl.getD 4 0#64) (4 * nF) := harr.1
    have hkrd : RdOK (g.sl.getD 4 0#64 + g.sl.getD 8 0#64 * 4#64) 4 := by
      refine RdOK.within_wr hKw ?_
      rw [bv_add_sub_cancel_left]
      have e : (g.sl.getD 8 0#64 * 4#64).toNat = 4 * j := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hj8]; omega
      rw [e]
      omega
    have hult : (g.sl.getD 8 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))) =
        true := by
      simp only [BitVec.ult, decide_eq_true_eq]
      rw [hj8, hax]
      exact hjn
    have hkv : kw.getD (g.sl.getD 8 0#64).toNat 0#32 = BitVec.ofNat 32 (nkCode (ks[j]'hjk)) := by
      rw [hj8, hkw]
      exact kw_at ks j hjk
    have hks : ks[j]? = some (ks[j]'hjk) := List.getElem?_eq_getElem hjk
    simp only [Arrays]
    rw [words32_cellB _ _ _ hjv hb4]
    xrun hk
    ·
      exact absurd (by assumption : (g.sl.getD 8 0#64).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))) = false) (by rw [hult]; decide)
    ·
      have hz : kw.getD (g.sl.getD 8 0#64).toNat 0#32 = 0#32 := by assumption
      have hord : ks[j]'hjk = .ordinary := (nk_zero_iff _).1 (by rw [← hkv]; exact hz)
      have hko : ks[j]? = some .ordinary := by rw [hks, hord]
      xcut (.u4n i j g cvF2 nF cs' ks cur ns2 closed kw nl)
      · refine ⟨⟨⟨hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom, hre, hr12, hile, hr13,
          houts, hlen, hs0, hs1⟩, hfr, hent, hse, hlcur, hlcl, hs8, hjn, hak, harr, hns, ?_⟩
        rw [hrun]
        exact @u4Rest_step RState T.I _ ks closed nF j hjn _ g.σc g.σc (@u4f_ord RState T.I ks closed j hko g.σc)
      · rw [FrameC_rel hb]
        simp only [FrameCb, ImgU, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_intro cw ?_
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
        rw [pure_sep_of hcs, cs_entry x.a.CS cw i hlen3, ← hr13]
        simp only [Arrays]
        rw [words32_cellB _ _ _ hjv hb4]
        xsep hm
      · simp only [meas]; omega
    ·
      have hnz : (kw.getD (g.sl.getD 8 0#64).toNat 0#32 == 0#32) = false := by assumption
      have hne : ks[j]'hjk ≠ .ordinary := by
        intro h
        rw [hkv, h] at hnz
        exact absurd hnz (by decide)
      have hcall := @u4f_call RState T.I ks closed j _ hks hne
      have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
        have h := hcom.area.below (n := 112) h112
        rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 8#64 by
          rw [hfr]; bv_omega] at h
      have hkept := hre.rep.2.2.2.2
      obtain ⟨hlen0, hfit0, hok0⟩ := L.ok hkept
      refine wpS_callSUL T (F := ?F) (by xtgt) hsu g.σc g.xc.img x.S x.B g.rtc x.lim x.lo closed 0 j
        (L.lbvI g.xc.kept) ?hmem ?h14 ?h15 ?hrdi ?hrsi ?hrdx hre.rep.1 hlcl hlen0 hfit0 hok0 ?hlo ?hlim
        (RdOK.of_wr hre.acc.1.2.1) hre.acc.1.1 harea' (L.acc hre.acc.2.2.2.2) ?hal ?hdf ?hret ?hend
      case hmem =>
        simp only [ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KnotWords, LimitCell, IbRoom, K.cells, L.cells]
        xent
      case h14 => show s.regs.r14.toBitVec = x.S; rw [hregs.r14]; exact hcom.r14
      case h15 => show s.regs.r15.toBitVec = x.B; rw [hregs.r15]; exact hcom.r15
      case hrdi =>
        show (BitVec.setWidth 64 (BitVec.setWidth 32 (g.sl.getD 7 0#64))).toNat % 2 ^ 32 = closed
        exact lo32_slot _ closed hse.2 hcl32
      case hrsi => show (0#64).toNat % 2 ^ 32 = 0; rfl
      case hrdx => show (g.sl.getD 8 0#64).toNat % 2 ^ 32 = j; rw [hj8]; omega
      case hlo =>
        show x.lo.toNat + 24 ≤ s.regs.rsp.toBitVec.toNat
        have := hcom.guard; have := hcom.slack
        rw [hfr, ht104]; omega
      case hlim => have := hcom.slack; omega
      case hal =>
        show s.regs.rsp.toBitVec.toNat % 16 = 0
        rw [hfr, ht104]; have := hcom.al; omega
      case hdf => first | rfl | exact hregs.df
      case hend =>
        intro ra' a' s' hg' hm'
        refine Runs.done (Or.inl ?_)
        rw [out_eq]
        refine ConLecheX86.F2.Prove.F11.ibKWC.out_end_of T hg' ?_ ?_ ?_ ?_
        · rw [F7.callEntry_r14]; exact hregs.r14
        · rw [F7.callEntry_r15]; exact hregs.r15
        · exact hregs.kept
        · exact end_any hm' (by xent)
      case hret =>
        intro s1 b ws' hb1 hrax1 hlen' hok'
        obtain ⟨k', hkept', hgeom, hxi, hpi, hli, hlbv, hkrest⟩ := L.back ws' hkept hlen' hok'
        xrun hk
        ·
          xend
          rw [out_eq]
          exact ConLecheX86.F2.Prove.F11.ibKWC.out_end T GiveUp.reject hregs.r14 hregs.r15 (by first | rfl | exact hregs.df) hregs.kept
            (end_any hm (by xent))
        ·
          have hz' : BitVec.setWidth 32 s1.regs.rax.toBitVec = 0#32 := by assumption
          have hbf : b = false := by
            have h2 : s1.regs.rax.toBitVec.toNat = b.toNat := hrax1
            cases b with
            | false => rfl
            | true =>
              exfalso
              have h3 : (BitVec.setWidth 32 s1.regs.rax.toBitVec).toNat = 0 := by rw [hz']; rfl
              rw [BitVec.toNat_setWidth, h2] at h3
              simp at h3
          subst hbf
          have hf : (@u4f RState T.I ks closed j) g.σc = .ok (false, g.σc) := by rw [hcall]; exact hb1
          have hre1 : Reached T EL x ⟨g.σc, ⟨g.xc.img, g.xc.tv, g.xc.env, k', g.xc.hs⟩, g.φc, g.rtc, g.sl, g.outs,
              g.ns⟩ :=
            ⟨⟨hre.rep.1, hre.rep.2.1, hre.rep.2.2.1, hre.rep.2.2.2.1, hkept'⟩,
              ⟨hre.geom.1, hre.geom.2.1, hre.geom.2.2.1, T.V.keptGeom_trans hre.geom.2.2.2.1 hgeom,
                hre.geom.2.2.2.2⟩,
              hre.ext, hre.fuel, hre.ext_pk,
              ⟨hre.acc.1, hre.acc.2.1, hre.acc.2.2.1, hre.acc.2.2.2.1, T.V.keptGeom_acc hgeom hre.acc.2.2.2.2⟩,
              hre.rtle, hre.roomOK, hre.racc, hre.nsroom, hre.olive, hre.tie, hre.env⟩
          xcut (.u4n i j (⟨g.σc, ⟨g.xc.img, g.xc.tv, g.xc.env, k', g.xc.hs⟩, g.φc, g.rtc, g.sl, g.outs, g.ns⟩ : Gh T.V)
            cvF2 nF cs' ks cur ns2 closed kw nl)
          · refine ⟨⟨⟨by first | rfl | exact hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩,
              hcom, hre1, hr12, hile, hr13, houts, hlen, hs0, hs1⟩, hfr, hent, hse, hlcur, hlcl, hs8, hjn, hak, harr,
              hns, ?_⟩
            rw [hrun]
            exact @u4Rest_step RState T.I _ ks closed nF j hjn _ g.σc g.σc hf
          · rw [FrameC_rel hb]
            simp only [FrameCb, ImgU, spanU_mk T x g nF rfl rfl rfl, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left,
              sepExists_sepConj_right]
            refine sat_intro cw ?_
            simp only [sepConj_assoc]
            simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
            rw [pure_sep_of hcs, cs_entry x.a.CS cw i hlen3, ← hr13]
            simp only [Arrays, ConLecheX86.F2.Prove.F7.KCells, ConLecheX86.Prove.Store.StoreCells2, KnotWords, LimitCell, IbRoom,
              K.cells, L.cells, hxi, hpi, hli, hlbv, hkrest]
            rw [words32_cellB _ _ _ hjv hb4]
            xsep hm
          · simp only [meas]; omega
  ·
    have hjeq : j = nF := by omega
    have hult : (g.sl.getD 8 0#64).ult (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))) =
        false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]
      rw [hj8, hax]
      omega
    xrun hk
    ·
      xcut (.res i g cvF2 nF cs' ks cur ns2 closed kw nl)
      · refine ⟨⟨⟨hregs.df, hregs.kept, hregs.r14, hregs.r15, hregs.rbx, hregs.rbp⟩, hcom, hre, hr12, hile, hr13,
          houts, hlen, hs0, hs1⟩, hfr, hent, hse, hlcur, hlcl, hak, harr, hns, ?_⟩
        rw [hrun, hjeq, rm_bind_ok (v := false) (σ₁ := g.σc) (by rw [@u4Rest_self RState T.I]; rfl)]
        rfl
      · rw [FrameC_rel hb]
        simp only [FrameCb, ImgU, ncsSig, csLk_eq, CsRO, sepExists_sepConj_left, sepExists_sepConj_right]
        refine sat_intro cw ?_
        simp only [sepConj_assoc]
        simp only [sepConj_pure_left_comm _ (CsRep x.a.cs cw ∧ _)]
        rw [pure_sep_of hcs, cs_entry x.a.CS cw i hlen3, ← hr13]
        xsep hm
      · simp only [meas]; omega
    ·
      exact absurd (by assumption : (g.sl.getD 8 0#64).ult
        (BitVec.setWidth 64 (BitVec.setWidth 32 (cw.getD (3 * i + 1) 0#64))) = true) (by rw [hult]; decide)

end ConLecheX86.F2.Prove.F11.Nest.CtorsU4
