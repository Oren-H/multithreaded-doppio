import ConLecheX86.F2.Prove.F5c.CtAtC
import ConLecheX86.F2.Roots.Prove.F5c.CtFacts
import ConLecheX86.F2.Prove.F5c.CtyCode
import ConLecheX86.Prove.F5c.ILPTop
import ConLecheX86.Prove.Store.WordsSub
import X86WP.Loop.Tactic
import X86WP.Heap.LendContract
import ConLecheX86.Prove.F5c.LPLend
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.Kept.Fresh
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.InternC2Core
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F5c.LPModel
import ConLecheX86.F2.Prove.F5c.LPModelT

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Walk
open_if_ns ConLecheX86.F2.Prove.Store
open ConLecheX86.Prove.Exit (GiveUpAt)
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc FuelCell CRecAt CRecOK ListAt u32At)
open ConLecheX86.F2.Prove.Env (EnvRep envFindC)
open ConLecheX86.F2.Prove.Kept (ctyRead cvalRead halfGetC)
open ConLecheX86.F2.Prove.Kept.Fresh (FArgs NameOK)

namespace ConLecheX86.F2.Prove.F5c.CtAt.Facts
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F5c

open ConLecheX86.F2.Prove.F5c.CtAt
open_if_ns ConLecheX86.F2.Prove.F5c
open ConLecheX86.Prove.F5c.CtAt.Facts (LitEq LitEq.refl LitEq.trans)

/-! ## The contract's pieces, by `rfl` -/

theorem ctMem_eq {V : Tables2} (x : CtArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (f : Nat)
    (gen : BitVec 32) (ws : List (BitVec 64)) :
    CtMem x B S r img vi f gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ EnvCells S x.e ∗ FuelCell S f ∗
      ((S + 704#64) ↦₆₄ x.lit) ∗ LimitCell S x.lim ∗ WalkCells S gen x.wbase ws ∗ StackCells x.lo r) := rfl

theorem limit_eq (S lim : BitVec 64) : LimitCell S lim = ((S + 56#64) ↦₆₄ lim) := rfl

section
variable [XHost]

theorem halfGet_post (hi : Bool) (x : ConLecheX86.F2.Prove.Kept.HArgs) (t s : MachineData) :
    (halfGetC hi).post x t s = X86WP.Heap.pointsToWords32 t.regs.r15.toBitVec x.us := rfl

omit [XHost] in
theorem lpMem_eq {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (g : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x B S r img vi g ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      WalkCells S g x.wbase ws ∗ StackCells x.lo r) := rfl

theorem put_pre (o : Nat) (x : ConLecheX86.F2.Prove.Kept.CtPut.Args) (t : MachineData) :
    (ConLecheX86.F2.Prove.Kept.CtPut.ctPutC o).pre x t = ConLecheX86.F2.Prove.Kept.Fresh.fCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.fx x.fx.img
      (t.regs.rsp.toBitVec - 32#64) := rfl

omit [XHost] in
theorem fCells_eq (B S : BitVec 64) (x : FArgs) (img : StoreImg2) (r : BitVec 64) :
    ConLecheX86.F2.Prove.Kept.Fresh.fCells B S x img r = (StoreCells2 B S img ∗ ((S + 536#64) ↦₆₄ x.ovl) ∗ ((S + 704#64) ↦₆₄ x.lit) ∗
      ((S + 56#64) ↦₆₄ x.lim) ∗ memRegion x.lo ((r - 16#64).toNat - x.lo.toNat)) := rfl

end

/-! ## Separation helpers -/

/-- The area at the return: its lower part, the return cell of the callees, the pad and the two pushed words. -/
theorem stack_close {lo r : BitVec 64} (h : lo.toNat + 32 ≤ r.toNat) (a b : BitVec 64) :
    (StackCells lo (r - 32#64) ∗ (memRegion (r - 32#64) 8 ∗ (memRegion (r - 24#64) 8 ∗ (((r - 16#64) ↦₆₄ a) ∗
      ((r - 8#64) ↦₆₄ b))))) ⊢ StackCells lo r := by
  rw [ILPTop.stack4 h]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

section
variable [XHost]

end

theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-! ## The stack -/

/-- The put's room of 56 bytes below the body's `rsp = b` (its return cell and its 48) and the area below it
(`fCells`' form at the put's `rsp - 32`), from the area below the callees' return cell and that cell. -/
theorem put_carve {lo b : BitVec 64} (h : lo.toNat + 56 ≤ b.toNat) :
    StackCells lo (b - 8) ∗ memRegion (b - 8) 8 =
      memRegion (b - BitVec.ofNat 64 56) 56 ∗ memRegion lo ((b - 8 - 32#64 - 16#64).toNat - lo.toNat) := by
  have hb := b.isLt
  have e8 : (b - 8).toNat = b.toNat - 8 := by
    show (b - BitVec.ofNat 64 8).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have e56 : (b - 8 - 32#64 - 16#64).toNat = b.toNat - 56 := by
    show (b - BitVec.ofNat 64 8 - 32#64 - 16#64).toNat = _
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  show memRegion lo ((b - 8).toNat - lo.toNat) ∗ memRegion (b - 8) 8 = _
  rw [e8, e56]
  have e1 := memRegion_split lo (b.toNat - 56 - lo.toNat) 48 (by lia)
  rw [show b.toNat - 56 - lo.toNat + 48 = b.toNat - 8 - lo.toNat by lia] at e1
  have ea : lo + BitVec.ofNat 64 (b.toNat - 56 - lo.toNat) = b - BitVec.ofNat 64 56 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e1, ea]
  have e2 := memRegion_split (b - BitVec.ofNat 64 56) 48 8 (by lia)
  rw [show b - BitVec.ofNat 64 56 + BitVec.ofNat 64 48 = b - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at e2
  rw [show (56 : Nat) = 48 + 8 from rfl, e2, sepConj_assoc, sepConj_comm (memRegion lo _)]

/-- The area closed at the return of the put path (body `rsp = b`, entry `rsp = b + 24`). -/
theorem put_close {lo b : BitVec 64} (h : lo.toNat + 56 ≤ b.toNat) (hb : b.toNat + 24 < 2 ^ 64) (a c : BitVec 64) :
    (memRegion lo ((b - 8 - 32#64 - 16#64).toNat - lo.toNat) ∗ (memRegion (b - BitVec.ofNat 64 56) 56 ∗
      (memRegion b 8 ∗ (((b + 8#64) ↦₆₄ a) ∗ ((b + 16#64) ↦₆₄ c))))) ⊢ StackCells lo (b + 24#64) := by
  have e24 : (b + 24#64).toNat = b.toNat + 24 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hst := put_carve h
  have hfit : lo.toNat + 32 ≤ (b + 24#64).toNat := by lia
  refine Entails.trans ?_ (stack_close hfit a c)
  rw [show b + 24#64 - 32#64 = b - 8 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 24#64 - 24#64 = b by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show b + 24#64 - 16#64 = b + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show b + 24#64 - 8#64 = b + 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    ← sepConj_assoc (StackCells lo (b - 8)), hst]
  xent

section
variable [XHost]

end

/-! ## The walk's interns keep the literal flags (`natRes`, `strRes`) -/

section Lits

open ConLecheX86.Link

def ILPRes : Prop :=
  ∀ {st st1 : Store} {ks us : List Handle} {e r : Handle}, st.WF2 → LvOK ks us st = true →
    (st.decodeE e).isSome → instLPWTF2 memoAlways st ks us e = some (r, st1) →
    st1.WF2 ∧ Ext st st1 ∧ LitEq st st1 ∧ (st1.decodeE r).isSome ∧ 0 < r ∧ r < 2 ^ 32

end Lits

/-! ## The const node, its level list, the found record -/

section Struct

open ConLecheX86.Link

theorem live_N {st : Store} {h : Handle} (hd : (st.decodeN h).isSome) : ∃ v, st.node? h = some (.n v) := by
  have hne : st.viewN? h ≠ none := by
    intro h0
    rw [Store.decodeN, h0] at hd
    simp at hd
  unfold Store.viewN? at hne
  split at hne
  · exact ⟨_, ‹_›⟩
  · exact absurd rfl hne

theorem const_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {k n us : Nat}
    (hv : st.viewE? k = some (.const n us)) :
    img.us.getD (k + 2) 0#32 = BitVec.ofNat 32 n ∧ img.us.getD (k + 3) 0#32 = BitVec.ofNat 32 us ∧
      k + 7 < img.us.length ∧ (∃ w, st.node? n = some (.n w)) ∧
      n < 2 ^ 32 ∧ us < 2 ^ 32 ∧ (st.decodeLs us).isSome ∧ k < 2 ^ 32 := by
  have hn := node?_of_viewE hv
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hn
  have hf := (hok.arena.node k ent hent).2
  rw [hnode] at hf
  have hsp := (hok.wf2.span k ent hent).2
  rw [hnode] at hsp
  have hu8 : (Node.e (.const n us)).units = 8 := rfl
  rw [hu8] at hsp
  obtain ⟨kn, kus⟩ := lp_kids_const hok.wf hv
  obtain ⟨w, hw⟩ := live_N kn
  obtain ⟨usL, hvl, -⟩ := lp_ls_kids kus
  have hb1 := handle_bounds hok.wf hw
  have hb2 := handle_bounds hok.wf (node?_of_viewLs hvl)
  have hb3 := handle_bounds hok.wf hn
  have h1 := hok.wf2.top_le
  have h2 := hok.arena.len
  have hlo : img.us.getD (k + 2) 0#32 = BitVec.ofNat 32 n := by
    have h0 := WordsU.u64At_lo img.us (k + 2); rw [hf, pack_loU] at h0; exact h0.symm
  have hhi : img.us.getD (k + 3) 0#32 = BitVec.ofNat 32 us := by
    have h0 := WordsU.u64At_hi img.us (k + 2); rw [hf, pack_hiU hb1.2] at h0; exact h0.symm
  refine ⟨hlo, hhi, ?_, ⟨w, hw⟩, hb1.2, hb2.2, kus, hb3.2⟩
  simp only [Handle] at hsp
  lia

theorem ls_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {us : Nat} (hd : (st.decodeLs us).isSome) :
    ∃ usL, st.viewLs? us = some usL ∧ u64At img.us (us + 2) = BitVec.ofNat 64 usL.length ∧
      usL.length < 2 ^ 32 ∧ us + 4 + usL.length ≤ img.top ∧ us + 4 ≤ img.top ∧
      (∀ i, i < usL.length → (img.us.getD (us + 4 + i) 0).toNat = usL.getD i 0) ∧
      (∀ v ∈ usL, (st.decodeL v).isSome) := by
  obtain ⟨usL, hv, hall⟩ := lp_ls_kids hd
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some (node?_of_viewLs hv)
  have hf := (hok.arena.node us ent hent).2
  rw [hnode] at hf
  obtain ⟨hcnt, hhs⟩ := hf
  have hsp := (hok.wf2.span us ent hent).2
  rw [hnode] at hsp
  have hfit := hok.wf.fits us ent hent
  rw [hnode] at hfit
  have hfit' : usL.length < 2 ^ 32 := of_decide_eq_true hfit
  have hw : (Node.ls usL).units = 2 * (2 + (usL.length + 1) / 2) := rfl
  rw [hw] at hsp
  have htop := hok.top
  refine ⟨usL, hv, hcnt, hfit', ?_, ?_, ?_, hall⟩
  · simp only [Handle] at hsp; lia
  · simp only [Handle] at hsp; lia
  · intro i hi
    rw [show usL.getD i 0 = usL[i] by simp [List.getD_eq_getElem?_getD, hi]]
    exact hhs i hi

/-- The u32 number `m + 1` of a counted list at word `p` is the u32 cell `2 p + 1 + m`. -/
theorem u32Of_at (ws : List (BitVec 64)) (p m : Nat) : u32Of ws (2 * p + 1 + m) = u32At ws p (m + 1) := by
  unfold u32Of u32At Store.fld
  rw [show (2 * p + 1 + m) / 2 = p + (m + 1) / 2 by lia, show (2 * p + 1 + m) % 2 = (m + 1) % 2 by lia]
  rfl

theorem crec_lps {xws : List (BitVec 64)} {xlim o : Nat} {c : CInfoH} (hc : CRecOK xws xlim o c)
    (hl : xlim ≤ xws.length) :
    u32At xws (Store.fld (xws.getD (o + 1) 0) 32 32) 0 = c.cv.lps.length ∧
      2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1 + c.cv.lps.length ≤ 2 * xws.length ∧
      Store.fld (xws.getD (o + 1) 0) 32 32 < xws.length ∧
      (∀ i, i < c.cv.lps.length →
        u32Of xws (2 * Store.fld (xws.getD (o + 1) 0) 32 32 + 1 + i) = c.cv.lps.getD i 0) ∧
      o + 6 ≤ xws.length := by
  obtain ⟨ho, -, ⟨hb, hcnt, hhs⟩, -, -⟩ := hc
  unfold Env.listWords at hb
  refine ⟨hcnt, by lia, by lia, ?_, by lia⟩
  intro i hi
  rw [u32Of_at, hhs i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- The findV of a store depends on its declaration words only. -/
theorem findV_decl {st st1 : Store} (V : EnvV) (hd : st1.decl = st.decl) (n : Handle) :
    V.findV st1 n = V.findV st n := by
  unfold EnvV.findV EnvT.findH Store.declOf
  rw [hd]

theorem ovl_name_old {st : Store} {V : EnvV} {img : StoreImg2} {e : EnvImg} (hrep : EnvRep st V img e)
    {c : CInfoH} (hc : c ∈ V.ovl) : ∃ v, st.node? c.cv.name = some (.n v) := by
  have hc' : c ∈ V.ovl.reverse := List.mem_reverse.mpr hc
  obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hc'
  have hj' : j < e.n := by rw [List.length_reverse, hrep.ovl_len] at hj; exact hj
  have hcrec := hrep.ovl j c (by rw [List.getElem?_eq_getElem hj, hjc])
  obtain ⟨-, -, hv⟩ := hrep.fresh j hj'
  have e1 : Env.entName e j = c.cv.name := hcrec.2.1
  rw [← e1]; exact hv

/-- **`NameOK` after a store step** (the walk's interns): old name nodes keep their words and the lookup (the
declaration words are kept); a new name node has its cache word 0 and is no constant's name (the overlay's names
are old nodes, a nonzero declaration number belongs to an old node). -/
theorem nameOK_step {st st1 : Store} {V : EnvV} {img img1 : StoreImg2} {e : EnvImg}
    (hok : StoreImgOK2 st img) (hrep : EnvRep st V img e) (hx : Ext st st1) (hstep : StoreStep2 st st1 img img1)
    (hn : NameOK st V img.us) : NameOK st1 V img1.us := by
  intro n hd1
  rw [findV_decl V hstep.decl' n]
  obtain ⟨w, hw⟩ := live_N hd1
  obtain ⟨ent1, hent1, hnode1⟩ := node?_eq_some hw
  cases hold : st.nodes[n]? with
  | some ent =>
    have he : st1.nodes[n]? = some ent := hx.nodes n ent hold
    rw [hent1] at he
    cases he
    have hdN : (st.decodeN n).isSome := by
      have := hok.wf.decodes n ent1 hold
      rw [hnode1] at this
      exact this
    have hsp := (hok.wf2.span n ent1 hold).2
    have h6 : 6 ≤ ent1.node.units := by rw [hnode1]; cases w <;> simp [Node.units, Node.small, Node.words]
    have htop := hok.top
    have hold2 : u64At img1.us (n + 4) = u64At img.us (n + 4) := by
      unfold u64At
      rw [hstep.grow.old (n + 4) (by simp only [Handle] at hsp; lia),
        hstep.grow.old (n + 4 + 1) (by simp only [Handle] at hsp; lia)]
    rw [hold2]
    exact hn n hdN
  | none =>
    have hw0 : u64At img1.us (n + 4) = 0#64 :=
      hstep.fresh n ent1 hent1 hold 2
        (by rw [hnode1]; simp [ConLecheX86.F2.Prove.F7.cacheWords2, Node.small, ConLecheX86.Prove.F7.cacheWords])
    have hnone : V.findV st n = none := by
      unfold EnvV.findV
      have hf : V.ovl.find? (fun c => c.cv.name == n) = none := by
        rw [List.find?_eq_none]
        intro c hc hcn
        have hcn' : c.cv.name = n := by simpa using hcn
        obtain ⟨v, hv⟩ := ovl_name_old hrep hc
        rw [hcn'] at hv
        simp [Store.node?, hold] at hv
      rw [hf]
      unfold EnvT.findH
      cases hdc : st.declOf n with
      | zero => rfl
      | succ m =>
        obtain ⟨v, hv⟩ := hrep.decl_name n (by rw [hdc]; lia)
        simp [Store.node?, hold] at hv
    rw [hw0, hnone]
    simp

/-- **The put's `FreshOK`** at the store after `inst_lparams`. -/
theorem fresh_ok {V : Tables2} {x : CtArgs V} (hpre : CtPre x) (hlo : x.lo.toNat + 16 ≤ x.lim.toNat) {st1 : Store}
    {img1 : StoreImg2} (hok1 : StoreImgOK2 st1 img1) (hx : Ext x.st st1) (hstep : StoreStep2 x.st st1 x.img img1)
    (hl : LitEq x.st st1) (r : Nat) : ConLecheX86.F2.Prove.Kept.CtPut.FreshOK (putArgs x st1 img1 r).fx := by
  obtain ⟨hok, -, hrep, -, hdec, -, hlit0, hlit1, hname, -⟩ := hpre
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hdec
  refine ⟨hok1, by show (st1.decodeE x.k).isSome; rw [decodeE_ext hx hE]; rfl, ?_, ?_, ?_,
    fun hv => nameOK_step hok hrep hx hstep (hname hv), hlo⟩
  · show BitVec.ofNat 64 x.e.n = 0#64 ↔ x.env.ovl = []
    have hn := hrep.n_le
    have hl := hrep.ovl_len
    unfold Env.COVL at hn
    constructor
    · intro h0
      have e0 := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by lia)] at e0
      exact List.eq_nil_of_length_eq_zero (by rw [hl]; exact e0)
    · intro h0
      rw [h0, List.length_nil] at hl
      rw [← hl]
  · show x.lit.getLsbD 0 = st1.natRes
    rw [hl.1]; exact hlit0
  · show (x.lit.getLsbD 1, x.lit.getLsbD 2) = st1.strRes
    rw [hl.2]; exact hlit1

end Struct

/-! ## The found record as ONE word list beside the rest of `EnvCells` -/

section Split
variable [XHost]

end Split

section Lend
variable [XHost]

/-- What the caller passes to `inst_lparams` besides the lent list: `LPMem` without the extra list. -/
def ilpQ {V : Tables2} (x : LPArgs V) (t : MachineData) : SepProp :=
  StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec x.img ∗ (V.cells t.regs.r14.toBitVec x.vi ∗
    (LimitCell t.regs.r14.toBitVec x.lim ∗ (WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗
      StackCells x.lo t.regs.rsp.toBitVec)))

/-- What the caller owns of `inst_lparams`' lists: the extra word list and the lists' own cells (`ULoc.own`). -/
def ilpOwn {V : Tables2} (x : LPArgs V) : SepProp := (x.L.xb ↦₆₄* x.L.xws) ∗ (x.L.ks.own ∗ x.L.vs.own)

omit [XHost] in
/-- A list in the extra word list or in the arena owns no cells of its own. -/
theorem own_ext (q : Nat) : (ULoc.ext q).own = emp := rfl

omit [XHost] in
theorem own_arena (q : Nat) : (ULoc.arena q).own = emp := rfl

omit [XHost] in
theorem words32_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (X86WP.Heap.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

omit [XHost] in
theorem words32s_noRO (a : BitVec 64) (vs : List (BitVec 32)) :
    SepProp.NoRO (ConLecheX86.Prove.Store.pointsToWords32 a vs) := by
  induction vs generalizing a with
  | nil => exact SepProp.NoRO.emp
  | cons v vs ih => exact SepProp.NoRO.sepConj (SepProp.NoRO.pointsTo32 _ _) (ih _)

/-- After the lent call: the owned list moves into the frame, beside the caller's. -/
theorem wpS_own {p} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A O X F : SepProp} (h : wpS p Q E s (Satisfies (A ∗ (X ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ ((O ∗ X) ∗ F))) := by
  rwa [sepConj_comm O X, sepConj_assoc X O F]

end Lend

section Res

open ConLecheX86.Link
open ConLecheX86.F2.Prove.F5c (LPTabDec LPTabDec.empty LPTabDec.ext internF2_inv enter_cut enter_go)

/-- `Level.subst` on handles keeps the literal flags. -/
theorem substLW_lits {ks us : List Handle} : ∀ (h : Handle) (st : Store) (r : Handle) (st1 : Store),
    substLWF2 st ks us h = some (r, st1) → LitEq st st1 := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  intro st r st1 hrun
  rw [substLWF2.eq_def] at hrun
  split at hrun
  · cases hrun; exact LitEq.refl _
  · split at hrun
    · cases hrun
    · cases hrun; exact LitEq.refl _
    · split at hrun
      · rename_i u _ hu
        split at hrun
        · cases hrun
        · rename_i u' st₁ h1
          exact (ih u hu st u' st₁ h1).trans (by first | exact intern_lits hrun | exact intern_litsC2 hrun)
      · cases hrun
    · split at hrun
      · rename_i u v _ hu
        split at hrun
        · rename_i hv
          split at hrun
          · cases hrun
          · rename_i u' st₁ h1
            split at hrun
            · cases hrun
            · rename_i v' st₂ h2
              exact ((ih u hu st u' st₁ h1).trans (ih v hv st₁ v' st₂ h2)).trans
                (by first | exact intern_lits hrun | exact intern_litsC2 hrun)
        · cases hrun
      · cases hrun
    · split at hrun
      · rename_i u v _ hu
        split at hrun
        · rename_i hv
          split at hrun
          · cases hrun
          · rename_i u' st₁ h1
            split at hrun
            · cases hrun
            · rename_i v' st₂ h2
              exact ((ih u hu st u' st₁ h1).trans (ih v hv st₁ v' st₂ h2)).trans
                (by first | exact intern_lits hrun | exact intern_litsC2 hrun)
        · cases hrun
      · cases hrun
    · cases hrun; exact LitEq.refl _

/-- The map of a level list keeps the literal flags. -/
theorem substLsW_lits {ks us : List Handle} {st st1 : Store} {l l' : List Handle}
    (h : substLsWF2 ks us st l = some (l', st1)) : LitEq st st1 := by
  induction l generalizing st l' with
  | nil =>
    rw [ConLecheX86.F2.Prove.F5c.substLsW_nil] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact LitEq.refl _
  | cons x xs ih =>
    rw [ConLecheX86.F2.Prove.F5c.lp_substLsW_cons] at h
    split at h
    · cases h
    · rename_i x' sa hx
      split at h
      · cases h
      · rename_i xs' sb hxs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (substLW_lits x st x' sa hx).trans (ih hxs)

/-- The level-list node (`st_mk_llist`, the pad-first `internLsC2`) keeps the literal flags. -/
theorem substLsNodeW_lits {ks us : List Handle} {h : Handle} {st : Store} {r : Handle} {st1 : Store}
    (hrun : substLsNodeWMkF2 st ks us h = some (r, st1)) : LitEq st st1 := by
  rw [ConLecheX86.F2.Prove.F5c.lp_lsnode_def] at hrun
  split at hrun
  · cases hrun; exact LitEq.refl _
  · split at hrun
    · cases hrun
    · split at hrun
      · cases hrun
      · rename_i hs' st₁ hr₁
        exact (substLsW_lits hr₁).trans (by first | exact intern_litsC2 hrun | exact intern_lits hrun)

def ILPG2 (st : Store) (r : Handle) (st1 : Store) : Prop :=
  st1.WF2 ∧ Ext st st1 ∧ LitEq st st1 ∧ (st1.decodeE r).isSome

theorem ILPG2.refl {st : Store} (hwf : st.WF2) {r : Handle} (hr : (st.decodeE r).isSome) : ILPG2 st r st :=
  ⟨hwf, Ext.refl _, LitEq.refl _, hr⟩

/-- ... and the table stays grounded (every slot's result decodes in the store). -/
def ILPGT2 (s : ILPS) (r : Handle) (s' : ILPS) : Prop :=
  ILPG2 s.st r s'.st ∧ LPTabDec s'.st s'.tab

/-- The slot write at the arm's end keeps the table grounded when the written result decodes. -/
theorem tabDec_put {s : ILPS} (hT : LPTabDec s.st s.tab) {h r : Handle} (hr : (s.st.decodeE r).isSome) :
    LPTabDec (s.put h r).st (s.put h r).tab := by
  intro i k r' hs
  simp only [ILPS.put] at hs ⊢
  split at hs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hs
    rw [← hs.2]; exact hr
  · exact hT i k r' hs

/-- A hit of the probe decodes. -/
theorem tabDec_hit {s : ILPS} {h r : Handle} (hT : LPTabDec s.st s.tab) (hh : s.hit h = some r) :
    (s.st.decodeE r).isSome := by
  unfold ILPS.hit at hh
  split at hh
  · rename_i k r₁ hslot
    split at hh
    · cases hh
      exact hT _ _ _ hslot
    · cases hh
  · cases hh

/-- The arm's end `ilpOut`. -/
theorem ilpGT2_out {s : ILPS} {h : Handle} {X : Option (Handle × ILPS)} {r : Handle} {s' : ILPS}
    (hdesc : ∀ r s', X = some (r, s') → ILPGT2 s r s') (hrun : ilpOut h X = some (r, s')) : ILPGT2 s r s' := by
  cases hq : X with
  | none => rw [hq] at hrun; cases hrun
  | some p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hq] at hrun
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    obtain ⟨hg, hT⟩ := hdesc r₁ s₁ hq
    exact ⟨hg, tabDec_put hT hg.2.2.2⟩

/-- The intern at the end of a node (`ILPS.internF2` = store's find-first `internE2`, the table untouched). -/
theorem ilpGT2_intern {s s₁ : ILPS} {v : NodeE} {r : Handle} {s' : ILPS} (hx : Ext s.st s₁.st)
    (hl : LitEq s.st s₁.st) (hwf : s₁.st.WF2) (hT : LPTabDec s₁.st s₁.tab) (hrun : s₁.internF2 v = some (r, s'))
    (hk : s₁.st.KidsOK (.e v)) : ILPGT2 s r s' := by
  obtain ⟨hin, htab⟩ := internF2_inv hrun
  obtain ⟨w, x, hn, -⟩ := intern2_spec_WF2 hwf hk hin
  refine ⟨⟨w, hx.trans x, hl.trans (intern_lits hin),
    ConLecheX86.Prove.Walk.decodeE_isSome_view w.toWF (ConLecheX86.Prove.Walk.viewE_of_nodeE hn)⟩, ?_⟩
  rw [htab]; exact LPTabDec.ext hT x

theorem instLPGoT_g2 {ks us : List Handle} : ∀ (h : Handle) (s : ILPS) (r : Handle) (s' : ILPS),
    s.st.WF2 → LvOK ks us s.st = true → LPTabDec s.st s.tab → (s.st.decodeE h).isSome →
    instLPGoTF2 ks us h s = some (r, s') → ILPGT2 s r s' := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
  have henter : ∀ x, x < h → ∀ (s : ILPS) (r : Handle) (s' : ILPS),
      s.st.WF2 → LvOK ks us s.st = true → LPTabDec s.st s.tab → (s.st.decodeE x).isSome →
      instLPEnterTF2 ks us x s = some (r, s') → ILPGT2 s r s' := by
    intro x hx s r s' hwf hl hT hd hrun
    cases hc : s.st.hasLP x with
    | false =>
      rw [enter_cut hc] at hrun
      simp only [Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨ILPG2.refl hwf hd, hT⟩
    | true =>
      rw [enter_go hc] at hrun
      exact ih x hx s r s' hwf hl hT hd hrun
  intro s r s' hwf hl hT hd hrun
  cases hh : s.hit h with
  | some r₀ =>
    rw [instLPGoTF2.eq_def] at hrun
    simp only [hh, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ILPG2.refl hwf (tabDec_hit hT hh), hT⟩
  | none =>
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Walk.view_of_isSome hd
  rw [instLPGoTF2.eq_def] at hrun
  cases v with
  | bvar _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ILPG2.refl hwf hd, hT⟩
  | natLit _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ILPG2.refl hwf hd, hT⟩
  | strLit _ =>
    simp only [hh, hv, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨ILPG2.refl hwf hd, hT⟩
  | sort u =>
    have ku := ConLecheX86.Prove.F5c.lp_kids_sort hwf.toWF hv
    simp only [hh, hv] at hrun
    refine ilpGT2_out ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i u' st₁ h1
      obtain ⟨w1, x1, d1⟩ := ConLecheX86.F2.Prove.F5c.substLW_grows u s.st u' st₁ hwf hl ku h1
      exact ilpGT2_intern (s₁ := { s with st := st₁ }) x1 (substLW_lits u s.st u' st₁ h1) w1
        (LPTabDec.ext hT x1) hdesc d1
  | const n vs =>
    obtain ⟨kn, kvs⟩ := ConLecheX86.Prove.F5c.lp_kids_const hwf.toWF hv
    simp only [hh, hv] at hrun
    refine ilpGT2_out ?_ hrun
    intro r s' hdesc
    split at hdesc
    · cases hdesc
    · rename_i vs' st₁ h1
      obtain ⟨w1, x1, d1⟩ := ConLecheX86.F2.Prove.F5c.substLsNodeW_grows hwf hl kvs h1
      exact ilpGT2_intern (s₁ := { s with st := st₁ }) x1 (substLsNodeW_lits h1) w1 (LPTabDec.ext hT x1) hdesc
        ⟨ConLecheX86.Prove.Walk.isSomeN_ext x1 kn, d1⟩
  | fvar idx ty =>
    have kt := ConLecheX86.Prove.F5c.lp_kids_fvar hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      refine ilpGT2_out ?_ hrun
      intro r s' hdesc
      split at hdesc
      · cases hdesc
      · rename_i ty' s₁ h1
        obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter ty ht s ty' s₁ hwf hl hT kt h1
        split at hdesc
        · exact ilpGT2_intern x1 l1 w1 t1 hdesc d1
        · cases hdesc
    · cases hrun
  | app f a =>
    obtain ⟨kf, ka⟩ := ConLecheX86.Prove.Walk.kids_app hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i hf
      split at hrun
      · rename_i ha
        refine ilpGT2_out ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i f' s₁ h1
          obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter f hf s f' s₁ hwf hl hT kf h1
          split at hdesc
          · cases hdesc
          · rename_i a' s₂ h2
            obtain ⟨⟨w2, x2, l2, d2⟩, t2⟩ := henter a ha s₁ a' s₂ w1
              (ConLecheX86.Prove.F5c.lvOK_ext x1 hl) t1 (ConLecheX86.Prove.Walk.isSome_ext x1 ka) h2
            exact ilpGT2_intern (x1.trans x2) (l1.trans l2) w2 t2 hdesc
              ⟨ConLecheX86.Prove.Walk.isSome_ext x2 d1, d2⟩
      · cases hrun
    · cases hrun
  | lam t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.Prove.Walk.kids_lam hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpGT2_out ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i t' s₁ h1
          obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter t ht s t' s₁ hwf hl hT kt h1
          split at hdesc
          · cases hdesc
          · rename_i b' s₂ h2
            obtain ⟨⟨w2, x2, l2, d2⟩, t2⟩ := henter b hb s₁ b' s₂ w1
              (ConLecheX86.Prove.F5c.lvOK_ext x1 hl) t1 (ConLecheX86.Prove.Walk.isSome_ext x1 kb) h2
            exact ilpGT2_intern (x1.trans x2) (l1.trans l2) w2 t2 hdesc
              ⟨ConLecheX86.Prove.Walk.isSome_ext x2 d1, d2⟩
      · cases hrun
    · cases hrun
  | forallE t b =>
    obtain ⟨kt, kb⟩ := ConLecheX86.Prove.Walk.kids_forallE hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hb
        refine ilpGT2_out ?_ hrun
        intro r s' hdesc
        split at hdesc
        · cases hdesc
        · rename_i t' s₁ h1
          obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter t ht s t' s₁ hwf hl hT kt h1
          split at hdesc
          · cases hdesc
          · rename_i b' s₂ h2
            obtain ⟨⟨w2, x2, l2, d2⟩, t2⟩ := henter b hb s₁ b' s₂ w1
              (ConLecheX86.Prove.F5c.lvOK_ext x1 hl) t1 (ConLecheX86.Prove.Walk.isSome_ext x1 kb) h2
            exact ilpGT2_intern (x1.trans x2) (l1.trans l2) w2 t2 hdesc
              ⟨ConLecheX86.Prove.Walk.isSome_ext x2 d1, d2⟩
      · cases hrun
    · cases hrun
  | letE t x b =>
    obtain ⟨kt, kx, kb⟩ := ConLecheX86.Prove.Walk.kids_letE hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i ht
      split at hrun
      · rename_i hx
        split at hrun
        · rename_i hb
          refine ilpGT2_out ?_ hrun
          intro r s' hdesc
          split at hdesc
          · cases hdesc
          · rename_i t' s₁ h1
            obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter t ht s t' s₁ hwf hl hT kt h1
            split at hdesc
            · cases hdesc
            · rename_i x' s₂ h2
              obtain ⟨⟨w2, x2, l2, d2⟩, t2⟩ := henter x hx s₁ x' s₂ w1
                (ConLecheX86.Prove.F5c.lvOK_ext x1 hl) t1 (ConLecheX86.Prove.Walk.isSome_ext x1 kx) h2
              split at hdesc
              · cases hdesc
              · rename_i b' s₃ h3
                obtain ⟨⟨w3, x3, l3, d3⟩, t3⟩ := henter b hb s₂ b' s₃ w2
                  (ConLecheX86.Prove.F5c.lvOK_ext (x1.trans x2) hl) t2
                  (ConLecheX86.Prove.Walk.isSome_ext (x1.trans x2) kb) h3
                exact ilpGT2_intern ((x1.trans x2).trans x3) ((l1.trans l2).trans l3) w3 t3 hdesc
                  ⟨ConLecheX86.Prove.Walk.isSome_ext (x2.trans x3) d1, ConLecheX86.Prove.Walk.isSome_ext x3 d2, d3⟩
        · cases hrun
      · cases hrun
    · cases hrun
  | proj sn i e =>
    obtain ⟨kn, ke⟩ := ConLecheX86.Prove.Walk.kids_proj hwf.toWF hv
    simp only [hh, hv] at hrun
    split at hrun
    · rename_i he
      refine ilpGT2_out ?_ hrun
      intro r s' hdesc
      split at hdesc
      · cases hdesc
      · rename_i e' s₁ h1
        obtain ⟨⟨w1, x1, l1, d1⟩, t1⟩ := henter e he s e' s₁ hwf hl hT ke h1
        exact ilpGT2_intern x1 l1 w1 t1 hdesc ⟨ConLecheX86.Prove.Walk.isSomeN_ext x1 kn, d1⟩
    · cases hrun

theorem instLPWT_g2 {p : MemoPolicy} {st st1 : Store} {ks us : List Handle} {e r : Handle}
    (hwf : st.WF2) (hl : LvOK ks us st = true) (hd : (st.decodeE e).isSome)
    (h : instLPWTF2 p st ks us e = some (r, st1)) : ILPG2 st r st1 := by
  unfold instLPWTF2 at h
  split at h
  · cases h; exact ILPG2.refl hwf hd
  · split at h
    · cases h; exact ILPG2.refl hwf hd
    · cases hq : instLPGoTF2 ks us e { st := st } with
      | none => simp only [hq, reduceCtorEq] at h
      | some q =>
        obtain ⟨r₀, w⟩ := q
        simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact (instLPGoT_g2 e { st := st } r₀ w hwf hl (LPTabDec.empty st) hd hq).1

theorem ilp_res : ILPRes := by
  intro st st1 ks us e r hwf hl hd h
  obtain ⟨w1, x1, l1, d1⟩ := instLPWT_g2 hwf hl hd h
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Store.live_of_decodeE d1
  have hb := ConLecheX86.Prove.Store.handle_bounds w1.toWF hv
  exact ⟨w1, x1, l1, d1, hb.1, hb.2⟩

end Res

end ConLecheX86.F2.Prove.F5c.CtAt.Facts
