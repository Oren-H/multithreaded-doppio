import ConLecheX86.F2.Prove.F7.Infer.BindTMem
import ConLecheX86.F2.Prove.F7.Infer.BindCuts
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.Infer.Sig
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import ConLecheX86.F2.Store.GivenUnits

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open ConLeche
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLeche.Cached (peelFuel)

namespace ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.Infer ConLecheX86.Prove.F7.Infer.Body

open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F7.Infer ConLecheX86.F2.Prove.F7.Infer.Body
open ConLecheX86.F2.Prove.F7.Infer.Body.Bind

/-- A closing is a step on the store alone. -/
theorem close_store {d : Nat} {vs : List Handle} {e r : Handle} {σ σ' : RState} (h : clF2 d vs e σ = .ok (r, σ')) : ∃ st, True ∧ σ' = { σ with store := st } := by
  unfold clF2 closeHF2 at h
  obtain ⟨st, -, e⟩ := ConLecheX86.Link.SharedL.runW_ok.mp h
  exact ⟨st, trivial, e⟩

/-- So is a node made. -/
theorem mkE_store {v : NodeE} {r : Handle} {σ σ' : RState} (h : mkEF2 v σ = .ok (r, σ')) : ∃ st, True ∧ σ' = { σ with store := st } := by
  obtain ⟨st, -, e⟩ := ConLecheX86.Link.liftW_ok.mp h
  exact ⟨st, trivial, e⟩

/-- And a level. -/
theorem mkL_store {v : NodeL} {r : Handle} {σ σ' : RState} (h : mkLF2 v σ = .ok (r, σ')) : ∃ st, True ∧ σ' = { σ with store := st } := by
  obtain ⟨st, -, e⟩ := ConLecheX86.Link.liftW_ok.mp h
  exact ⟨st, trivial, e⟩

section
variable [XHost] (L : Lim2) (W : KView) (K : EnvV → Nat → Bool → KnotH) (P : Handle) (pw : BitVec 64)

omit [XHost] in
theorem sok_false {st : Store} {h : Handle} : SOK false st h ↔ LiveE st h := by
  simp only [SOK, Bool.false_eq_true, ↓reduceIte]

omit [XHost] in
theorem sok_true {st : Store} {h : Handle} : SOK true st h ↔ LiveL st h := by
  simp only [SOK, ↓reduceIte]

omit [XHost] in
/-- The `stk` entry the text reads (`movl (%rcx,%r13,4), %edi`), zero-extended. -/
theorem rd_stk {ss : List Handle} {j : Nat} (hj : j < ss.length) (h32 : ss[j] < 2 ^ 32) :
    (BitVec.setWidth 64 ((ss.map (BitVec.ofNat 32)).getD j 0#32)).toNat = ss[j] := by
  have e : (ss.map (BitVec.ofNat 32)).getD j 0#32 = BitVec.ofNat 32 ss[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h32 (by decide))

omit [XHost] in
/-- The fold's list at `J = j + 1`. -/
theorem take_rev_pred {ss : List Handle} {J : Nat} (hJ : 1 ≤ J) (hs : J - 1 < ss.length) :
    (ss.take J).reverse = ss[J - 1] :: (ss.take (J - 1)).reverse := by
  have := take_succ_rev hs
  rwa [Nat.sub_add_cancel hJ] at this

/-- The stack area at a callee's entry from the buffer (`rsp = t.rsp - 88 - cOf nm`). -/
theorem area_buf {lo tr r : BitVec 64} {c : Nat} (h : StackArea lo tr) (hr : r.toNat + c + 88 = tr.toNat)
    (hlo : lo.toNat + 8 ≤ r.toNat) : StackArea lo (r - 8#64) := by
  have := h.below (n := c + 96) (by omega)
  have e : tr - BitVec.ofNat 64 (c + 96) = r - 8#64 := by
    apply BitVec.eq_of_toNat_eq
    have := tr.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rwa [e] at this

omit [XHost] in
theorem o_and256_iff (w : BitVec 64) :
    (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ ¬ (ConLecheX86.Prove.Store.fld w 8 1 = 1) := by
  unfold ConLecheX86.Prove.Store.fld
  have key : (BitVec.setWidth 32 w &&& 256#32 = 0#32) ↔ w.getLsbD 8 = false := by
    constructor
    · intro h
      have := congrArg (fun x => x.getLsbD 8) h
      simpa [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
      by_cases h8 : i = 8
      · subst h8
        rw [BitVec.getLsbD_eq_getElem (by omega)] at h
        simp [h]
      · have : (256#32).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have : Nat.testBit 256 i = false := by
            rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_two_pow]
            simp; omega
          simp [this]
        simp [this]
  rw [key, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  simp

omit [XHost] in
/-- The fv test at a live node's header unit:
bit 8 of `us.getD h 0` is clear iff the model's `hasFV` is false. -/
theorem o_rd_fv2 {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : Node}
    (hv : st.node? h = some v) :
    (us.getD h 0#32 &&& 256#32 = 0#32) ↔ st.hasFV h = false := by
  obtain ⟨ent, hent, rfl⟩ := node?_eq_some hv
  have hfv : (ConLecheX86.Prove.Store.fld (hdrAt us h) 8 1 = 1) = (ent.hdr.fv = true) :=
    (har.node h ent hent).1.fv
  have hh : st.hasFV h = ent.hdr.fv := by
    simp [Store.hasFV, Store.hdrD, Store.hdr?, hent]
  have hw : BitVec.setWidth 32 (hdrAt us h) = us.getD h 0#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdrAt, BitVec.toNat_setWidth]
    have := (us.getD h 0).isLt
    show (us.getD h 0).toNat % 2 ^ 64 % 2 ^ 32 = (us.getD h 0).toNat
    omega
  rw [← hw, o_and256_iff, hh, hfv]
  simp

omit [XHost] in
/-- `movzwl 2(%r15,%rdi,4)`: the header's range field, bits 16..31 of unit `j`. -/
theorem o_rng32u (us : List (BitVec 32)) (j : Nat) :
    (BitVec.setWidth 32 (BitVec.setWidth 16 (us.getD j 0#32 >>> 16))).toNat =
      ConLecheX86.Prove.Store.fld (hdrAt us j) 16 16 := by
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  show (us.getD j 0#32).toNat / 2 ^ 16 % 2 ^ 16 % 2 ^ 32 = (us.getD j 0#32).toNat % 2 ^ 64 / 2 ^ 16 % 2 ^ 16
  have := (us.getD j 0#32).isLt
  omega

omit [XHost] in
theorem o_lbr_fld {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : ConLecheX86.Prove.Store.fld (hdrAt img.us h) 16 16 = st.lbr h := by
  obtain ⟨ent, hent, hev⟩ := node?_eq_some (ConLecheX86.Link.node?_of_viewE hv)
  have hH := (hok.arena.node h ent hent).1
  rw [hH.lbr]
  simp only [Store.lbr, Store.hdrD, Store.hdr?, hent, Option.map_some, Option.getD_some]

omit [XHost] in
/-- The range field is a 16-bit field. -/
theorem o_lbr_lt {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : st.lbr h < 2 ^ 16 := by
  rw [← o_lbr_fld hok hv]
  unfold ConLecheX86.Prove.Store.fld; exact Nat.mod_lt _ (by decide)

omit [XHost] in
/-- **The three header tests of `infer_body__lout` are the model's `strictCutS`**: F_FVAR clear (`testl $256, 0(%r15,%rdi,4)`), range16 not `65535` (`movzwl 2(%r15,%rdi,4)`,
`cmpl $65535`), range16 `≤ j` (`cmpq %r13, %rax; jbe`). Stated on the header unit `X = us.getD a 0`. -/
theorem lout_cut {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {a : Nat} {v : NodeE}
    (hv : st.viewE? a = some v) (j : Nat) :
    strictCutS st a j = (decide (img.us.getD a 0#32 &&& 256#32 = 0#32) &&
      (decide ((BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD a 0#32 >>> 16))).toNat ≠ 65535) &&
        decide ((BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD a 0#32 >>> 16))).toNat ≤ j))) := by
  have hfv := o_rd_fv2 hok.arena (ConLecheX86.Link.node?_of_viewE hv)
  have hl : (BitVec.setWidth 32 (BitVec.setWidth 16 (img.us.getD a 0#32 >>> 16))).toNat = st.lbr a := by
    rw [o_rng32u, o_lbr_fld hok hv]
  have hlt := o_lbr_lt hok hv
  rw [hl]
  unfold strictCutS fvCut lbrCut satLbr
  have e1 : decide (img.us.getD a 0#32 &&& 256#32 = 0#32) = !st.hasFV a := by
    cases hb : st.hasFV a
    · simp only [Bool.not_false, decide_eq_true_eq]; exact hfv.2 hb
    · simp only [Bool.not_true, decide_eq_false_iff_not]; intro h; rw [hfv.1 h] at hb; exact absurd hb (by decide)
  rw [e1]
  congr 2
  simp only [ne_eq, decide_not, Nat.lt_iff_le_and_ne]
  have : st.lbr a ≤ 65535 := by omega
  simp [this]

omit [XHost] in
/-- `cmpl $65535, %eax; je lslow` not taken: the range field is not `65535`. -/
theorem o_ne65535 {y : BitVec 32} (h : (y == 65535#32) = false) : y.toNat ≠ 65535 := by
  intro e
  have : y = 65535#32 := BitVec.eq_of_toNat_eq (by rw [e]; rfl)
  rw [this] at h
  exact absurd h (by decide)

omit [XHost] in
/-- `cmpq %r13, %rax; jbe lmk` taken (unsigned): the zero-extended range is at most the index. -/
theorem o_ult_sw64 {a : BitVec 64} {y : BitVec 32} (h : BitVec.ult a (BitVec.setWidth 64 y) = false) :
    y.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, BitVec.toNat_setWidth] at h
  have := y.isLt
  omega

omit [XHost] in
/-- `cmpq %r13, %rax; jbe lmk` not taken (unsigned): the zero-extended range is above the index. -/
theorem o_ult_sw64_t {a : BitVec 64} {y : BitVec 32} (h : BitVec.ult a (BitVec.setWidth 64 y) = true) :
    a.toNat < y.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth] at h
  have := y.isLt
  omega

omit [XHost] in
/-- An fvar node's type is a live expression. -/
theorem o_fvar_ty_live {st : Store} (hwf : st.WF) {h i ty : Nat} (hv : st.viewE? h = some (.fvar i ty)) :
    LiveE st ty := by
  have hd := ConLecheX86.Link.decodeE_isSome_of_view hwf hv
  rw [ConLecheX86.Link.decodeE_of_view hwf hv] at hd
  simp only [Option.isSome_map] at hd
  rw [Store.decodeE.eq_def] at hd
  show (st.viewE? ty).isSome = true
  cases hvx : st.viewE? ty with
  | none => rw [hvx] at hd; simp at hd
  | some _ => rfl

/-- An element of the second stack: its place behind the frame's base, and the end of its cell inside the buffer. -/
theorem o_stk_off {bp r : BitVec 64} {nm j : Nat} (hr : r.toNat = j) (hj : j < nm) (hn : nm ≤ 16777217) :
    (bp + BitVec.ofNat 64 nm * 4#64 + r * 4#64 - (bp - 48#64)).toNat + 4 ≤ cOf nm := by
  have e : bp + BitVec.ofNat 64 nm * 4#64 + r * 4#64 - (bp - 48#64) = BitVec.ofNat 64 (4 * nm + 4 * j + 48) := by
    have hr' : r = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq; rw [hr, BitVec.toNat_ofNat]; omega
    rw [hr']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold cOf; omega

set_option maxHeartbeats 4000000 in
theorem r_lout {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nab : Nat} (hnab : nab + 512 ≤ cStackSlack)
    (hab : (ctxCloseC (ConLecheX86.F2.Prove.F7.KView.withEnv W) nab).Meets 0 (Kraken.Labels.label! "ctx_close"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    {npi : Nat} (hnpi : npi + 512 ≤ cStackSlack)
    (hpi : (mkPiK (ConLecheX86.F2.Prove.F7.KView.withEnv W) npi).Meets 0 (Kraken.Labels.label! "st_mk_pi"))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm J cur : Nat) (fvs ss : List Handle)
    (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.lout σc xc φc nm J cur fvs ss w24 w16) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, hlim⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    h13, hmod, hssl, hfwl, hss, hcur, hJ, hn1, hnF, hfv⟩, hpi0⟩ := hpre
  subst hpi0
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw0 : WrOK (s.regs.rbp.toBitVec - 48#64) (cOf nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hr40 : RdOK (s.regs.rbp.toBitVec - 40#64) 8 := RdOK.within_wr hw0 (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cOf; omega)
  have hcur32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf2
  rw [bmem_text W pw hbp]
  simp only [TMem]
  xstep 5
  case ht =>
    rename_i hlt
    have hJ0 : J = 0 := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, h13] at hlt; omega
    subst hJ0
    xcut (.done σc xc φc nm cur false (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
    case pre =>
      refine ⟨⟨hsp, hbp, hlim⟩, ⟨hdf, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
        hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx, ?_, sok_false.1 hcur, by simp [hfwl], by simp [hssl], hn1, hnF⟩
      rw [hmod]
      exact under_ok rfl
    case mem =>
      rw [bmem_text W pw hbp]
      simp only [TMem]
      xsep hm
    all_goals omega
  rename_i hge
  have hJ1 : 1 ≤ J := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt, h13] at hge; omega
  have hidx : (s.regs.r13.toBitVec - 1#64).toNat = J - 1 := by
    rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; omega
  have hsJ : J - 1 < ss.length := by omega
  have hlen : (List.map (BitVec.ofNat 32) ss).length = nm := by rw [List.length_map, hssl]
  have hrs : RdOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 + (s.regs.r13.toBitVec - 1#64) * 4#64) 4 :=
    RdOK.within_wr hw0 (o_stk_off hidx (by omega) (by rw [peelFuel_val] at hnF; omega))
  have hs1 : LiveE σc.store ss[J - 1] := sok_false.1 (hss _ (List.getElem_mem hsJ))
  have hs32 : ss[J - 1] < 2 ^ 32 := hs1.lt32 hrep.1.wf
  have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
    area_buf harea hsp (by unfold cStackSlack at hslack; omega)
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by unfold cOf at hsp; omega
  have hfJ : J - 1 < fvs.length := by omega
  have hflen : (List.map (BitVec.ofNat 32) fvs).length = nm := by rw [List.length_map, hfwl]
  have hrf : RdOK (s.regs.rbp.toBitVec + (s.regs.r13.toBitVec - 1#64) * 4#64) 4 :=
    RdOK.within_wr hw0 (by
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hidx]
      unfold cOf; omega)
  obtain ⟨fi, tyo, hvf⟩ := hfv.ok fvs[J - 1] (List.getElem_mem hfJ)
  obtain ⟨htyo, hf4, htyo32⟩ := fvar_ty_unit hrep.1 hvf
  have hfl : LiveE σc.store fvs[J - 1] := by show (σc.store.viewE? _).isSome = true; rw [hvf]; rfl
  have hf32 : fvs[J - 1] < 2 ^ 32 := hfl.lt32 hrep.1.wf
  obtain ⟨-, ha3, -, -, -⟩ := blive_facts hrep.1 hs1
  have hBw : RdOK s.regs.r15.toBitVec (4 * xc.img.us.length) := hBs ▸ (hacc.of_geom hG).1.2.1
  have hra : (BitVec.setWidth 64 ((ss.map (BitVec.ofNat 32)).getD (s.regs.r13.toBitVec - 1#64).toNat 0#32)).toNat =
      ss[J - 1] := by rw [hidx]; exact rd_stk hsJ hs32
  have hrfv : (BitVec.setWidth 64 ((fvs.map (BitVec.ofNat 32)).getD (s.regs.r13.toBitVec - 1#64).toNat 0#32)).toNat =
      fvs[J - 1] := by rw [hidx]; exact rd_stk hfJ hf32
  have hs32' : (ss[J - 1] : Nat) < 2 ^ 32 := hs32
  have hf32' : (fvs[J - 1] : Nat) < 2 ^ 32 := hf32
  have ha3' : (ss[J - 1] : Nat) + 3 ≤ xc.img.us.length := ha3
  have hf4' : (fvs[J - 1] : Nat) + 4 ≤ xc.img.us.length := hf4
  rw [← hBs]
  bv_hiddenK (xstep 1)
  have hbV : (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) ss).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)).toNat < xc.img.us.length := by rw [hra]; omega
  have hacV : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) ss).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32) * 4#64) 4 := RdOK.within hBw (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_mul, hra]; simp only [BitVec.toNat_ofNat]; omega)
  have hacV2 : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) ss).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32) * 4#64 + 2#64) 2 := RdOK.within hBw (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hra]
    simp only [BitVec.toNat_ofNat]; omega)
  have hbF : (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) fvs).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)).toNat + 3 < xc.img.us.length := by rw [hrfv]; omega
  have hacF : RdOK (s.regs.r15.toBitVec + BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) fvs).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32) * 4#64 + 12#64) 4 := RdOK.within hBw (by
    rw [BitVec.add_assoc, X86WP.bv_add_sub_cancel_left, BitVec.toNat_add, BitVec.toNat_mul, hrfv]
    simp only [BitVec.toNat_ofNat]; omega)
  refine ConLecheX86.F2.Store.Given.wpS_units (B := s.regs.r15.toBitVec) (us := xc.img.us) (by xent) hBw (fun hU => ?_)
  obtain ⟨rv0, av0⟩ := hU.unit0 (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) ss).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)) hbV
  obtain ⟨rvh, avh⟩ := hU.high (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) ss).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)) hbV
  obtain ⟨rf3, af3⟩ := hU.unit 
    (BitVec.setWidth 64 ((List.map (BitVec.ofNat 32) fvs).getD (BitVec.toNat (s.regs.r13.toBitVec - 1#64)) 0#32)) 12 3 rfl hbF
  xrunH hk
  ·
    rename_i _ hb
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hs1
    rw [hra] at hb
    have hc : strictCutS σc.store ss[J - 1] (J - 1) = false := by
      rw [lout_cut hrep.1 hv0]
      have hne : ¬ (xc.img.us.getD ss[J - 1] 0#32 &&& 256#32 = 0#32) := by
        intro e; rw [e] at hb; exact absurd hb (by decide)
      first
        | simp only [hne, decide_false, Bool.false_and]
        | simp [hne]
    clear hb
    have hfa : fvs.toArray[J - 1]? = some fvs[J - 1] := by
      first
        | simp [hfJ]
        | (rw [List.getElem?_toArray]; exact List.getElem?_eq_getElem hfJ)
    have htl : LiveE σc.store tyo := o_fvar_ty_live hrep.1.wf2.toWF hvf
    rw [hBs]
    xcallKF2 hab with ({ y with x := xc, σ := σc, φ := φc, a := (⟨tyo, y.a.d, fvs.take (J - 1)⟩ : CA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CA) (frame := F1)
    case hxi => trivial
    case hxf => exact hfv.nest.take _
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨?_, h12, hidx.trans (by rw [List.length_take]; omega), htl⟩
      rw [hrfv]
      show (BitVec.setWidth 64 (xc.img.us.getD (fvs[J - 1] + 3) 0#32)).toNat = tyo
      rw [BitVec.toNat_setWidth, htyo]
      omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nab + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnab; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
      have hN1 : FvN σ1 y.a.d fvs := hfv.step (hcf.strict hrep) (by first | exact close_store hm1 | exact mkE_store hm1 | exact mkL_store hm1) hext1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrunH hk
      xcallK hpi with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨v1, cur⟩ : HH) } :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, bKCells_eq]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨zx32 hr1 hv1, zx32 hbx hcur32, hl1, (sok_false.1 hcur).ext hext1⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case htop => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + npi + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnpi; omega
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hr2, hl2⟩ := hres2
        replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
        have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG1.trans hgeo2
        have hX2 : ExtC y.σ.store σ2.store := hX1.snoc hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk)
        have hN2 : FvN σ2 y.a.d fvs := hN1.step (hcf.strict hrep1) (by first | exact close_store hm2 | exact mkE_store hm2 | exact mkL_store hm2) hext2
        have hx12 : σc.store.Ext σ2.store := hext1.trans hext2
        have hx12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
        xrunH hk
        xcut (.lout σ2 x2 φ2 nm (J - 1) v2 fvs ss w24 w16)
        case pre =>
          refine ⟨⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
            hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep2, hG2, hX2, by omega, hX2_pk⟩, zx32 hr2 hv2, hidx, ?_, hssl, hfwl,
            fun v hv => (hss v hv).ext hx12, sok_false.2 hl2, by omega, hn1, hnF, hN2⟩, rfl⟩
          rw [hmod]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [take_rev_pred hJ1 hsJ]
          exact under_congr (flagF_congr (lamsOut_step (by rw [lamDom_slow hc hfa hvf]; exact hm1) hm2))
        case mem =>
          rw [bmem_text W pw hbp]
          simp only [TMem, KnotWords]
          xsep hm
        all_goals omega
  ·
    rename_i _ hz hb
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hs1
    rw [hra] at hz hb
    have hc : strictCutS σc.store ss[J - 1] (J - 1) = false := by
      rw [lout_cut hrep.1 hv0, hb]
      have e : (65535#32 : BitVec 32).toNat = 65535 := rfl
      first
        | simp only [e, ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.and_false]
        | simp [e]
    clear hz hb
    have hfa : fvs.toArray[J - 1]? = some fvs[J - 1] := by
      first
        | simp [hfJ]
        | (rw [List.getElem?_toArray]; exact List.getElem?_eq_getElem hfJ)
    have htl : LiveE σc.store tyo := o_fvar_ty_live hrep.1.wf2.toWF hvf
    rw [hBs]
    xcallKF2 hab with ({ y with x := xc, σ := σc, φ := φc, a := (⟨tyo, y.a.d, fvs.take (J - 1)⟩ : CA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CA) (frame := F1)
    case hxi => trivial
    case hxf => exact hfv.nest.take _
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨?_, h12, hidx.trans (by rw [List.length_take]; omega), htl⟩
      rw [hrfv]
      show (BitVec.setWidth 64 (xc.img.us.getD (fvs[J - 1] + 3) 0#32)).toNat = tyo
      rw [BitVec.toNat_setWidth, htyo]
      omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nab + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnab; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
      have hN1 : FvN σ1 y.a.d fvs := hfv.step (hcf.strict hrep) (by first | exact close_store hm1 | exact mkE_store hm1 | exact mkL_store hm1) hext1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrunH hk
      xcallK hpi with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨v1, cur⟩ : HH) } :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, bKCells_eq]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨zx32 hr1 hv1, zx32 hbx hcur32, hl1, (sok_false.1 hcur).ext hext1⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case htop => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + npi + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnpi; omega
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hr2, hl2⟩ := hres2
        replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
        have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG1.trans hgeo2
        have hX2 : ExtC y.σ.store σ2.store := hX1.snoc hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk)
        have hN2 : FvN σ2 y.a.d fvs := hN1.step (hcf.strict hrep1) (by first | exact close_store hm2 | exact mkE_store hm2 | exact mkL_store hm2) hext2
        have hx12 : σc.store.Ext σ2.store := hext1.trans hext2
        have hx12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
        xrunH hk
        xcut (.lout σ2 x2 φ2 nm (J - 1) v2 fvs ss w24 w16)
        case pre =>
          refine ⟨⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
            hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep2, hG2, hX2, by omega, hX2_pk⟩, zx32 hr2 hv2, hidx, ?_, hssl, hfwl,
            fun v hv => (hss v hv).ext hx12, sok_false.2 hl2, by omega, hn1, hnF, hN2⟩, rfl⟩
          rw [hmod]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [take_rev_pred hJ1 hsJ]
          exact under_congr (flagF_congr (lamsOut_step (by rw [lamDom_slow hc hfa hvf]; exact hm1) hm2))
        case mem =>
          rw [bmem_text W pw hbp]
          simp only [TMem, KnotWords]
          xsep hm
        all_goals omega
  ·
    rename_i h1 h2 h3
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hs1
    rw [hra] at h1 h2 h3
    have h2' := o_ne65535 h2
    have h3' := o_ult_sw64 h3
    rw [hidx] at h3'
    have hc : strictCutS σc.store ss[J - 1] (J - 1) = true := by
      rw [lout_cut hrep.1 hv0]
      simp only [h1, ne_eq, h2', not_false_eq_true, h3', decide_true, Bool.and_self]
    clear h1 h2 h3
    rw [hBs]
    xcallK hpi with ({ y with x := xc, σ := σc, φ := φc, a := (⟨ss[J - 1], cur⟩ : HH) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F2)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨hra, zx32 hbx hcur32, hs1, sok_false.1 hcur⟩
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + npi + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnpi; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
      have hN1 : FvN σ1 y.a.d fvs := hfv.step (hcf.strict hrep) (by first | exact close_store hm1 | exact mkE_store hm1 | exact mkL_store hm1) hext1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrunH hk
      xcut (.lout σ1 x1 φ1 nm (J - 1) v1 fvs ss w24 w16)
      case pre =>
        refine ⟨⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
          hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep1, hG1, hX1, by omega, hX1_pk⟩, zx32 hr1 hv1, hidx, ?_, hssl, hfwl,
          fun v hv => (hss v hv).ext hext1, sok_false.2 hl1, by omega, hn1, hnF, hN1⟩, rfl⟩
        rw [hmod]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [take_rev_pred hJ1 hsJ]
        exact under_congr (flagF_congr (lamsOut_step (lamDom_short hc) hm1))
      case mem =>
        rw [bmem_text W pw hbp]
        simp only [TMem, KnotWords]
        xsep hm
      all_goals omega
  ·
    rename_i _ hz hne hb
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hs1
    rw [hra] at hz hne hb
    have hgt : ¬ ((BitVec.setWidth 32 (BitVec.setWidth 16 (xc.img.us.getD ss[J - 1] 0#32 >>> 16))).toNat ≤ J - 1) := by
      have := o_ult_sw64_t hb
      rw [hidx] at this
      omega
    have hc : strictCutS σc.store ss[J - 1] (J - 1) = false := by
      rw [lout_cut hrep.1 hv0]
      first
        | simp only [hgt, decide_false, Bool.and_false]
        | simp [hgt]
    clear hz hne hb
    have hfa : fvs.toArray[J - 1]? = some fvs[J - 1] := by
      first
        | simp [hfJ]
        | (rw [List.getElem?_toArray]; exact List.getElem?_eq_getElem hfJ)
    have htl : LiveE σc.store tyo := o_fvar_ty_live hrep.1.wf2.toWF hvf
    rw [hBs]
    xcallKF2 hab with ({ y with x := xc, σ := σc, φ := φc, a := (⟨tyo, y.a.d, fvs.take (J - 1)⟩ : CA) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) CA) (frame := F1)
    case hxi => trivial
    case hxf => exact hfv.nest.take _
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      refine ⟨?_, h12, hidx.trans (by rw [List.length_take]; omega), htl⟩
      rw [hrfv]
      show (BitVec.setWidth 64 (xc.img.us.getD (fvs[J - 1] + 3) 0#32)).toNat = tyo
      rw [BitVec.toNat_setWidth, htyo]
      omega
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nab + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnab; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      have hG1 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x1 := hG.trans hgeo1
      have hX1 : ExtC y.σ.store σ1.store := hX.snoc hext1
      have hX1_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)
      have hN1 : FvN σ1 y.a.d fvs := hfv.step (hcf.strict hrep) (by first | exact close_store hm1 | exact mkE_store hm1 | exact mkL_store hm1) hext1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrunH hk
      xcallK hpi with ({ y with x := x1, σ := σ1, φ := φ1, a := (⟨v1, cur⟩ : HH) } :
          KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F2)
      case hmem =>
        simp only [KAt, KnotWords, bKCells_eq]
        xent
      case h14 => exact hSs
      case h15 => exact hBs
      case hregs => exact ⟨zx32 hr1 hv1, zx32 hbx hcur32, hl1, (sok_false.1 hcur).ext hext1⟩
      case hrep => exact hrep1
      case hn => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case htop => show φ1 ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
      case hlo => exact hslack
      case hneed => show y.lo.toNat + npi + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnpi; omega
      case hacc => exact hacc.of_geom hG1
      case hxacc => trivial
      case harea => exact harea8
      case hal => exact hal0
      case hdf => first | rfl | exact hdf
      case hend =>
        intro ra' a' s' hg' hm'
        exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
      case hret =>
        intro s2 v2 σ2 x2 φ2 hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        dsimp only at hm2 hres2 hrep2 hgeo2 hext2 hφ2 hext2_pk
        obtain ⟨hr2, hl2⟩ := hres2
        replace hr2 : s2.regs.rax.toBitVec.toNat = v2 := hr2
        have hv2 : v2 < 2 ^ 32 := hl2.lt32 hrep2.1.wf
        have hG2 : KGeom (ConLecheX86.F2.Prove.F7.KView.withEnv W) y.x x2 := hG1.trans hgeo2
        have hX2 : ExtC y.σ.store σ2.store := hX1.snoc hext2
        have hX2_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX1 (.of_ext hext2) hX1_pk hext2_pk)
        have hN2 : FvN σ2 y.a.d fvs := hN1.step (hcf.strict hrep1) (by first | exact close_store hm2 | exact mkE_store hm2 | exact mkL_store hm2) hext2
        have hx12 : σc.store.Ext σ2.store := hext1.trans hext2
        have hx12_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hext2 hext1_pk hext2_pk)
        simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
        xrunH hk
        xcut (.lout σ2 x2 φ2 nm (J - 1) v2 fvs ss w24 w16)
        case pre =>
          refine ⟨⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
            hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep2, hG2, hX2, by omega, hX2_pk⟩, zx32 hr2 hv2, hidx, ?_, hssl, hfwl,
            fun v hv => (hss v hv).ext hx12, sok_false.2 hl2, by omega, hn1, hnF, hN2⟩, rfl⟩
          rw [hmod]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [take_rev_pred hJ1 hsJ]
          exact under_congr (flagF_congr (lamsOut_step (by rw [lamDom_slow hc hfa hvf]; exact hm1) hm2))
        case mem =>
          rw [bmem_text W pw hbp]
          simp only [TMem, KnotWords]
          xsep hm
        all_goals omega

set_option maxHeartbeats 4000000 in
theorem r_pout {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.InferBody.code k) (n : Nat)
    {nlm : Nat} (hnlm : nlm + 512 ≤ cStackSlack)
    (hlm : (mkLIMaxK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nlm).Meets 0 (Kraken.Labels.label! "st_mk_limax"))
    {nso : Nat} (hnso : nso + 512 ≤ cStackSlack)
    (hso : (mkSortK (ConLecheX86.F2.Prove.F7.KView.withEnv W) nso).Meets 0 (Kraken.Labels.label! "st_mk_sort"))
    (hcf : CtxFree (ConLecheX86.F2.Prove.F7.KView.withEnv W))
    (y : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HFD) (R : SepProp) (ra : Int64) (t : MachineData) (pi : Bool) (ty b : Handle)
    (σc : RState) (xc : KImg (ConLecheX86.F2.Prove.F7.KView.withEnv W)) (φc nm J cur : Nat) (fvs ss : List Handle)
    (w24 w16 : BitVec 64) :
    (cuts L W K P pw n y R ra t pi ty b).Region ((armC L W K pi P n).Outcome 0 y R ra t)
      (.pout σc xc φc nm J cur fvs ss w24 w16) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hbp, hlim⟩, ⟨hdf, hkept, h14, h15, h12, hent, hf, hd32, hview, hacc⟩, ⟨hrep, hG, hX, hφ, hX_pk⟩, hbx,
    h13, hmod, hssl, hfwl, hss, hcur, hJ, hn1, hnF, hfv⟩, hpi0⟩ := hpre
  obtain ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64, hi32⟩ := hent
  have hBs : s.regs.r15.toBitVec = y.B := by rw [h15]; exact hB
  have hSs : s.regs.r14.toBitVec = y.S := by rw [h14]; exact hS
  have hrsp := s.regs.rsp.toBitVec.isLt
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + 48 := by
    rw [hbp, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw0 : WrOK (s.regs.rbp.toBitVec - 48#64) (cOf nm) := harea.2.2.within (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cStackSlack at hslack; omega)
  have hr40 : RdOK (s.regs.rbp.toBitVec - 40#64) 8 := RdOK.within_wr hw0 (by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold cOf; omega)
  have hcur32 : cur < 2 ^ 32 := hcur.lt32 hrep.1.wf2
  rw [bmem_text W pw hbp]
  simp only [TMem]
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ1
  · subst hJ0
    xrun hk
    all_goals try (
      rename_i hc
      exfalso
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt, h13] at hc
      try omega
      done)
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
      area_buf harea hsp (by unfold cStackSlack at hslack; omega)
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by unfold cOf at hsp; omega
    xcallK hso with ({ y with x := xc, σ := σc, φ := φc, a := cur } : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) Handle)
      (frame := F0)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs => exact ⟨zx32 hbx hcur32, by subst hpi0; exact sok_true.1 hcur⟩
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nso + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnso; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := hl1.lt32 hrep1.1.wf
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrun hk
      xcut (.done σ1 x1 φ1 nm v1 false (fvs.map (BitVec.ofNat 32)) (ss.map (BitVec.ofNat 32)) w24 w16)
      case pre =>
        refine ⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
          hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep1, hG.trans hgeo1, hX.snoc hext1, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)⟩, zx32 hr1 hv1, ?_, hl1,
          by simp [hfwl], by simp [hssl], hn1, hnF⟩
        rw [hmod]
        subst hpi0
        rw [if_pos (rfl : true = true), List.take_zero, List.reverse_nil]
        exact under_ok (flagF_of (pisTail_done.trans hm1))
      case mem =>
        rw [bmem_text W pw hbp]
        simp only [TMem, KnotWords]
        xsep hm
      all_goals omega
  · have hidx : (s.regs.r13.toBitVec - 1#64).toNat = J - 1 := by
      rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; omega
    have hsJ : J - 1 < ss.length := by omega
    have hlen : (List.map (BitVec.ofNat 32) ss).length = nm := by rw [List.length_map, hssl]
    have hrs : RdOK (s.regs.rbp.toBitVec + BitVec.ofNat 64 nm * 4#64 + (s.regs.r13.toBitVec - 1#64) * 4#64) 4 :=
      RdOK.within_wr hw0 (o_stk_off hidx (by omega) (by rw [peelFuel_val] at hnF; omega))
    xrun hk
    all_goals try (
      rename_i hc
      exfalso
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq, h13] at hc
      try omega
      done)
    have harea8 : StackArea y.lo (s.regs.rsp.toBitVec - 8#64) :=
      area_buf harea hsp (by unfold cStackSlack at hslack; omega)
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by unfold cOf at hsp; omega
    have hs1 : LiveL σc.store ss[J - 1] := by subst hpi0; exact sok_true.1 (hss _ (List.getElem_mem hsJ))
    have hs32 : ss[J - 1] < 2 ^ 32 := LiveL_lt32 hrep.1.wf2 hs1
    xcallK hlm with ({ y with x := xc, σ := σc, φ := φc, a := (⟨ss[J - 1], cur⟩ : HH) } :
        KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) HH) (frame := F1)
    case hmem =>
      simp only [KAt, KnotWords, bKCells_eq]
      xent
    case h14 => exact hSs
    case h15 => exact hBs
    case hregs =>
      exact ⟨by rw [hidx]; exact rd_stk hsJ hs32, zx32 hbx hcur32, hs1, by subst hpi0; exact sok_true.1 hcur⟩
    case hrep => exact hrep
    case hn => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case htop => show φc ≤ fuelTop; unfold fuelTop at hφt ⊢; omega
    case hlo => exact hslack
    case hneed => show y.lo.toNat + nlm + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hslack hnlm; omega
    case hacc => exact hacc.of_geom hG
    case hxacc => trivial
    case harea => exact harea8
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      exact Runs.done (Or.inl (ConLecheX86.F2.Prove.F7.rmC.out_end_of (ConLecheX86.F2.Prove.F7.KView.withEnv W) hg' h14 h15 hkept (bend_any hm' (by xent))))
    case hret =>
      intro s1 v1 σ1 x1 φ1 hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      dsimp only at hm1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      obtain ⟨hr1, hl1⟩ := hres1
      replace hr1 : s1.regs.rax.toBitVec.toNat = v1 := hr1
      have hv1 : v1 < 2 ^ 32 := LiveL_lt32 hrep1.1.wf2 hl1
      simp only [KAt, KnotWords, bKCells_eq, sepConj_assoc]
      xrun hk
      xcut (.pout σ1 x1 φ1 nm (J - 1) v1 fvs ss w24 w16)
      case pre =>
        refine ⟨⟨⟨hsp, hbp, hlim⟩, ⟨rfl, hkept, h14, h15, h12, ⟨hS, hB, hal, hlimt, harea, hslack, hφn, hφt, hd64,
          hi32⟩, hf, hd32, hview, hacc⟩, ⟨hrep1, hG.trans hgeo1, hX.snoc hext1, by omega, (ConLecheX86.F2.Prove.F7.KPadsKept.transC hX (.of_ext hext1) hX_pk hext1_pk)⟩, zx32 hr1 hv1, hidx, ?_,
          hssl, hfwl, fun v hv => (hss v hv).ext hext1, by subst hpi0; exact sok_true.2 hl1, by omega, hn1, hnF,
          hfv.step (hcf.strict hrep) (by first | exact close_store hm1 | exact mkE_store hm1 | exact mkL_store hm1) hext1⟩, hpi0⟩
        rw [hmod]
        subst hpi0
        rw [if_pos (rfl : true = true), if_pos (rfl : true = true), take_rev_pred hJ1 hsJ]
        exact under_congr (flagF_congr (pisTail_step hm1))
      case mem =>
        rw [bmem_text W pw hbp]
        simp only [TMem, KnotWords]
        xsep hm
      all_goals omega

end

end ConLecheX86.F2.Prove.F7.Infer.Body.Bind.Out
