-- Holds text of con-agua (https://github.com/leanprover/con-agua, commit 1dece27ea7fc; Apache License 2.0: LICENSES/con-agua-LICENSE), changed.
import ConLecheX86.F2.Prove.F9.PinsC.SubstMemo
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.DivModPinVariant
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.F2.Compose.Bridge.FreshFromDef
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.ArmsBase2
import ConLecheX86.F2.Prove.F9.ArmsIface2
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Bridge
import ConLecheX86.F2.Prove.F9.PinsC.DmGuardsIface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllIface
import ConLecheX86.F2.Prove.Pins.Fresh
import ConLecheX86.F2.Prove.Pins.View
import ConLecheX86.F2.Prove.PinsC16.F9.PinsC.PinsV
import ConLecheX86.F2.Prove.PinsC16.ReadSpec
import ConLecheX86.F2.Prove.PinsC16.Spec
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.PinsC16.F9.PinsC.PinsVR
open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclCells)

namespace ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.C16

open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin
/-! ## Word lists -/

/-- A word list cut at word `j` (the second part's address `B`). -/
theorem words_cut (a : BitVec 64) (ws : List (BitVec 64)) (j : Nat) (hj : j ≤ ws.length) (B : BitVec 64)
    (hB : B = a + BitVec.ofNat 64 (8 * j)) :
    (a ↦₆₄* ws) = (a ↦₆₄* ws.take j) ∗ (B ↦₆₄* ws.drop j) := by
  conv => lhs; rw [← List.take_append_drop j ws]
  rw [ConLecheX86.WordArrays.pointsToWords64_append, List.length_take, Nat.min_eq_left hj, hB]

/-- ST (12 u32) and SP (8 u32) of the frame as one u32 list. -/
theorem stsp_join (a : BitVec 64) (stw spw : List (BitVec 32)) (h : stw.length = 12) (Z : SepProp) :
    X86WP.Heap.pointsToWords32 a stw ∗ X86WP.Heap.pointsToWords32 (a + 48#64) spw ∗ Z =
      X86WP.Heap.pointsToWords32 a (stw ++ spw) ∗ Z := by
  rw [X86WP.Heap.WordList.words32_append, h, sepConj_assoc]

/-- SP slot `n` written in the joined list. -/
theorem stsp_set (stw spw : List (BitVec 32)) (h : stw.length = 12) (n : Nat) (w : BitVec 32) :
    (stw ++ spw).set (n + 12) w = stw ++ spw.set n w := by
  rw [List.set_append_right _ _ (by lia), h, Nat.add_sub_cancel]

/-! ## The loop's reads -/

theorem rd_name (dw : List (BitVec 64)) (j n : Nat) (h : (dw.getD (j + 1) 0#64).toNat % 2 ^ 32 = n) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 ((dw.drop j).getD 1 0#64))).toNat = n := by
  simp only [BitVec.toNat_setWidth, List.getD_eq_getElem?_getD, List.getElem?_drop] at h ⊢
  rw [← h]; lia

theorem rd_val (dw : List (BitVec 64)) (j v : Nat) (h : (dw.getD (j + 2) 0#64).toNat / 2 ^ 32 = v) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 ((dw.drop j).getD 2 0#64 >>> 32))).toNat = v := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, List.getD_eq_getElem?_getD,
    List.getElem?_drop] at h ⊢
  have := ((dw[j + 2]?).getD 0#64).isLt
  rw [← h]; lia

theorem rd_prf (recs : List (BitVec 64)) (b i e : Nat) (r12 : BitVec 64) (hr : r12 = BitVec.ofNat 64 i)
    (hi : i ≤ 8) (hw : recs.getD (b + 4 + i) 0#64 = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32
      ((recs.drop b).getD ((r12 * 8#64 + 32#64).toNat / 8) 0#64))).toNat = e := by
  have e1 : (r12 * 8#64 + 32#64).toNat / 8 = i + 4 := by subst hr; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at hw ⊢
  rw [show b + (i + 4) = b + 4 + i by lia, hw]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

/-! ## The parsed proofs decode -/

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ a ∈ l, ∃ b, f a = some b
  | [], _, _ => by intro a ha; simp at ha
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr, rfl⟩ := h
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨b, hb⟩
    · exact mapM_some_mem hr a' ha'

theorem decSet_prf {st : Store} {q : Pins.PinSetH} {nsF2 : _}
    (h : ConLecheX86.Model.Pins.decSet st q = some nsF2) (f : Nat) :
    ∀ e ∈ q.proofs.getD f [], ∃ E, st.decodeE e = some E := by
  unfold ConLecheX86.Model.Pins.decSet at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, proofs, hpr, _⟩ := h
  intro e he
  rw [List.getD_eq_getElem?_getD] at he
  cases hf : q.proofs[f]? with
  | none => rw [hf] at he; simp at he
  | some l =>
    rw [hf, Option.getD_some] at he
    obtain ⟨_, hl⟩ := mapM_some_mem hpr l (List.mem_of_getElem? hf)
    exact mapM_some_mem hl e he

variable [XHost] {A : ArmsIR}

theorem prf_dec {σ : DS A.C} (hds : PinsDSOKR A σ) {k : Nat} {q : Pins.PinSetH}
    (hq : σ.pst.parsed[k]? = some q) (f : Nat) : ∀ e ∈ prfOf q f, ∃ E, (stOR A σ).decodeE e = some E := by
  obtain ⟨-, hinv, -, -⟩ := hds
  obtain ⟨-, hsz, hdec⟩ := hinv
  have hk : k < σ.pst.parsed.size := by
    rcases Nat.lt_or_ge k σ.pst.parsed.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; simp at hq
  have he : σ.pst.parsed[k] = q := by
    rw [Array.getElem?_eq_getElem hk] at hq; exact Option.some.inj hq
  have h := hdec k hk
  rw [he, List.getElem?_eq_getElem (by lia)] at h
  exact decSet_prf h f

/-! ## The code's walks are the model's one walk -/

omit [XHost] in
theorem scaList_DM_eq (n r : Nat) : ∀ (es : List Nat) (st : Store),
    DivModPin.scaList n r es st = DivModPinVar.scaList n r es st
  | [], _ => rfl
  | e :: es, st => by
    simp only [DivModPin.scaList, DivModPinVar.scaList]
    cases scaM n r st e with
    | none => rfl
    | some p =>
      obtain ⟨h, st₁⟩ := p
      simp only
      rw [scaList_DM_eq n r es st₁]
      cases DivModPinVar.scaList n r es st₁ with
      | none => rfl
      | some p => rfl

omit [XHost] in
/-- **The subst loop's end, model side**: the code's walks of the op's proofs answered `sps` at `st'`; the model's
one walk `substConstAllListH` gives the same (SubstMemo), and the rest is `afterSps` at the store they left. -/
theorem afterHits_end {C : CoreI} (d : MD) (rd : RD) {prfs sps : List Handle} {s : C.CS} {st' : Store}
    {Nn : Name} {Rr : Expr}
    (hwf : (C.store s).WF) (dc : (C.store s).decodeN d.c = some Nn) (dv : (C.store s).decodeE d.val = some Rr)
    (h : DivModPin.scaList d.c d.val prfs (C.store s) = some (sps, st')) :
    afterHits C d rd prfs s = afterSps C d rd sps (C.withStore s st') := by
  rw [scaList_DM_eq, DivModPinVar.scaList_eq_F prfs hwf dc dv, ← substConstAllListH_eq_F hwf dc dv] at h
  have hl : C.liftStore (NatPins.substConstAllListHF2 d.c d.val prfs) s = .ok (sps, C.withStore s st') := by
    simp only [CoreI.liftStore, h]
  unfold afterHits
  simp only [bind, StateT.bind, hl]
  rfl

omit [XHost] in
theorem scaList_DM_succ {n r : Nat} {es : List Nat} {i : Nat} (hi : i < es.length) {st st₁ st₂ : Store}
    {hs : List Nat} {e' : Nat} (h1 : DivModPin.scaList n r (es.take i) st = some (hs, st₁))
    (h2 : scaM n r st₁ es[i] = some (e', st₂)) :
    DivModPin.scaList n r (es.take (i + 1)) st = some (hs ++ [e'], st₂) := by
  rw [scaList_DM_eq] at h1 ⊢
  exact DivModPinVar.scaList_take_succ hi h1 h2

omit [XHost] in
/-- A decoding expression handle is a node of the store, an expression node. -/
theorem dec_nodes {st : Store} {h : Handle} {E : Expr} (hd : st.decodeE h = some E) :
    (∃ ent, st.nodes[h]? = some ent) ∧ ∃ w, st.node? h = some (.e w) := by
  refine ⟨Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_nodes_of_decodeE (by rw [hd]; rfl)), ?_⟩
  cases hv : st.viewE? h with
  | none => rw [Store.decodeE.eq_def, hv] at hd; cases hd
  | some w => exact ⟨w, ConLecheX86.Link.node?_of_viewE hv⟩

/-! ## The cells' access facts after a store step -/

theorem qacc_make {T : Tables2} {x x' : QX T} (h : MakeStep x x') (hq : QAcc x) : QAcc x' := by
  obtain ⟨a1, b1, ⟨-, g1, -, -⟩, -, -, i1, h1, -, -, w1, -, t1, -⟩ := h
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  refine ⟨?_, t1 q2, ?_, ?_, ?_⟩
  · rw [a1, b1]; exact q1.of_grow g1
  · rw [i1]; exact q3
  · rw [a1, h1]; exact q4
  · rw [w1, a1]; exact q5

set_option maxHeartbeats 4000000 in
/-- **The subst loop** (cut `subst` of round `r`, `i` proofs done): to cut `subst (i + 1)`, to cut `guards` at
`i = np`, or a give-up of `subst_const_all`. -/
theorem r_subst {T : Tables2} {W : BitVec 64} {k : Nat} (hk : XInfixAt code k)
    (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint)
    (R : SepProp) (ra : Int64) (t : MachineData)
    (N : Name) (f : Nat) (σ : DS A.C) (g : A.G) (stS : List (List Handle × Handle)) (r : Nat)
    (q : Pins.PinSetH) (x0 xq : QX T) (recs : List (BitVec 64)) (F : SepProp) (i : Nat) (sps : List Handle)
    (stw spw : List (BitVec 32))
    (hargs : (divModCR A).args x t) (hacc : (divModCR A).acc x t)
    (hV : PinsVIR A T W) (hGE : GrowsExt A) (hL : CoreLaws A.C)
    (hal16 : t.regs.rsp.toBitVec.toNat % 16 = 8)
    (hSA : (substConstAllC T).Meets 0 (Kraken.Labels.label! "subst_const_all")) :
    (cuts A T W x cv v hh R ra t).Region ((divModCR A).Outcome 0 x R ra t)
      (.subst N f σ g stS r q x0 xq recs F i sps stw spw) := by
  xenter hk
  obtain ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hK, hr8, hpq, hbp, hST, hspw, hplen, hstS, hr12, hi, hsl, hspj,
    hSR, hMS, hrep, hqacc, hmemo, hsca, hW, hEx, hds⟩ := hpre
  obtain ⟨h14t, h15t, ⟨⟨hdi, hk32, hrec⟩, cv', v', h', hr', hnm⟩, hloA, hneed⟩ := hargs
  obtain ⟨⟨hAcc, hDAcc⟩, harea⟩ := hacc
  have hSR' := hSR
  obtain ⟨hsplit, hRok, hWfit, hWacc, hxS, hxB, hxst, hxV, hxlo, hrep0, hqacc0, hclC, hclM⟩ := hSR'
  have e14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  have e15 : s.regs.r15.toBitVec = x.B := by rw [h15]; exact h15t
  have hlo2 : x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hfp : (fpOf t).toNat = t.regs.rsp.toBitVec.toNat - 136 := by
    simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hwF : WrOK s.regs.rsp.toBitVec 144 := by
    rw [hsp]
    refine harea.2.2.within ?_
    have e : (fpOf t - x.lo).toNat = (fpOf t).toNat - x.lo.toNat := by
      simp only [fpOf] at hfp ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have := harea.1
    lia
  have hspn : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 136 := by rw [hsp, hfp]
  obtain ⟨hkn, hshape, hrecAt, -⟩ := hrec
  rw [hK.hrec] at hrecAt
  obtain ⟨-, ⟨hname, -, -⟩, hval, -⟩ := hrecAt
  have hdl : 4 * x.a.k + 4 ≤ x.d.dw.length := by
    obtain ⟨h1, h2, -⟩ := hshape; lia
  have hB : s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (8 * (4 * x.a.k)) := by
    rw [hbx]; congr 2; lia
  have hrdB : RdOK s.regs.rbx.toBitVec 24 := by
    refine RdOK.within hDAcc.2.1 ?_
    rw [hB, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    obtain ⟨h1, h2, h3⟩ := hshape
    rw [Nat.mod_eq_of_lt (by lia)]; lia
  have hf8 := hK.f8
  have hob := DivModPinVar.opblk_ok hRok hpq (Nat.lt_of_lt_of_le hf8 (by decide))
  have hlen : recs.length = 2048 := hRok.1
  have hbl := DivModPinVar.blkW_lt hr8 (Nat.lt_of_lt_of_le hf8 (by decide)) (j := 0) (by lia)
  have hE : s.regs.rbp.toBitVec = W + BitVec.ofNat 64 (8 * DivModPinVar.blkW r f) :=
    hbp.trans (DivModPinVar.blkAddr_eq W r f)
  have hWa : WrOK W (8 * 2048) := hWacc hAcc
  have hrdP : RdOK s.regs.rbp.toBitVec 1024 := by
    refine RdOK.within_wr hWa ?_
    rw [hE]; simp only [DivModPinVar.blkW] at hbl ⊢; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hr12n : s.regs.r12.toBitVec.toNat = i := by
    rw [hr12, BitVec.toNat_ofNat]; lia
  have hr12le : s.regs.r12.toBitVec.toNat ≤ 8 := by lia
  have hdl3 : 3 ≤ (x.d.dw.drop (4 * x.a.k)).length := by rw [List.length_drop]; lia
  have hlB : 16 ≤ (recs.drop (DivModPinVar.blkW r f)).length := by
    rw [List.length_drop]; simp only [DivModPinVar.blkW] at hbl ⊢; lia
  have hl20 : 20 = (stw ++ spw).length := by rw [List.length_append, hST.1, hspw]
  show wpS b6 _ _ s (Satisfies _)
  simp only [StackCells, FrameCells, DeclCells]
  rw [← hsp, stsp_join _ stw spw hST.1, words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB,
    words_cut W recs (DivModPinVar.blkW r f) (by lia) _ hE]
  xrun hk
  · rename_i hge0
    have hge : (prfOf q f).length ≤ i := by
      have h1 : ¬ (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat < (npW (prfOf q f)).toNat := by
        simpa [BitVec.ult] using hge0
      simp only [BitVec.toNat_setWidth, npW, BitVec.toNat_ofNat, hr12n] at h1
      lia
    have hieq : i = (prfOf q f).length := by lia
    obtain ⟨g', hV2, hgr, hfv, hlo'⟩ := hclM xq hMS hrep
    obtain ⟨hdN, Ev, hdV⟩ := Keep.decs A hGE hK
    rw [List.take_of_length_le hge] at hsca
    have hWh : Whole A x cv v hh = afterSps A.C (mdOf A x cv v N stS)
        (rdOf r σ.pst (x.σ.pins.drop (r + 1)) q f) sps (withStR A σ xq.st).core :=
      hW.trans (afterHits_end _ _ hds.2.2.2.toWF hdN hdV hsca)
    have hK' : Keep A x cv v hh N f (withStR A σ xq.st) g' := keep_step hK rfl hgr hlo' hfv
    xcut (.guards N f (withStR A σ xq.st) g' stS r q sps stw spw)
    · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx⟩, hK', ⟨hr8, hpq, hbp, hST, ⟨hspw, by lia,
        fun j hj => hspj j (by lia)⟩, by lia⟩, hstS, hWh, ExOK.of_eq (hL.sw _ _).symm hEx⟩
    · simp only [MemC, ACellsR]
      rw [show npW sps = npW (prfOf q f) by simp only [npW, hsl, hieq]]
      refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hV2))) ?_
      simp only [StackCells, FrameCells, DeclCells]
      rw [← hsp, stsp_join _ stw spw hST.1, words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB,
        words_cut W recs (DivModPinVar.blkW r f) (by lia) _ hE]
      xsep hm
    · lia
  · rename_i hlt0
    have hlt : i < (prfOf q f).length := by
      have h1 : (BitVec.setWidth 32 s.regs.r12.toBitVec).toNat < (npW (prfOf q f)).toNat := by
        simpa [BitVec.ult] using hlt0
      simp only [BitVec.toNat_setWidth, npW, BitVec.toNat_ofNat, hr12n] at h1
      lia
    have hr12lt : s.regs.r12.toBitVec.toNat < 8 := by lia
    have hwfσ : (stOR A σ).WF := hds.2.2.2.toWF
    obtain ⟨Ee, hEe⟩ := prf_dec hds hpq f _ (List.getElem_mem hlt)
    obtain ⟨⟨ent, hent⟩, -⟩ := dec_nodes hEe
    have he32 : (prfOf q f)[i] < 2 ^ 32 := lt_2_32_of_node hwfσ hent
    have hext : (stOR A σ).Ext xq.st := by rw [← hxst]; exact hMS.2.2.1.1
    obtain ⟨hdN, Ev, hdV⟩ := Keep.decs A hGE hK
    have hdNq := ConLecheX86.Link.decodeN_ext hext hdN
    have hdVq := ConLecheX86.Link.decodeE_ext hext hdV
    have hdEq := ConLecheX86.Link.decodeE_ext hext hEe
    have hloq : xq.lo = x.lo := by rw [hMS.2.2.2.2.2.2.2.2.2.2.1, hxlo]
    have hSq : xq.S = x.S := by rw [hMS.1, hxS]
    have hBq : xq.B = x.B := by rw [hMS.2.1, hxB]
    have hn32 : cv.name < 2 ^ 32 := hname ▸ Nat.mod_lt _ (by decide)
    have hv32 : v < 2 ^ 32 := by
      have h2 : (x.d.dw.getD (4 * x.a.k + 2) 0#64).toNat < 2 ^ 32 * 2 ^ 32 := by
        rw [← Nat.pow_add]; exact (x.d.dw.getD (4 * x.a.k + 2) 0#64).isLt
      exact hval ▸ Nat.div_lt_of_lt_mul h2
    have hstk0 : StackAt 0 (s.regs.rsp.toBitVec - 8) := by
      have h1 := harea.below (n := 144) (by lia)
      have h2 := h1.guard (slack := 0) (by
        have : (t.regs.rsp.toBitVec - BitVec.ofNat 64 144).toNat = t.regs.rsp.toBitVec.toNat - 144 := by
          ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        lia)
      have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by
        rw [hsp]; simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e]; exact h2
    xcallHe hSA with (⟨xq, ⟨cv.name, v, (prfOf q f)[i]⟩⟩ : QArgs T SC0Args) (frame := Fw)
    case hmem =>
      simp only [substConstAllC, sC, sigSCA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64,
        memRegion_zero, emp_sepConj]
      rw [hloq]
      xent
    case hd => lia
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => exact hdf
    case hargs =>
      simp only [substConstAllC, sC, sigSCA, sigSC0, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨by rw [e14, hSq], by rw [e15, hBq], ⟨⟨rd_name x.d.dw (4 * x.a.k) cv.name hname,
        rd_val x.d.dw (4 * x.a.k) v hval,
        rd_prf recs (DivModPinVar.blkW r f) i _ s.regs.r12.toBitVec hr12 (by lia) (hob.2.2.2.2.2.1 i hlt) he32,
        hn32, hv32, (dec_nodes hdEq).1, (dec_nodes hdVq).2⟩, by rw [hdNq]; rfl, by rw [hdVq]; rfl, hmemo⟩,
        hrep, ?_⟩
      rw [hloq]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    case hacc =>
      simp only [substConstAllC, sC, sigSCA, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hqacc hAcc, trivial, ?_⟩
      rw [hloq]
      show StackArea x.lo (s.regs.rsp.toBitVec - 8)
      have h1 := harea.below (n := 144) (by lia)
      have e : s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 144 := by
        rw [hsp]; simp only [fpOf]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [e]; exact h1
    case hstk => exact hstk0
    case hend =>
      intro ra' a' s' hg hm'
      refine Runs.done (Or.inl (Or.inr ⟨?_, by xdrop hm'⟩))
      exact hg.trans (by simp only [callEntry, Reg64s.set64]; exact h14)
        (by simp only [callEntry, Reg64s.set64]; exact h15) (by simp only [callEntry]; exact hkept)
    case hret =>
      intro s2 _
      simp only [substConstAllC, sC, sigSCA, memRegion_zero, emp_sepConj]
      refine ConLecheX86.Prove.F9.Decl.wpS_open1r (fun x' hx' => ?_)
      obtain ⟨hMS', hrep', hgen', hmemo', hsca'⟩ := hx'
      have hrax : scaM cv.name v xq.st (prfOf q f)[i] = some (s2.regs.rax.toBitVec.toNat, x'.st) := hsca'
      have hwfq : xq.st.WF := hrep.img.wf
      have hwf' : x'.st.WF := hrep'.img.wf
      have hF : substAllF cv.name v xq.st (prfOf q f)[i] = some (s2.regs.rax.toBitVec.toNat, x'.st) := by
        rw [← scaM'_eq_F hwfq hdNq hdVq]; exact hrax
      obtain ⟨-, hd'⟩ := substAllF_spec hwfq hdNq hdVq hdEq hF
      obtain ⟨⟨ent', hent'⟩, hnd'⟩ := dec_nodes hd'
      have hrax32 : s2.regs.rax.toBitVec.toNat < 2 ^ 32 := lt_2_32_of_node hwf' hent'
      xrun hk
      xcut (.subst N f σ g stS r q x0 x' recs F (i + 1) (sps ++ [s2.regs.rax.toBitVec.toNat]) stw
        (spw.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)))
      · refine ⟨⟨hsp, h14, h15, rfl, hkept, hbx⟩, hK, hr8, hpq, hbp, hST, hspw,
          hplen, hstS, ?_, hlt, by simp [hsl], ?_, hSR,
          DivModPinVar.makeStep_trans hMS hrep.img hMS', hrep', fun hA => qacc_make hMS' (hqacc hA), hmemo',
          scaList_DM_succ hlt hsca hrax, hW, (hEx.ext hMS'.2.2.1.1).snoc_sps hnd', hds⟩
        · rw [hr12]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · intro j hj
          rcases Nat.lt_or_ge j i with hji | hji
          · have h1 : (spw.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)).getD j 0#32 = spw.getD j 0#32 := by
              simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (by lia)]
            have h2 : (sps ++ [s2.regs.rax.toBitVec.toNat]).getD j 0 = sps.getD j 0 := by
              simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by lia)]
            rw [h1, h2]; exact hspj j hji
          · have hj' : j = i := by lia
            rw [hj']
            have h1 : (spw.set i (BitVec.setWidth 32 s2.regs.rax.toBitVec)).getD i 0#32 =
                BitVec.setWidth 32 s2.regs.rax.toBitVec := by
              simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_set_self (by lia)]; rfl
            have h2 : (sps ++ [s2.regs.rax.toBitVec.toNat]).getD i 0 = s2.regs.rax.toBitVec.toNat := by
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by lia), hsl, Nat.sub_self]; rfl
            rw [h1, h2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hrax32]
      · simp only [StackCells, FrameCells, DeclCells]
        rw [← hsp, stsp_join _ stw _ hST.1, words_cut x.d.db x.d.dw (4 * x.a.k) (by lia) _ hB,
          words_cut W recs (DivModPinVar.blkW r f) (by lia) _ hE, ← stsp_set stw spw hST.1]
        rw [hr12n, hloq] at hm
        xsep hm
      · lia

end

end ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPinV
