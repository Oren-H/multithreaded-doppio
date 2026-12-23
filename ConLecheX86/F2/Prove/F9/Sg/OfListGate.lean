import ConLecheX86.F2.Prove.F9.Sg.OfListGateC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclAcc DeclCells DeclImg)
open ConLecheX86.Model.StrGate
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws GrowsExt)

namespace ConLecheX86.F2.Prove.F9.Sg.OfList

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hL : CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hGE : GrowsExt A) (hG : GateSlots)
  (hLF : LitFlagsSpec A.C)
  (hTk : ∀ (σ : DS A.C) (c v u : Handle), c ≠ 0 → LiveNR A σ c → LiveER A σ v → u ≠ 0 → LiveER A σ u →
    TaskOK A σ (taskO c v u))
  (hF9 : ∀ k : Task, k.f = 9 → FldOK k ofListFld)
  (hNS : (natShapeA A).Meets 0 (Kraken.Labels.label! "nat_shape"))
  (hF0 : (field0A A).Meets 0 (Kraken.Labels.label! "field0_ok"))
  (hTb : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
  (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
  (hSu : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hDq : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh) (env : Env)
  (hw : (stOR A x.σ).WF) (hV0 : EnvOKV (stOR A x.σ) (A.fv x.σ x.g) env)
  {hs : List (BitVec 32)} (hpins : ConLecheX86.Prove.F9.Pin.PinsOK (stOR A x.σ) hs)
  (hN : (stOR A x.σ).decodeN cv.name = some stringOfListName ∨ (stOR A x.σ).decodeN cv.name = some charOfNatName)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (ofListGateA A).args x t.noMem)
  (hacc : (ofListGateA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hGE hG hLF hTk hF9 hNS hF0 hTb hSE hSu hDq hrec hw hV0 hpins hN hargs hacc hal in
set_option maxHeartbeats 4000000 in
theorem r_entry : (cuts x cv v hh env R ra t).Region ((ofListGateA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨rfl, hdf⟩ := hpre
  have hargs' := hargs
  have hacc' := hacc
  obtain ⟨h14t, h15t, ⟨⟨hdi, hk32, hkn, hsh, hrecat, hlive⟩, -⟩, hlo, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  change StackArea x.lo s.regs.rsp.toBitVec at hsa
  change s.regs.r14.toBitVec = x.S at h14t
  change s.regs.r15.toBitVec = x.B at h15t
  change s.regs.rdi.toBitVec = BitVec.ofNat 64 x.a.k at hdi
  change x.lo.toNat + 2048 ≤ s.regs.rsp.toBitVec.toNat at hneed
  rw [hrec] at hrecat hlive
  obtain ⟨⟨hlnm, hlty⟩, hlv⟩ := hlive
  have hst : GStk x.lo s 104 (s.regs.rsp.toBitVec - 104#64) := g_stk rfl hal (by decide) hsa (by omega)
  have hrd := hst.rd
  have hwr := hst.wr
  obtain ⟨nm, lp, ty, vl, cnt, hdnm, hdty, hdvl, hdcnt, hrb, hrbb, hrds⟩ := drd_of hkn hsh hrecat hA.2
  clear hrecat hsh hkn
  have hSw := hA.2.1
  rw [show (ofListGateA A).pre x s.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl,
    frame_split x.lo s.regs.rsp.toBitVec (by omega)]
  have hS1 : RdOK (s.regs.r14.toBitVec + 1080#64) 8 := by rw [h14t]; exact (X86WP.RdOK.of_wr hSw).sub 1080 8 (by decide)
  have hS2 : RdOK (s.regs.r14.toBitVec + 1112#64) 8 := by rw [h14t]; exact (X86WP.RdOK.of_wr hSw).sub 1112 8 (by decide)
  xrun hk
  refine wpS_rd (a := s.regs.r14.toBitVec + 1080#64)
    (by rw [h14t]; exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ x.g _))).1) (fun d0 => ?_)
  xrun hk
  clear d0
  rw [rec_addr hdi hk32]
  obtain ⟨rb, hrbe⟩ : ∃ rb, x.d.db + BitVec.ofNat 64 (32 * x.a.k) = rb := ⟨_, rfl⟩
  rw [hrbe] at hrb hrds ⊢
  obtain ⟨Fm, hFm⟩ : ∃ Fm, Fm = Fr ra s (memRegion (s.regs.rsp.toBitVec - 104#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 100#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 4 ∗
      memRegion (s.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 88#64) 8) := ⟨_, rfl⟩
  refine rd_slotN hP hlo hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := x.g) (by xent) h14t 21 8276
    (by decide) (by decide) hG.nChar (fun w1 hw1 hl1 ha1 hd1 => ?_)
  refine rd_slotE hP hlo hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := x.g) (by xent) h14t 73 8484
    (by decide) (by decide) hG.eType (fun w2 hw2 hl2 ha2 hd2 => ?_)
  xld hd1 ha1
  xrun hk
  refine g_shape hFL Fm (by rw [hFm]; unfold Fr; xent) hst rfl hdf rfl rfl h14t h15t hlo (by omega) hA hV0 hNS hw
    X86WP.tgt_label hw1 hl1 hw2 rfl rfl rfl rfl ?_
  clear hd2 ha2 hw1 hl1 hw2 hl2
  intro s1 g1 hr1 hg1 hlo1 hf1 hV1
  refine rd_slotN hP hlo1 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g1) (by xent) h14t 21 8276
    (by decide) (by decide) hG.nChar (fun w1 hw1 hl1 ha1 hd1 => ?_)
  refine rd_slotE hP hlo1 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g1) (by xent) h14t 3301 21396
    (by decide) (by decide) hG.eU32 (fun w2 hw2 hl2 ha2 hd2 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb1 := resZ_true hr1 (by assumption)
  xld hd1 ha1
  xrun hk
  refine g_fieldE hFL Fm (by xent) hst rfl rfl rfl rfl h14t h15t hlo1 (by omega) hA hV1 hF0
    X86WP.tgt_label hw1 hw2 (p := 0) (by decide) rfl rfl rfl rfl ?_
  clear hd2 ha2 hw1 hl1 hw2 hl2
  intro s2 g2 hr2 hg2 hlo2 hf2 hV2
  refine rd_slotN hP hlo2 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g2) (by xent) h14t 3300 21392
    (by decide) (by decide) hG.nU32 (fun w1 hw1 hl1 ha1 hd1 => ?_)
  refine rd_slotN hP hlo2 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g2) (by xent) h14t 1701 14996
    (by decide) (by decide) hG.nBitVec (fun w2 hw2 hl2 ha2 hd2 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb2 := resZ_true hr2 (by assumption)
  xld hd1 ha1
  xrun hk
  refine g_fieldB hFL Fm (by xent) hst rfl rfl rfl rfl h14t h15t hlo2 (by omega) hA hV2 hF0
    X86WP.tgt_label hw1 hw2 (p := 0) (by decide) rfl rfl rfl rfl ?_
  clear hd2 ha2 hw1 hl1 hw2 hl2
  intro s3 g3 hr3 hg3 hlo3 hf3 hV3
  refine rd_slotN hP hlo3 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g3) (by xent) h14t 1701 14996
    (by decide) (by decide) hG.nBitVec (fun w1 hw1 hl1 ha1 hd1 => ?_)
  refine rd_slotN hP hlo3 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g3) (by xent) h14t 1702 15000
    (by decide) (by decide) hG.nFin (fun w2 hw2 hl2 ha2 hd2 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb3 := resZ_true hr3 (by assumption)
  xld hd1 ha1
  xrun hk
  refine g_fieldB hFL Fm (by xent) hst rfl rfl rfl rfl h14t h15t hlo3 (by omega) hA hV3 hF0
    X86WP.tgt_label hw1 hw2 (p := 1) (by decide) rfl rfl rfl rfl ?_
  clear hd2 ha2 hw1 hl1 hw2 hl2
  intro s4 g4 hr4 hg4 hlo4 hf4 hV4
  refine rd_slotN hP hlo4 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g4) (by xent) h14t 1702 15000
    (by decide) (by decide) hG.nFin (fun w1 hw1 hl1 ha1 hd1 => ?_)
  refine rd_slotE hP hlo4 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g4) (by xent) h14t 69 8468
    (by decide) (by decide) hG.eNat (fun w2 hw2 hl2 ha2 hd2 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb4 := resZ_true hr4 (by assumption)
  xld hd1 ha1
  xrun hk
  refine g_fieldE hFL Fm (by xent) hst rfl rfl rfl rfl h14t h15t hlo4 (by omega) hA hV4 hF0
    X86WP.tgt_label hw1 hw2 (p := 1) (by decide) rfl rfl rfl rfl ?_
  clear hd2 ha2 hw1 hl1 hw2 hl2
  intro s5 g5 hr5 hg5 hlo5 hf5 hV5
  refine wpS_rd (a := rb + 12#64)
    (by exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ g5 _))).2.2.2.1) (fun d1 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb5 := resZ_true hr5 (by assumption)
  clear d1
  refine wpS_rd (a := s.regs.r14.toBitVec + 1112#64)
    (by rw [h14t]; exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ g5 _))).2.1) (fun d2 => ?_)
  xrun hk
  clear d2
  refine wpS_rd (a := x.d.bb + BitVec.setWidth 64 lp * 8#64)
    (by exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ g5 _))).2.2.2.2.2.2) (fun d3 => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hlps : cv.lps = [] := by
    have hc0 : cnt = 0#32 := by assumption
    rw [hc0] at hdcnt
    exact List.eq_nil_of_length_eq_zero hdcnt.symm
  have hch : CharOK env := ⟨hb1, hb2, hb3, hb4, hb5⟩
  have hgg : A.Grows x.σ x.g x.σ g5 := (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg1 hg2) hg3) hg4) hg5)
  have hff : A.fv x.σ g5 = A.fv x.σ x.g := (hf5.trans (hf4.trans (hf3.trans (hf2.trans hf1))))
  clear d3
  rw [hFm]
  unfold Fr
  refine wpS_rd (a := rb + 8#64)
    (by exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ g5 _))).2.2.1) (fun d4 => ?_)
  xrun hk
  clear d4
  refine wpS_rd (a := rb + 20#64)
    (by exact (hrds _ _ (entails_trans (by xent) (acells_d x.S x.B x.d x.σ g5 _))).2.2.2.2.2.1) (fun d5 => ?_)
  xrun hk
  clear d5
  refine rd_slotN hP hlo5 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g5) (by xent) h14t 17 8260
    (by decide) (by decide) hG.nOfList (fun w1 hw1 hl1 ha1 hd1 => ?_)
  xrun hk
  ·
    rename_i hne
    have hnc : (stOR A x.σ).decodeN cv.name = some charOfNatName := by
      rcases hN with h | h
      · refine absurd (BitVec.eq_of_toNat_eq ?_ : nm = w1) (beq_eq_false_iff_ne.mp hne)
        rw [hdnm]; exact decodeN_inj hw h hw1
      · exact h
    xcut (.char g5)
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hrbe.symm, hgg, hlo5, hch, hlps, hnc⟩
    · rw [word_ofNat hdnm, word_ofNat hdvl]
      unfold Fr
      xsep hm
  ·
    have hno : (stOR A x.σ).decodeN cv.name = some stringOfListName := by
      have e : nm = w1 := by assumption
      rw [← hdnm, e]; exact hw1
    refine DivModPin.wpS_weaken (P' := ACellsR A x.S x.B x.d x.σ g5 ∗
        memRegion x.lo ((s.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) ∗
        (Fr ra s (((s.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
          ((s.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗ memRegion (s.regs.rsp.toBitVec - 96#64) 4 ∗
          memRegion (s.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (s.regs.rsp.toBitVec - 88#64) 8) ∗ R)) ?_ ?_
    · rw [word_ofNat hdnm, word_ofNat hdvl]
      unfold Fr
      xent
    · exact w_ofList hk hP hL hFL hGE hG hLF hTk hF9 hTb hSE hSu hDq x cv v hh hrec env hw hV0 hpins R ra s hargs' hacc'
        hal g5 _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hrbe.symm hgg hlo5 hch hlps hno

end Regions

/-- **`of_list_gate` meets its contract**, given the contracts of its callees; `hF9`, `hF10`: fields 9 and 10 of a
variant's record hold the data of `String.ofList`'s and of `Char.ofNat`'s certificates. -/
theorem of_list_gate_meets {T : Tables2} {k : Nat} (hk : XInfixAt code k) (hP : PinsCIR A T) (hL : CoreLaws A.C)
    (hFL : DmCertCheck.FvLiftR A) (hGE : GrowsExt A) (hG : GateSlots) (hLF : LitFlagsSpec A.C) (h11 : 10 < opN)
    (hF9 : ∀ k : Task, k.f = 9 → FldOK k ofListFld) (hF10 : ∀ k : Task, k.f = 10 → k.u = none → FldOK k charFld)
    (hNS : (natShapeA A).Meets 0 (Kraken.Labels.label! "nat_shape"))
    (hF0 : (field0A A).Meets 0 (Kraken.Labels.label! "field0_ok"))
    (hTb : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
    (hNL : (envTestA A natLitSupported).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
    (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
    (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
    (hSu : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0"))
    (hDq : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
    (hLp : ∀ S, (loopA A S).Meets 0 (Kraken.Labels.label! "sg_loop")) :
    (ofListGateA A).Meets 0 (Kraken.Labels.label! "of_list_gate") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨-, -, ⟨-, cv, v, hh, hrec, hnames⟩, hlo, -⟩ := id hargs
  have hH : VHeldR A x.S x.B x.σ x.g := by
    refine vheld_ofR A hmem (Rest := ?rest) ?ent
    case ent =>
      rw [show (ofListGateA A).pre x t.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
        memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl]
      unfold ACellsR
      xent
  obtain ⟨y, -, -, -, -, h1, h2, -, h3, -⟩ := hP.split x.S x.B x.σ x.g x.lo hlo hH
  have hw : (stOR A x.σ).WF := h1 ▸ h3.img.wf
  have hV : EnvOKV (stOR A x.σ) (A.fv x.σ x.g) y.env := by rw [← h1, ← h2]; exact h3.okv
  have hpins : ConLecheX86.Prove.F9.Pin.PinsOK (stOR A x.σ) y.hs := h1 ▸ h3.pins
  exact (cuts x cv v hh y.env R ra t).runs_label
    (fun
      | .entry => r_entry hk hP hL hFL hGE hG hLF (fun _ _ _ _ => taskO_ok h11 hG) hF9 hNS hF0 hTb hSE hSu hDq x cv v hh
          hrec y.env hw hV hpins (ofListNames_dec hV.wk hnames) R ra t hargs hacc hal
      | .char g => r_char hk hP hFL hG hLF (fun _ _ _ => taskC_ok h11 hG) hF10 hNL hF x cv v hh hrec y.env hw hV R ra t
          hargs hacc hal g
      | .run σ g q fd ls => r_run hk hLp x cv v hh hrec y.env R ra t hargs hacc hal σ g q fd ls)
    .entry rfl ⟨rfl, hdf⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg.OfList
