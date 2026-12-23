import ConLecheX86.F2.Prove.F9.Sg.OfListGateB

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

omit [XHost] in
/-- A handle loaded from its 32-bit cell. -/
theorem zext_ofNat {n : Nat} (h : n < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [zext_w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hL : CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hGE : GrowsExt A) (hG : GateSlots)
  (hLF : LitFlagsSpec A.C)
  (hTk : ∀ (σ : DS A.C) (c v u : Handle), c ≠ 0 → LiveNR A σ c → LiveER A σ v → u ≠ 0 → LiveER A σ u →
    TaskOK A σ (taskO c v u))
  (hF9 : ∀ k : Task, k.f = 9 → FldOK k ofListFld)
  (hTb : (envTestA A strTableOk).Meets 0 (Kraken.Labels.label! "str_table_ok"))
  (hSE : (strEnvA A).Meets 0 (Kraken.Labels.label! "sg_str_env"))
  (hSu : (substA A).Meets 0 (Kraken.Labels.label! "subst_const0"))
  (hDq : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh) (env : Env)
  (hw : (stOR A x.σ).WF) (hV0 : EnvOKV (stOR A x.σ) (A.fv x.σ x.g) env)
  {hs : List (BitVec 32)} (hpins : ConLecheX86.Prove.F9.Pin.PinsOK (stOR A x.σ) hs)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (ofListGateA A).args x t.noMem)
  (hacc : (ofListGateA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hGE hG hLF hTk hF9 hTb hSE hSu hDq hrec hw hV0 hpins hargs hacc hal in
set_option maxHeartbeats 2000000 in
/-- The arm of `String.ofList`, from the compare of its type. -/
theorem w_ofList (g : A.G) (s : MachineData) (hkp : Kept0 t s)
    (hbx : s.regs.rbx.toBitVec = x.d.db + BitVec.ofNat 64 (32 * x.a.k)) (hg0 : A.Grows x.σ x.g x.σ g)
    (hlo0 : A.LoOK g x.lo) (hch : CharOK env) (hlps : cv.lps = [])
    (hnm : (stOR A x.σ).decodeN cv.name = some stringOfListName) :
    wpS (⸨prog|
        movl 16(%rbx), %eax
        cmpl 8496(%r14), %eax
        jne cl_decline
        callq str_table_ok
        testl %eax, %eax
        je cl_decline
        callq sg_str_env
        testl %eax, %eax
        je cl_decline
        movl %eax, 8(%rsp)
        movl (%rsp), %edi
        movl 4(%rsp), %esi
        movl 21376(%r14), %edx
        callq subst_const0
        movl %eax, %edi
        movl 21380(%r14), %esi
        movl $1, %edx
        callq defeq
        testl %eax, %eax
        je cl_decline
        movl $6, 12(%rsp)
        leaq 20864(%r14), %rax
        movq %rax, 16(%rsp)
        movl $9, %eax
        jmp of_list_gate__run⸩)
      (fun s' => X86WP.Runs (Host.addrOf (k + List.length b0)) s'
        ((cuts x cv v hh env R ra t).Tgt ((ofListGateA A).Outcome 0 x R ra t) 2))
      (fun a s' => X86WP.Runs a s' ((cuts x cv v hh env R ra t).Tgt ((ofListGateA A).Outcome 0 x R ra t) 2)) s
      (Satisfies (ACellsR A x.S x.B x.d x.σ g ∗
        memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) ∗
        (Fr ra t (((t.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
          ((t.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 4 ∗
          memRegion (t.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 8) ∗ R))) := by
  obtain ⟨hsp, hdf, hbp, h12, h13, h14, h15⟩ := hkp
  obtain ⟨h14t, h15t, ⟨⟨-, -, hkn, hsh, hrecat, hlive⟩, -⟩, -, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  change StackArea x.lo t.regs.rsp.toBitVec at hsa
  change t.regs.r14.toBitVec = x.S at h14t
  change t.regs.r15.toBitVec = x.B at h15t
  change x.lo.toNat + 2048 ≤ t.regs.rsp.toBitVec.toNat at hneed
  rw [hrec] at hrecat hlive
  obtain ⟨⟨hlnm, hlty⟩, hlv⟩ := hlive
  have hst : GStk x.lo t 104 (t.regs.rsp.toBitVec - 104#64) := g_stk rfl hal (by decide) hsa (by omega)
  have hrd := hst.rd
  have hwr := hst.wr
  have h14S : s.regs.r14.toBitVec = x.S := by rw [h14]; exact h14t
  obtain ⟨nm, lp, ty, vl, cnt, -, hty, -, -, hrb, -, hrds⟩ := drd_of hkn hsh hrecat hA.2
  clear hrecat hsh hkn
  have hf0 : A.fv x.σ g = A.fv x.σ x.g := fv_same hFL hg0
  have hV1 : EnvOKV (stOR A x.σ) (A.fv x.σ g) env := by rw [hf0]; exact hV0
  rw [← hbx] at hrb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fr_addr hsp
  have hrd' := hrd
  have hwr' := hwr
  rw [a1] at hrd' hwr'
  refine wpS_rd (a := s.regs.rbx.toBitVec + 16#64)
    (by rw [hbx]; exact (hrds _ _ (acells_d x.S x.B x.d x.σ g _)).2.2.2.2.1) (fun d1 => ?_)
  xrun hk
  clear d1
  refine rd_slotE hP hlo0 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g) (by xent) h14S 76 8496 (by decide)
    (by decide) hG.eOfList (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have htyE : (stOR A x.σ).decodeE cv.type = some (.forallE listCharTy (.const stringName [])) := by
    have e : ty = w := by assumption
    rw [← hty, e]; exact hw1
  obtain ⟨Fm, hFm⟩ : ∃ Fm, Fm = Fr ra t (((t.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
      ((t.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 4 ∗
      memRegion (t.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 8) := ⟨_, rfl⟩
  rw [← hFm]
  refine g_env hFL Fm (by xent) hst hsp (by first | rfl | exact hdf) h14 h15 h14t h15t hlo0 (by omega) hA hV1 hTb
    X86WP.tgt_label ?_
  clear hd ha hw1 hl1
  intro s2 g2 hr2 hg2 hlo2 hf2 hV2
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb2 := resZ_true hr2 (by assumption)
  refine g_call hSE X86WP.tgt_label () Fm (by xent) hst hsp rfl h14 h15 h14t h15t trivial hlo2
    (by show x.lo.toNat + (104 + (320 + 8)) ≤ _; omega) hA ?_
  intro s3 v3 σ3 g3 hm3 hr3 hg3 hlo3
  rw [hFm]
  unfold Fr
  rw [a1, a2, a3]
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hz3 : (BitVec.setWidth 32 s3.regs.rax.toBitVec == 0#32) = false := by assumption
  cases v3 with
  | none =>
    have h0 : s3.regs.rax.toBitVec = 0#64 := hr3
    rw [h0] at hz3
    exact absurd hz3 (by decide)
  | some u =>
  have hr3' : s3.regs.rax.toBitVec.toNat = u ∧ u ≠ 0 ∧ LiveER A σ3 u := hr3
  obtain ⟨hax, hu0, hul⟩ := hr3'
  obtain ⟨hmc, hs3⟩ := liftC_ok hm3
  obtain ⟨hguard, hu, hcore⟩ := strEnv_inv hL hw hV2 (hpins.name hG.nUtf8) hmc
  have hσ : σ3 = x.σ := by rw [hs3, hcore]
  subst hσ
  have hf3 : A.fv x.σ g3 = A.fv x.σ g2 := fv_same hFL hg3
  obtain ⟨Fu, hFu⟩ : ∃ Fu, Fu = Fr ra t (((t.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
      ((t.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗
      ((t.regs.rsp.toBitVec - 96#64) ↦₃₂ BitVec.setWidth 32 s3.regs.rax.toBitVec) ∗
      memRegion (t.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 8) := ⟨_, rfl⟩
  refine DivModPin.wpS_weaken (P' := ACellsR A x.S x.B x.d x.σ g3 ∗
      memRegion x.lo ((t.regs.rsp.toBitVec - 104#64).toNat - x.lo.toNat) ∗ (Fu ∗ R))
    (by rw [hFu]; unfold Fr; rw [a1, a2, a3]; xent) ?_
  refine rd_slotE hP hlo3 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g3) (by xent) h14S 3296 21376
    (by decide) (by decide) hG.eBytesL (fun wl hwl hll ha hd => ?_)
  xrun hk
  clear hd ha
  refine g_call hSu X86WP.tgt_label ⟨cv.name, v, wl.toNat⟩ Fu (by xent) hst hsp rfl h14 h15 h14t h15t
    ⟨zext_ofNat (A.live_lt hlnm.1), zext_ofNat (A.live_lt hlv.1), zext_w wl, hlnm, hlv, hll⟩ hlo3
    (by show x.lo.toNat + (104 + (32 + 8)) ≤ _; omega) hA ?_
  intro s4 l σ4 g4 hm4 hr4 hg4 hlo4
  obtain ⟨hsb, hs4⟩ := liftC_ok hm4
  have hr4' : s4.regs.rax.toBitVec.toNat = l ∧ LiveER A σ4 l := hr4
  obtain ⟨hal4, hll4⟩ := hr4'
  refine wpS_wf hP hlo4 (S := x.S) (B := x.B) (d := x.d) (by xent) (fun hw4 => ?_)
  refine rd_slotE hP hlo4 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := σ4) (g := g4) (by xent) h14S 3297 21380
    (by decide) (by decide) hG.eBytesR (fun wr hwrE hlr ha hd => ?_)
  xrun hk
  clear hd ha
  refine g_call hDq X86WP.tgt_label ⟨1, l, wr.toNat⟩ Fu (by xent) hst hsp rfl h14 h15 h14t h15t
    ⟨zext_nat hal4 (A.live_lt hll4.1), zext_w wr, rfl, hll4, hlr⟩ hlo4
    (by show x.lo.toNat + (104 + (0 + 8)) ≤ _; omega) hA ?_
  intro s5 b σ5 g5 hm5 hr5 hg5 hlo5
  obtain ⟨hdq, hs5⟩ := liftC_ok hm5
  rw [hFu]
  unfold Fr
  rw [a4, a5]
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb : b = true := resZ_true (σ := σ5) hr5 (by assumption)
  subst hb
  have hc5 : σ5 = { x.σ with core := σ5.core } :=
    ConLecheX86.Prove.F9.PinsC.C16.DmCertCheck.core_trans (σ := σ4) hs4 hs5
  have hg45 : A.Grows x.σ g3 σ5 g5 := A.grows_trans hg4 hg5
  have hgg : A.Grows x.σ x.g σ5 g5 := A.grows_trans (A.grows_trans (A.grows_trans hg0 hg2) hg3) hg45
  have hfg2 : A.fv x.σ g2 = A.fv x.σ x.g := hf2.trans hf0
  have hf4 : A.fv σ4 g4 = A.fv x.σ x.g := (core_fv hFL hs4 hg4).trans (hf3.trans hfg2)
  have hf5 : A.fv σ5 g5 = A.fv x.σ x.g := (core_fv hFL hs5 hg5).trans hf4
  have hinl : σ5.inl = x.σ.inl := by rw [hc5]
  have hpst : σ5.pst = x.σ.pst := by rw [hc5]
  have hpns : σ5.pins = x.σ.pins := by rw [hc5]
  rw [hfg2] at hu
  have hdq' : A.C.defeq (A.fv x.σ x.g) 1 l wr.toNat σ4.core = .ok (true, σ5.core) := by rw [← hf4]; exact hdq
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hlv.2
  have hrun := ofList_run (pins := x.σ.pins) (pst := x.σ.pst) (inl := x.σ.inl) (hh := hh) hL hLF hw hV0 hlps hnm htyE hE
    hch hb2 hguard hu hwl hsb hw4.toWF hwrE hdq'
  xcut (.run σ5 g5 (taskO cv.name v u) ofListFld (litFlOf env))
  · refine ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15⟩, rfl, .inl rfl, ?_, hF9 _ rfl, ?_, hc5, hgg, hlo5, ?_⟩
    · exact TaskOK.grows hg45 (hTk _ _ _ _ (ne_zero_of_decN hw hnm) hlnm hlv hu0 hul)
    · rw [hf5]
      exact FlOK.grows hGE hgg ⟨env, hV0.decode, rfl⟩
    · rw [hf5, hinl, hpst, hpns]
      exact hrun
  · rw [taskO_words t.regs.rsp.toBitVec h14S hax]
    unfold Fr TaskW
    rw [a4, a5]
    xsep hm

end

end ConLecheX86.F2.Prove.F9.Sg.OfList
