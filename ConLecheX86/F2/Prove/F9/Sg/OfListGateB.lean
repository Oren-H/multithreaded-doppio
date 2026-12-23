import ConLecheX86.F2.Prove.F9.Sg.OfListGateA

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
open ConLecheX86.F2.Prove.F9.PinsC.C16.DivModPin (CoreLaws)

namespace ConLecheX86.F2.Prove.F9.Sg.OfList

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

variable [XHost] {A : ArmsIR}

/-- The task of `Char.ofNat`'s certificates: the definition's value for its name, no pin, the two statements. -/
def taskC (c v : Handle) : Task := ⟨some (c, v), none, charStmts, 3264, 10⟩

/-- The task of `String.ofList`'s certificates: the definition's value for its name, the stored value `u` of
`List.utf8Encode`, the six statements. -/
def taskO (c v u : Handle) : Task := ⟨some (c, v), some u, ofListStmts, 3168, 9⟩

theorem taskC_ok (h11 : 10 < opN) (hG : GateSlots) {σ : DS A.C} {c v : Handle} (h0 : c ≠ 0) (hc : LiveNR A σ c)
    (hv : LiveER A σ v) : TaskOK A σ (taskC c v) :=
  ⟨⟨h0, hc, hv⟩, fun u' hu => (by cases hu), (by show 2 ≤ 8; decide), h11, hG.charS⟩

theorem taskO_ok (h11 : 10 < opN) (hG : GateSlots) {σ : DS A.C} {c v u : Handle} (h0 : c ≠ 0) (hc : LiveNR A σ c)
    (hv : LiveER A σ v) (hu0 : u ≠ 0) (hu : LiveER A σ u) : TaskOK A σ (taskO c v u) :=
  ⟨⟨h0, hc, hv⟩, fun u' h => (by injection h with h; subst h; exact ⟨hu0, hu⟩), (by show 6 ≤ 8; decide),
    Nat.lt_trans (show 9 < 10 by decide) h11, hG.ofListS⟩

omit [XHost] in
/-- The words of the task record of `Char.ofNat`'s certificates. -/
theorem taskC_words {S r14 : BitVec 64} (r : BitVec 64) (h : r14 = S) {c v : Handle} :
    TaskW r (BitVec.ofNat 32 (sbC (taskC c v).s)) (BitVec.ofNat 32 (sbV (taskC c v).s))
        (BitVec.ofNat 32 ((taskC c v).u.getD 0)) (BitVec.ofNat 32 (taskC c v).Q.length) (slotAddr S (taskC c v).i0) =
      TaskW r (BitVec.ofNat 32 c) (BitVec.ofNat 32 v) 0#32 2#32 (r14 + 21248#64) := by
  rw [h, ← slot_char]; rfl

omit [XHost] in
/-- The words of the task record of `String.ofList`'s certificates. -/
theorem taskO_words {S r14 rax : BitVec 64} (r : BitVec 64) (h : r14 = S) {c v u : Handle} (hu : rax.toNat = u) :
    TaskW r (BitVec.ofNat 32 (sbC (taskO c v u).s)) (BitVec.ofNat 32 (sbV (taskO c v u).s))
        (BitVec.ofNat 32 ((taskO c v u).u.getD 0)) (BitVec.ofNat 32 (taskO c v u).Q.length)
        (slotAddr S (taskO c v u).i0) =
      TaskW r (BitVec.ofNat 32 c) (BitVec.ofNat 32 v) (BitVec.setWidth 32 rax) 6#32 (r14 + 20864#64) := by
  rw [h, ← slot_ofList, ← ofNat_low hu]; rfl

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt code k)
  (hP : PinsCIR A T) (hFL : DmCertCheck.FvLiftR A) (hG : GateSlots) (hLF : LitFlagsSpec A.C)
  (hTk : ∀ (σ : DS A.C) (c v : Handle), c ≠ 0 → LiveNR A σ c → LiveER A σ v → TaskOK A σ (taskC c v))
  (hF10 : ∀ k : Task, k.f = 10 → k.u = none → FldOK k charFld)
  (hNL : (envTestA A natLitSupported).Meets 0 (Kraken.Labels.label! "nat_lit_ok"))
  (hF : (findA A).Meets 0 (Kraken.Labels.label! "env_find"))
  (x : AArgsR A RecK) (cv : CValH) (v : Handle) (hh : ReducibilityHint) (hrec : x.a.r = .defnDecl cv v hh) (env : Env)
  (hw : (stOR A x.σ).WF) (hV0 : EnvOKV (stOR A x.σ) (A.fv x.σ x.g) env)
  (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (ofListGateA A).args x t.noMem)
  (hacc : (ofListGateA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hFL hG hLF hTk hF10 hNL hF hrec hw hV0 hargs hacc hal in
set_option maxHeartbeats 2000000 in
/-- From `of_list_gate__char`. -/
theorem r_char (g : A.G) :
    (cuts x cv v hh env R ra t).Region ((ofListGateA A).Outcome 0 x R ra t) (.char g) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hbp, h12, h13, h14, h15⟩, hbx, hg0, hlo0, hch, hlps, hnm⟩ := hpre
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
  have hV1 : EnvOKV (stOR A x.σ) (A.fv x.σ g) env := by rw [fv_same hFL hg0]; exact hV0
  rw [← hbx] at hrb
  refine wpS_rd (a := s.regs.rbx.toBitVec + 16#64)
    (by rw [hbx]; exact (hrds _ _ (acells_d x.S x.B x.d x.σ g _)).2.2.2.2.1) (fun d1 => ?_)
  have ha1 : RdOK (s.regs.rbx.toBitVec + 16#64) 4 := hrb.sub 16 4 (by decide)
  xrun hk
  clear d1 ha1
  refine rd_slotE hP hlo0 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g) (by xent) h14S 75 8492 (by decide)
    (by decide) hG.eCharOfNat (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have htyE : (stOR A x.σ).decodeE cv.type = some (.forallE (.const natName []) (.const charName [])) := by
    have e : ty = w := by assumption
    rw [← hty, e]; exact hw1
  obtain ⟨Fm, hFm⟩ : ∃ Fm, Fm = Fr ra t (((t.regs.rsp.toBitVec - 104#64) ↦₃₂ BitVec.ofNat 32 cv.name) ∗
      ((t.regs.rsp.toBitVec - 100#64) ↦₃₂ BitVec.ofNat 32 v) ∗ memRegion (t.regs.rsp.toBitVec - 96#64) 4 ∗
      memRegion (t.regs.rsp.toBitVec - 92#64) 4 ∗ memRegion (t.regs.rsp.toBitVec - 88#64) 8) := ⟨_, rfl⟩
  rw [← hFm]
  refine g_env hFL Fm (by xent) hst hsp (by first | rfl | exact hdf) h14 h15 h14t h15t hlo0 (by omega) hA hV1 hNL
    X86WP.tgt_label ?_
  clear hd ha hw1 hl1
  intro s2 g2 hr2 hg2 hlo2 hf2 hV2
  refine rd_slotN hP hlo2 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g2) (by xent) h14S 33 8324 (by decide)
    (by decide) hG.nBle (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb2 := resZ_true hr2 (by assumption)
  refine g_find hFL Fm (by xent) hst hsp rfl h14 h15 h14t h15t hlo2 (by omega) hA hV2 hF X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s3 g3 hr3 hg3 hlo3 hf3 hV3
  refine rd_slotN hP hlo3 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g3) (by xent) h14S 0 8192 (by decide)
    (by decide) hG.nEq (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb3 := resNZ_true hr3 (by assumption)
  refine g_find hFL Fm (by xent) hst hsp rfl h14 h15 h14t h15t hlo3 (by omega) hA hV3 hF X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s4 g4 hr4 hg4 hlo4 hf4 hV4
  refine rd_slotN hP hlo4 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g4) (by xent) h14S 42 8360 (by decide)
    (by decide) hG.nBool (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb4 := resNZ_true hr4 (by assumption)
  refine g_find hFL Fm (by xent) hst hsp rfl h14 h15 h14t h15t hlo4 (by omega) hA hV4 hF X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s5 g5 hr5 hg5 hlo5 hf5 hV5
  refine rd_slotN hP hlo5 hA.1 (S := x.S) (B := x.B) (d := x.d) (σ := x.σ) (g := g5) (by xent) h14S 43 8364 (by decide)
    (by decide) hG.nTrue (fun w hw1 hl1 ha hd => ?_)
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb5 := resNZ_true hr5 (by assumption)
  refine g_find hFL Fm (by xent) hst hsp rfl h14 h15 h14t h15t hlo5 (by omega) hA hV5 hF X86WP.tgt_label hw1 hl1 rfl ?_
  clear hd ha hw1 hl1
  intro s6 g6 hr6 hg6 hlo6 hf6 hV6
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := fr_addr hsp
  have hwr' := hwr
  rw [a1] at hwr'
  rw [hFm, a3, a4, a5]
  unfold Fr
  xrun hk
  · xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14 h15 rfl ⟨rfl, rfl, rfl, rfl⟩, by xdrop hm⟩
  have hb6 := resNZ_true hr6 (by assumption)
  have hgg : A.Grows x.σ x.g x.σ g6 := (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans (A.grows_trans hg0 hg2) hg3) hg4) hg5) hg6)
  have hff : A.fv x.σ g6 = A.fv x.σ x.g := (hf6.trans (hf5.trans (hf4.trans (hf3.trans (hf2.trans (fv_same hFL hg0))))))
  obtain ⟨E, hE⟩ := Option.isSome_iff_exists.mp hlv.2
  xcut (.run x.σ g6 (taskC cv.name v) charFld (litFlOf env))
  · refine ⟨⟨hsp, rfl, hbp, h12, h13, h14, h15⟩, rfl, .inr rfl, ?_, hF10 _ rfl rfl, ⟨env, hV6.decode, rfl⟩, rfl, hgg, hlo6,
      ?_⟩
    · exact hTk _ _ _ (ne_zero_of_decN hw hnm) hlnm hlv
    · show ofListGateHF2 A.C _ _ _ (A.fv x.σ x.g) _ _ _ = gateLoopHF2 A.C (A.fv x.σ g6) (litFlOf env) (some (cv.name, v))
        charStmts none charFld x.σ.inl 0 x.σ.pst x.σ.pins x.σ.core
      rw [hff]
      exact charOfNat_run hLF hw hV0 hlps hnm htyE hE hch hb2 hb3 hb4 hb5 hb6
  · rw [taskC_words t.regs.rsp.toBitVec h14S]
    unfold Fr TaskW
    rw [a3, a4, a5]
    xsep hm

end Regions

end

end ConLecheX86.F2.Prove.F9.Sg.OfList
