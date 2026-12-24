import ConLecheX86.F2.Prove.F9.Sg.CertCode

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F1.Decl (DeclRd DeclCells DeclImg)
open ConLecheX86.Model.StrGate

namespace ConLecheX86.F2.Prove.F9.Sg

noncomputable section
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.C16

namespace CertK

/-! ## The model's steps -/

section Model

variable {C : CoreI} {V : EnvV} {s : Sb} {q : CStmt} {p : Handle}

/-- The rest of `teleCheckHF2` when the application `a` still takes the binders `l` from index `i` on. -/
def checkK (C : CoreI) (V : EnvV) (s : Sb) (q : CStmt) (i : Nat) (l : List Expr) (a : Handle) : WM C.CS Bool := do
  let a ← teleAppliedHF2 C s i l a
  let tp ← C.infer V q.d a
  let h ← stHF2 C s q.concl
  C.defeq V q.d tp h

/-- The whole check: every binder is left. -/
theorem check_start (c : C.CS) : teleCheckHF2 C V s q p c = checkK C V s q 0 q.tys p c := rfl

/-- One more binder applied. -/
theorem check_app {i : Nat} {t : Expr} {ts : List Expr} {a h v a' : Handle} {c c1 c2 c3 : C.CS}
    (h1 : stHF2 C s t c = .ok (h, c1)) (h2 : C.liftStore (fun st => st.mkFVar2 i h) c1 = .ok (v, c2))
    (h3 : C.liftStore (fun st => st.mkApp2 a v) c2 = .ok (a', c3)) :
    checkK C V s q i (t :: ts) a c = checkK C V s q (i + 1) ts a' c3 := by
  have e : teleAppliedHF2 C s i (t :: ts) a c = teleAppliedHF2 C s (i + 1) ts a' c3 := by
    rw [teleAppliedHF2, wm_bind_ok h1, wm_bind_ok h2, wm_bind_ok h3]
  unfold checkK
  simp only [bind, StateT.bind, e]

/-- No binder is left: the type of the application against the conclusion. -/
theorem check_infer {i : Nat} {a tp h : Handle} {c c1 c2 : C.CS} (h1 : C.infer V q.d a c = .ok (tp, c1))
    (h2 : stHF2 C s q.concl c1 = .ok (h, c2)) : checkK C V s q i [] a c = C.defeq V q.d tp h c2 := by
  have e : teleAppliedHF2 C s i [] a c = .ok (a, c) := rfl
  unfold checkK
  rw [wm_bind_ok e, wm_bind_ok h1, wm_bind_ok h2]

end Model

/-! ## The cuts -/

inductive Cut (S G : Type) | entry | app (σ : S) (g : G) (a : Handle)

variable [XHost] {A : ArmsIR}

/-- The frame of `sg_cert_check`: the saved cells, the u32 slot with the handle `a`, the 4 free bytes. -/
def CheckFr (ra : Int64) (t : MachineData) (sp : BitVec 64) (a : Handle) : SepProp :=
  CertFr ra t sp ∗ ((sp ↦₃₂ BitVec.ofNat 32 a) ∗ memRegion (sp + 4#64) 4)

omit [XHost] in
/-- The 8 free bytes of the frame: the u32 slot and 4 bytes. -/
theorem slot8 (sp : BitVec 64) : memRegion sp 8 = memRegion sp 4 ∗ memRegion (sp + 4#64) 4 :=
  memRegion_split sp 4 4 (by decide)

def cuts (x : AArgsR A CertA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "sg_cert_check"
    | .app .. => "sg_cert_check__app"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false
    | .app σ g a => fun s => CertAt A x t σ g s ∧ s.regs.r12.toBitVec.toNat ≤ x.a.q.tys.length ∧ LiveER A σ a ∧
        teleCheckHF2 A.C (fvxR A x) x.a.s x.a.q x.a.p x.σ.core =
          checkK A.C (fvxR A x) x.a.s x.a.q s.regs.r12.toBitVec.toNat
            (x.a.q.tys.drop s.regs.r12.toBitVec.toNat) a σ.core
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((certCheckA A).pre x t.noMem ∗ R))
    | .app σ g a => fun s => Satisfies (ACellsR A x.S x.B x.d σ g ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗ (CheckFr ra t s.regs.rsp.toBitVec a ∗ R))
  meas
    | .entry => fun _ => 9
    | .app .. => fun s => x.a.q.tys.length - s.regs.r12.toBitVec.toNat

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt Cert.codeCheck k)
  (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A)
  (hSS : (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst"))
  (hFV : (fvarA A).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
  (hAP : (appA A).Meets 0 (Kraken.Labels.label! "st_mk_app"))
  (hIN : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
  (hDQ : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq"))
  (x : AArgsR A CertA) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (certCheckA A).args x t.noMem)
  (hacc : (certCheckA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hSS hFV hAP hIN hDQ hargs hacc hal in
/-- From the loop head: one more binder, or the end of the loop with `infer` and `defeq`. -/
theorem r_app (σ : DS A.C) (g : A.G) (a : Handle) :
    (cuts x R ra t).Region ((certCheckA A).Outcome 0 x R ra t) (.app σ g a) := by
  xenter hk
  obtain ⟨hat, hi, hla, hmod⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, -, -, hq, -, -⟩, -, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  have hst := cert_stk hat.rsp hal hsa hneed
  have hsr := hst.rd
  have hsw := hst.wr
  have hn8 := hq.2.1
  have hbx := hat.rbx
  have hi32 : s.regs.r12.toBitVec.toNat < 2 ^ 32 := by lia
  have ha32 := A.live_lt hla.1
  refine wpS_words (d := x.d) hP hat.lo hA.1 hq (by xent) (fun w hw0 hw1 _ hty hwf hrdQ hrd => ?_)
  rw [← hbx] at hrdQ
  refine wpS_rd (a := s.regs.rbx.toBitVec) (hrd 0 _ (by lia) (by rw [hbx]; exact (BitVec.add_zero _).symm))
    (fun hr0 => ?_)
  refine wpS_rd (a := s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64)
    (hrd (4 + s.regs.r12.toBitVec.toNat) _ (by lia) (by rw [hbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))) (fun hr1 => ?_)
  refine wpS_rd (a := s.regs.rbx.toBitVec + 4#64) (hrd 1 _ (by lia) (by rw [hbx])) (fun hr2 => ?_)
  simp only [CheckFr]
  xrun hk
  ·
    rename_i hlt
    rw [ult_nat hi32, hw0, decide_eq_true_eq] at hlt
    obtain ⟨hdt, hlt'⟩ := hty _ hlt
    refine cert_call hSS X86WP.tgt_label (x.a.s, (w (4 + s.regs.r12.toBitVec.toNat)).toNat) _ (by xent) hst hat.df
      hat.r14 hat.r15 h14t h15t ⟨hat.sb.zext, zext_w _, hlt'⟩ hat.lo (by dsimp only; decide) hA ?_
    intro s1 h σ1 g1 hm1 hres1 hg1
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    obtain ⟨hax1, hl1⟩ := hres1
    have hat1 := hat.step hFL hs1 hg1 (s' := afterCall s s1) rfl rfl rfl rfl rfl rfl rfl
    xrun hk
    refine cert_call hFV X86WP.tgt_label (s.regs.r12.toBitVec.toNat, h) _ (by xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨zext_nat rfl hi32, zext_nat hax1 (A.live_lt hl1.1), hl1⟩ hat1.lo (by dsimp only; decide) hA ?_
    intro s2 v σ2 g2 hm2 hres2 hg2
    obtain ⟨e2, hs2⟩ := liftC_ok hm2
    obtain ⟨hax2, hl2⟩ := hres2
    have hat2 := hat1.step hFL hs2 hg2 (s' := afterCall s s2) rfl rfl rfl rfl rfl rfl rfl
    have hla2 := LiveER.grows A hg2 (LiveER.grows A hg1 hla)
    xrun hk
    refine cert_call hAP X86WP.tgt_label (a, v) _ (by xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨zext_lo ha32, zext_nat hax2 (A.live_lt hl2.1), hla2, hl2⟩ hat2.lo (by dsimp only; decide) hA ?_
    intro s3 a' σ3 g3 hm3 hres3 hg3
    obtain ⟨e3, hs3⟩ := liftC_ok hm3
    obtain ⟨hax3, hl3⟩ := hres3
    have hat3 := hat2.step hFL hs3 hg3 (s' := afterCall s s3) rfl rfl rfl rfl rfl rfl rfl
    have e1' := (st_hit (s := x.a.s) hL hwf hdt).trans e1
    have hdrop := List.drop_eq_getElem_cons hlt
    have hinc := inc_nat hlt hn8
    have hcell : BitVec.setWidth 32 s3.regs.rax.toBitVec = BitVec.ofNat 32 a' := lo32 hax3
    xrun hk
    rw [hcell]
    xcut (.app σ3 g3 a')
    · refine ⟨⟨hat3.rsp, hat3.r14, hat3.r15, rfl, hat3.rbx, hat3.sb, hat3.core, hat3.grows, hat3.lo, hat3.fv⟩, ?_, hl3,
        ?_⟩
      · rw [hinc]; exact hlt
      · rw [hinc, hmod, hdrop]
        exact check_app e1' e2 e3
    · simp only [CheckFr]
      xsep hm
    · rw [hinc]; lia
  ·
    rename_i hge _
    rw [ult_nat hi32, hw0, decide_eq_false_iff_not] at hge
    refine cert_call hIN X86WP.tgt_label ⟨x.a.q.d, a⟩ _ (by xent) hst hat.df hat.r14 hat.r15 h14t h15t
      ⟨zext_lo ha32, rfl, (zext_w _).trans hw1, hla⟩ hat.lo (Nat.zero_le _) hA ?_
    intro s1 tp σ1 g1 hm1 hres1 hg1
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    obtain ⟨hax1, hl1⟩ := hres1
    have hat1 := hat.step hFL hs1 hg1 (s' := afterCall s s1) rfl rfl rfl rfl rfl rfl rfl
    have hcell : BitVec.setWidth 32 s1.regs.rax.toBitVec = BitVec.ofNat 32 tp := lo32 hax1
    have ht32 := A.live_lt hl1.1
    have e1' : A.C.infer (fvxR A x) x.a.q.d a σ.core = .ok (tp, σ1.core) := by rw [← hat.fv]; exact e1
    xrun hk
    rw [hcell]
    refine wpS_words (d := x.d) hP hat1.lo hA.1 hq (by xent) (fun w1 _ _ hc1 _ hwf1 _ hrd1 => ?_)
    obtain ⟨hdc, hlc⟩ := hc1
    refine wpS_rd (a := s.regs.rbx.toBitVec + 8#64) (hrd1 2 _ (by lia) (by rw [hbx])) (fun hr3 => ?_)
    xrun hk
    refine cert_call hSS X86WP.tgt_label (x.a.s, (w1 2).toNat)
      (CheckFr ra t s.regs.rsp.toBitVec tp) (by simp only [CheckFr]; xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨hat1.sb.zext, zext_w _, hlc⟩ hat1.lo (by dsimp only; decide) hA ?_
    intro s2 h σ2 g2 hm2 hres2 hg2
    obtain ⟨e2, hs2⟩ := liftC_ok hm2
    obtain ⟨hax2, hl2⟩ := hres2
    have hat2 := hat1.step hFL hs2 hg2 (s' := afterCall s s2) rfl rfl rfl rfl rfl rfl rfl
    have hl1' := LiveER.grows A hg2 hl1
    have e2' := (st_hit (s := x.a.s) hL hwf1 hdc).trans e2
    simp only [CheckFr]
    refine wpS_words (d := x.d) hP hat2.lo hA.1 hq (by xent) (fun w2 _ hw2 _ _ _ _ hrd2 => ?_)
    refine wpS_rd (a := s.regs.rbx.toBitVec + 4#64) (hrd2 1 _ (by lia) (by rw [hbx])) (fun hr4 => ?_)
    xrun hk
    refine cert_call hDQ X86WP.tgt_label ⟨x.a.q.d, tp, h⟩
      (CheckFr ra t s.regs.rsp.toBitVec tp) (by simp only [CheckFr]; xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨zext_lo ht32, zext_nat hax2 (A.live_lt hl2.1), (zext_w _).trans hw2, hl1', hl2⟩ hat2.lo (Nat.zero_le _) hA ?_
    intro s3 b σ3 g3 hm3 hres3 hg3
    obtain ⟨e3, hs3⟩ := liftC_ok hm3
    have hat3 := hat2.step hFL hs3 hg3 (s' := afterCall s s3) rfl rfl rfl rfl rfl rfl rfl
    have e3' : A.C.defeq (fvxR A x) x.a.q.d tp h σ2.core = .ok (b, σ3.core) := by rw [← hat2.fv]; exact e3
    simp only [CheckFr, CertFr]
    xrun hk
    xend
    refine cert_ret (sp := s.regs.rsp.toBitVec) (v := b) (σ' := σ3) (g' := g3) hat.rsp hst.top rfl rfl
      ⟨rfl, rfl, rfl, rfl, hat.r14, hat.r15⟩ ?_ hres3 hat3.grows ?_
    · rw [hat3.core]
      refine liftC_of ?_
      rw [hmod, List.drop_eq_nil_of_le (Nat.not_lt.mp hge), check_infer e1' e2']
      exact e3'
    · rw [slot8]
      simp only [CertFr]
      have hm' := Satisfies.mono (entails_trans (by xent : _ ⊢ (s.regs.rsp.toBitVec ↦₃₂ BitVec.ofNat 32 tp) ∗ _)
        (sepConj_mono_left (DmCertCheck.pointsTo32_memRegion _ _))) hm
      xsep hm'

include hk hargs hacc hal in
/-- From the entry: the prologue, the proof's handle into the slot, on to the loop head at index 0. -/
theorem r_entry : (cuts x R ra t).Region ((certCheckA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf⟩ := hpre
  obtain ⟨h14t, h15t, ⟨hdi, hlp, hsi, hq, hsb, -⟩, hlo, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  have hsp : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [hregs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst := cert_stk hsp hal hsa hneed
  have hrd := hst.rd
  have hwr := hst.wr
  have hcell : BitVec.setWidth 32 s.regs.rdi.toBitVec = BitVec.ofNat 32 x.a.p := lo32 (by rw [hregs]; exact hdi)
  rw [show (certCheckA A).pre x t.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl, cert_split x.lo _ hst.top, ← hregs, slot8]
  xrun hk
  rw [hcell]
  xcut (.app x.σ x.g x.a.p)
  · exact ⟨CertAt.entry hregs hdf hsi hsb hlo rfl rfl rfl rfl rfl rfl, Nat.zero_le _, hlp, check_start _⟩
  · simp only [CheckFr]
    rw [cert_fr hregs, show s.regs.rsp.toBitVec - 40#64 + 4#64 = s.regs.rsp.toBitVec - 36#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xsep hm
  · have := hq.2.1
    show x.a.q.tys.length - 0 < 9
    lia

end Regions

end CertK

variable [XHost] {A : ArmsIR}

/-- **`sg_cert_check` meets its contract**, given the contracts of `sg_subst`, `st_mk_fvar`, `st_mk_app`, `infer` and
`defeq`. -/
theorem sg_cert_check_meets {T : Tables2} {k : Nat} (hk : XInfixAt Cert.codeCheck k) (hP : PinsCIR A T)
    (hL : DivModPin.CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A)
    (hSS : (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst"))
    (hFV : (fvarA A).Meets 0 (Kraken.Labels.label! "st_mk_fvar"))
    (hAP : (appA A).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hIN : (inferDCR A).Meets 0 (Kraken.Labels.label! "infer"))
    (hDQ : (defeqDCR A).Meets 0 (Kraken.Labels.label! "defeq")) :
    (certCheckA A).Meets 0 (Kraken.Labels.label! "sg_cert_check") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (CertK.cuts x R ra t).runs_label
    (fun | .entry => CertK.r_entry hk x R ra t hargs hacc hal
         | .app σ g a => CertK.r_app hk hP hL hFL hSS hFV hAP hIN hDQ x R ra t hargs hacc hal σ g a)
    .entry rfl ⟨rfl, hdf⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg
