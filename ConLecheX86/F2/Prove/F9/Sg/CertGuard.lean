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

namespace CertG

/-! ## The model's steps -/

section Model

variable {C : CoreI} {V : EnvV} {fl : LitFl} {s : Sb} {q : CStmt} {p : Handle}

/-- The rest of `teleGuardHF2` when the binder types `l` are left to test. -/
def guardK (C : CoreI) (V : EnvV) (fl : LitFl) (s : Sb) (q : CStmt) (l : List Expr) : WM C.CS Bool := do
  if ← tysGuardHF2 C V fl s l then
    let h ← stHF2 C s q.concl
    NatPins.constsResolveH C V fl h
  else pure false

/-- The proof's own guard answers false. -/
theorem guard_false {c c' : C.CS} (h : NatPins.termGuardH C V fl p c = .ok (false, c')) :
    teleGuardHF2 C V fl s q p c = .ok (false, c') := by
  unfold teleGuardHF2
  rw [wm_bind_ok h]; rfl

/-- The proof's own guard answers true: the binder types are left. -/
theorem guard_true {c c' : C.CS} (h : NatPins.termGuardH C V fl p c = .ok (true, c')) :
    teleGuardHF2 C V fl s q p c = guardK C V fl s q q.tys c' := by
  unfold teleGuardHF2
  rw [wm_bind_ok h]; rfl

/-- A binder type that resolves. -/
theorem guard_ty_true {t : Expr} {ts : List Expr} {h : Handle} {c c1 c2 : C.CS} (h1 : stHF2 C s t c = .ok (h, c1))
    (h2 : NatPins.constsResolveH C V fl h c1 = .ok (true, c2)) :
    guardK C V fl s q (t :: ts) c = guardK C V fl s q ts c2 := by
  have e : tysGuardHF2 C V fl s (t :: ts) c = tysGuardHF2 C V fl s ts c2 := by
    rw [tysGuardHF2, wm_bind_ok h1, wm_bind_ok h2]; rfl
  unfold guardK
  simp only [bind, StateT.bind, e]

/-- A binder type that does not resolve. -/
theorem guard_ty_false {t : Expr} {ts : List Expr} {h : Handle} {c c1 c2 : C.CS} (h1 : stHF2 C s t c = .ok (h, c1))
    (h2 : NatPins.constsResolveH C V fl h c1 = .ok (false, c2)) :
    guardK C V fl s q (t :: ts) c = .ok (false, c2) := by
  have e : tysGuardHF2 C V fl s (t :: ts) c = .ok (false, c2) := by
    rw [tysGuardHF2, wm_bind_ok h1, wm_bind_ok h2]; rfl
  unfold guardK
  rw [wm_bind_ok e]; rfl

/-- No binder type is left: the conclusion. -/
theorem guard_concl {h : Handle} {c c1 : C.CS} (h1 : stHF2 C s q.concl c = .ok (h, c1)) :
    guardK C V fl s q [] c = NatPins.constsResolveH C V fl h c1 := by
  have e : tysGuardHF2 C V fl s [] c = .ok (true, c) := rfl
  unfold guardK
  rw [wm_bind_ok e]
  simp only [↓reduceIte]
  rw [wm_bind_ok h1]

end Model

/-! ## The cuts -/

inductive Cut (S G : Type) | entry | ty (σ : S) (g : G)

variable [XHost] {A : ArmsIR}

def cuts (x : AArgsR A CertA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut (DS A.C) A.G) where
  lab
    | .entry => "sg_cert_guard"
    | .ty .. => "sg_cert_guard__ty"
  pre
    | .entry => fun s => s.regs = t.regs ∧ s.df = false
    | .ty σ g => fun s => CertAt A x t σ g s ∧ s.regs.r12.toBitVec.toNat ≤ x.a.q.tys.length ∧
        teleGuardHF2 A.C (fvxR A x) x.a.fl x.a.s x.a.q x.a.p x.σ.core =
          guardK A.C (fvxR A x) x.a.fl x.a.s x.a.q (x.a.q.tys.drop s.regs.r12.toBitVec.toNat) σ.core
  mem
    | .entry => fun s => Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((certGuardA A).pre x t.noMem ∗ R))
    | .ty σ g => fun s => Satisfies (ACellsR A x.S x.B x.d σ g ∗
        memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat) ∗
        ((CertFr ra t s.regs.rsp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8) ∗ R))
  meas
    | .entry => fun _ => 9
    | .ty .. => fun s => x.a.q.tys.length - s.regs.r12.toBitVec.toNat

section Regions

variable {T : Tables2} {k : Nat} (hk : XInfixAt Cert.codeGuard k)
  (hP : PinsCIR A T) (hL : DivModPin.CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hGE : DivModPin.GrowsExt A)
  (hTG : (termGuardA A).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
  (hCR : (resolvesA A).Meets 0 (Kraken.Labels.label! "consts_resolve"))
  (hSS : (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst"))
  (x : AArgsR A CertA) (R : SepProp) (ra : Int64) (t : MachineData) (hargs : (certGuardA A).args x t.noMem)
  (hacc : (certGuardA A).acc x t.noMem) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8)

include hk hP hL hFL hGE hCR hSS hargs hacc hal in
theorem r_ty (σ : DS A.C) (g : A.G) :
    (cuts x R ra t).Region ((certGuardA A).Outcome 0 x R ra t) (.ty σ g) := by
  xenter hk
  obtain ⟨hat, hi, hmod⟩ := hpre
  obtain ⟨h14t, h15t, ⟨-, -, -, hq, -, hfl⟩, -, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  have hst := cert_stk hat.rsp hal hsa hneed
  have hsa' := hst.rd
  have hH : VHeldR A x.S x.B σ g :=
    vheld_ofR A hmem (entails_trans (sepConj_mono_left (acells_v _ _ _ _ _)) (Entails.of_eq (sepConj_assoc _ _ _)))
  obtain ⟨w, hw0, -, ⟨hdc, hlc⟩, hty, hwf, hrdQ, hrd⟩ := cert_words (d := x.d) hP hat.lo hH hA.1 hq
  have hn8 := hq.2.1
  have hbx := hat.rbx
  rw [← hbx] at hrdQ
  refine wpS_rd (a := s.regs.rbx.toBitVec) (hrd _ _ 0 _ (by lia) (by rw [hbx]; exact (BitVec.add_zero _).symm)
    (by xent)) (fun hr0 => ?_)
  refine wpS_rd (a := s.regs.rbx.toBitVec + s.regs.r12.toBitVec * 4#64 + 16#64)
    (hrd _ _ (4 + s.regs.r12.toBitVec.toNat) _ (by lia) (by rw [hbx]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by xent)) (fun hr1 => ?_)
  refine wpS_rd (a := s.regs.rbx.toBitVec + 8#64) (hrd _ _ 2 _ (by lia) (by rw [hbx]) (by xent)) (fun hr2 => ?_)
  xrun hk
  ·
    rename_i hlt
    rw [ult_nat (by lia), hw0, decide_eq_true_eq] at hlt
    obtain ⟨hdt, hlt'⟩ := hty _ hlt
    refine cert_call hSS X86WP.tgt_label (x.a.s, (w (4 + s.regs.r12.toBitVec.toNat)).toNat) _ (by xent) hst hat.df
      hat.r14 hat.r15 h14t h15t ⟨hat.sb.zext, zext_w _, hlt'⟩ hat.lo (by dsimp only; decide) hA ?_
    intro s1 h σ1 g1 hm1 hres1 hg1
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    obtain ⟨hax1, hl1⟩ := hres1
    have hat1 := hat.step hFL hs1 hg1 (s' := afterCall s s1) rfl rfl rfl rfl rfl rfl rfl
    have hfl1 := FlOK.grows hGE hat1.grows hfl
    xrun hk
    refine cert_call hCR X86WP.tgt_label ⟨h, x.a.fl⟩ _ (by xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨zext_nat hax1 (A.live_lt hl1.1), hl1, by rw [← hat1.fv] at hfl1; exact hfl1⟩ hat1.lo (by dsimp only; decide) hA ?_
    intro s2 b σ2 g2 hm2 hres2 hg2
    obtain ⟨e2, hs2⟩ := liftC_ok hm2
    have hat2 := hat1.step hFL hs2 hg2 (s' := afterCall s s2) rfl rfl rfl rfl rfl rfl rfl
    have e2' : NatPins.constsResolveH A.C (fvxR A x) x.a.fl h σ1.core = .ok (b, σ2.core) := by
      rw [← hat1.fv]; exact e2
    have e1' := (st_hit (s := x.a.s) hL hwf hdt).trans e1
    have hdrop := List.drop_eq_getElem_cons hlt
    xrun hk
    ·
      rename_i hz
      have hb : b = true := resZ_true (σ := σ2) hres2 hz
      subst hb
      have hinc := inc_nat hlt hn8
      xcut (.ty σ2 g2)
      · refine ⟨⟨hat2.rsp, hat2.r14, hat2.r15, rfl, hat2.rbx, hat2.sb, hat2.core, hat2.grows, hat2.lo, hat2.fv⟩, ?_, ?_⟩
        · rw [hinc]; exact hlt
        · rw [hinc, hmod, hdrop]
          exact guard_ty_true e1' e2'
      · exact hm
      · rw [hinc]; lia
    ·
      rename_i hz _
      have hb : b = false := resZ_false (σ := σ2) hres2 hz
      subst hb
      simp only [CertFr]
      xrun hk
      xend
      refine cert_ret (sp := s.regs.rsp.toBitVec) (v := false) (σ' := σ2) (g' := g2) hat.rsp hst.top rfl rfl
        ⟨rfl, rfl, rfl, rfl, hat.r14, hat.r15⟩ ?_ (resZ_zero (σ := σ2) rfl) hat2.grows ?_
      · rw [hat2.core]
        refine liftC_of ?_
        rw [hmod, hdrop]
        exact guard_ty_false e1' e2'
      · simp only [CertFr]
        xsep hm
  ·
    rename_i hge
    rw [ult_nat (by lia), hw0, decide_eq_false_iff_not] at hge
    refine cert_call hSS X86WP.tgt_label (x.a.s, (w 2).toNat) _ (by xent) hst hat.df hat.r14 hat.r15 h14t h15t
      ⟨hat.sb.zext, zext_w _, hlc⟩ hat.lo (by dsimp only; decide) hA ?_
    intro s1 h σ1 g1 hm1 hres1 hg1
    obtain ⟨e1, hs1⟩ := liftC_ok hm1
    obtain ⟨hax1, hl1⟩ := hres1
    have hat1 := hat.step hFL hs1 hg1 (s' := afterCall s s1) rfl rfl rfl rfl rfl rfl rfl
    have hfl1 := FlOK.grows hGE hat1.grows hfl
    xrun hk
    refine cert_call hCR X86WP.tgt_label ⟨h, x.a.fl⟩ _ (by xent) hst rfl hat.r14 hat.r15 h14t h15t
      ⟨zext_nat hax1 (A.live_lt hl1.1), hl1, by rw [← hat1.fv] at hfl1; exact hfl1⟩ hat1.lo (by dsimp only; decide) hA ?_
    intro s2 b σ2 g2 hm2 hres2 hg2
    obtain ⟨e2, hs2⟩ := liftC_ok hm2
    have hat2 := hat1.step hFL hs2 hg2 (s' := afterCall s s2) rfl rfl rfl rfl rfl rfl rfl
    have e2' : NatPins.constsResolveH A.C (fvxR A x) x.a.fl h σ1.core = .ok (b, σ2.core) := by
      rw [← hat1.fv]; exact e2
    have e1' := (st_hit (s := x.a.s) hL hwf hdc).trans e1
    simp only [CertFr]
    xrun hk
    xend
    refine cert_ret (sp := s.regs.rsp.toBitVec) (v := b) (σ' := σ2) (g' := g2) hat.rsp hst.top rfl rfl
      ⟨rfl, rfl, rfl, rfl, hat.r14, hat.r15⟩ ?_ hres2 hat2.grows ?_
    · rw [hat2.core]
      refine liftC_of ?_
      rw [hmod, List.drop_eq_nil_of_le (Nat.not_lt.mp hge), guard_concl e1']
      exact e2'
    · simp only [CertFr]
      xsep hm

include hk hFL hTG hargs hacc hal in
theorem r_entry : (cuts x R ra t).Region ((certGuardA A).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hregs, hdf⟩ := hpre
  obtain ⟨h14t, h15t, ⟨hdi, hlp, hsi, hq, hsb, hfl⟩, hlo, hneed⟩ := hargs
  obtain ⟨hA, hsa⟩ := hacc
  have hsp : s.regs.rsp.toBitVec - 40#64 + 40#64 = t.regs.rsp.toBitVec := by rw [hregs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have hst := cert_stk hsp hal hsa hneed
  have hrd := hst.rd
  have hwr := hst.wr
  rw [show (certGuardA A).pre x t.noMem = ACellsR A x.S x.B x.d x.σ x.g ∗
      memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat) from rfl, cert_split x.lo _ hst.top, ← hregs]
  xrun hk
  refine cert_call hTG X86WP.tgt_label ⟨x.a.p, x.a.fl⟩
    (CertFr ra t (s.regs.rsp.toBitVec - 40#64) ∗ memRegion (s.regs.rsp.toBitVec - 40#64) 8)
    (by rw [cert_fr hregs]; xent) hst hdf (by rw [hregs]) (by rw [hregs]) h14t h15t
    ⟨by dsimp only [callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]; rw [hregs]; exact hdi, hlp, hfl⟩ hlo
    (by dsimp only; decide) hA ?_
  intro s1 b σ1 g1 hm1 hres1 hg1
  obtain ⟨e1, hs1⟩ := liftC_ok hm1
  have hat1 := (CertAt.entry (s' := { s with regs := { s.regs with
      rsp := ⟨s.regs.rsp.toBitVec - 40#64⟩, rbx := s.regs.rsi,
      rbp := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)⟩,
      r13 := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)⟩ } })
    hregs hdf hsi hsb hlo rfl rfl rfl rfl rfl rfl).step hFL hs1 hg1 (s' := afterCall { s with regs := { s.regs with
      rsp := ⟨s.regs.rsp.toBitVec - 40#64⟩, rbx := s.regs.rsi,
      rbp := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)⟩,
      r13 := ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec)⟩ } } s1) rfl rfl rfl rfl rfl rfl rfl
  have h13 : s.regs.r13 = t.regs.r13 := by rw [hregs]
  have h12 : s.regs.r12 = t.regs.r12 := by rw [hregs]
  xrun hk
  ·
    rename_i hz _
    have hb : b = true := resZ_true (σ := σ1) hres1 hz
    subst hb
    xcut (.ty σ1 g1)
    · refine ⟨⟨hat1.rsp, hat1.r14, hat1.r15, rfl, hat1.rbx, hat1.sb, hat1.core, hat1.grows, hat1.lo, hat1.fv⟩,
        Nat.zero_le _, ?_⟩
      exact guard_true e1
    · exact hm
    · have := hq.2.1
      show x.a.q.tys.length - 0 < 9
      lia
  ·
    rename_i hz _
    have hb : b = false := resZ_false (σ := σ1) hres1 hz
    subst hb
    rw [cert_fr hregs]
    xrun hk
    xend
    refine cert_ret (sp := s.regs.rsp.toBitVec - 40#64) (v := false) (σ' := σ1) (g' := g1) hsp hst.top ?_ rfl ?_ ?_
      (resZ_zero (σ := σ1) rfl) hat1.grows ?_
    · show s.regs.rsp.toBitVec + 8#64 = s.regs.rsp.toBitVec - 40#64 + 48#64
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    · dsimp only [Kraken.X64.SysV.SavedRegs]; rw [hregs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hat1.core]; exact liftC_of (guard_false e1)
    · rw [cert_fr hregs]
      xsep hm

end Regions

end CertG

variable [XHost] {A : ArmsIR}

/-- **`sg_cert_guard` meets its contract**, given the contracts of `pin_term_guard`, `consts_resolve` and `sg_subst`. -/
theorem sg_cert_guard_meets {T : Tables2} {k : Nat} (hk : XInfixAt Cert.codeGuard k) (hP : PinsCIR A T)
    (hL : DivModPin.CoreLaws A.C) (hFL : DmCertCheck.FvLiftR A) (hGE : DivModPin.GrowsExt A)
    (hTG : (termGuardA A).Meets 0 (Kraken.Labels.label! "pin_term_guard"))
    (hCR : (resolvesA A).Meets 0 (Kraken.Labels.label! "consts_resolve"))
    (hSS : (sgSubstA A).Meets 0 (Kraken.Labels.label! "sg_subst")) :
    (certGuardA A).Meets 0 (Kraken.Labels.label! "sg_cert_guard") := by
  intro x R ra t hcall hargs hacc _
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (CertG.cuts x R ra t).runs_label
    (fun | .entry => CertG.r_entry hk hFL hTG x R ra t hargs hacc hal
         | .ty σ g => CertG.r_ty hk hP hL hFL hGE hCR hSS x R ra t hargs hacc hal σ g)
    .entry rfl ⟨rfl, hdf⟩ hmem

end

end ConLecheX86.F2.Prove.F9.Sg
